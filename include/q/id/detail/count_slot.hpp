// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_COUNT_SLOT_HPP
#define LIBQ_ID_DETAIL_COUNT_SLOT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/store_plan.hpp> // store_status
#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/grid.hpp>

#include <algorithm> // std::minmax
#include <bit>
#include <cstdint>
#include <type_traits>
#include <utility>

// Counts onto a lattice in integers. A num on a lattice is a count of its unit (unit_of), and so is a product of two.
// This maps such a count straight to the target's slot, in int64 or up to four limbs, with one rounded division
// by a constant: the tier between the int64 formulas of the stores and the exact wide fractions.
namespace q::detail
{
  // The raw of a store, and how it went. (No slot in 64 bits: a loop then vectorizes in the lanes of its own width.)
  template <num_like L>
  struct stored_raw
  {
    raw_t<L>     Raw;
    store_status Status;
  };

  // A value between two notches that P does not round, below or above L's limits: past one it clamps or is an overflow,
  // elsewhere an error. (Unsafe cuts it off, which the exact store does.)
  template <num_like L, policy_flag P, bool Fold>
  [[gnu::always_inline]] constexpr stored_raw<L> off_notch(bool below, bool above) noexcept
  {
    if constexpr (!is_checked(P))
      return {raw_t<L>{}, store_status::open};
    else if constexpr (has_flag(P, wrap))
      return {raw_t<L>{}, store_status::off_notch};
    else if (!below && !above)
      return {raw_t<L>{}, store_status::off_notch};
    else if constexpr (!has_flag(P, clamp))
      return {raw_t<L>{}, store_status::overflow};
    else if constexpr (Fold)
      return {static_cast<raw_t<L>>(below ? raw_lo_exact<L> : raw_hi_exact<L>), store_status::ok};
    else
      return {raw_t<L>{}, store_status::open};
  }

  // The narrowest signed work type for values of Bits bits: a 32-bit lane where they fit, then int64,
  // then a native 128-bit integer (Native128) or limbs.
  template <int Bits, bool Native128>
  using count_work_t =
    std::conditional_t<(Bits <= 31), std::int32_t,
                       std::conditional_t<(Bits > 63 && Bits <= 127 && Native128 && has_native_int128), native_int128,
                                          work_int_t<Bits>>>;
  template <typename W>
  inline constexpr bool native_work = std::same_as<W, std::int32_t> || std::same_as<W, std::int64_t>
                                   || (has_native_int128 && std::same_as<W, native_int128>);

  // A grid integer in a work type that holds it.
  template <typename W>
  constexpr W count_constant(const grid_int& v)
  {
    if constexpr (std::same_as<W, native_int128> && has_native_int128)
    {
      const auto w{static_cast<wide_sint<2>>(v)};
      return static_cast<W>(static_cast<W>(static_cast<std::int64_t>(w.Word[1])) << 64 | w.Word[0]);
    }
    else
      return static_cast<W>(v);
  }

  // The value n·U, n an integer in [Lo, Hi], as L's raw: ⌊(n·Mul + Add + bias)/Den⌋ in one work type, where the bias
  // is the rounding: 0 rounds down, Den − 1 up, half of Den to the nearest. No remainder is looked at, but for a tie
  // to even. ok when the numerator fits four limbs and Den is a divisor of floor_divmod_constant or a product of two.
  template <num_like L, grid_number U, grid_int Lo, grid_int Hi>
  struct count_onto
  {
  private:
    static constexpr grid_number scale = U / notch_of<L>;
    static constexpr grid_number shift = -(lower_of<L> / notch_of<L>);
    static constexpr grid_int    den   = grid_denominator(scale) / gcd(grid_denominator(scale), grid_denominator(shift))
                                    * grid_denominator(shift);
    static constexpr grid_int    mul   = grid_numerator(scale) * (den / grid_denominator(scale));
    // (The raw's own origin is in it: 0 for a raw that counts from 0.)
    static constexpr grid_int add = grid_numerator(shift) * (den / grid_denominator(shift)) + raw_lo_exact<L> * den;
    // The numerator's range with every bias, and the raws it gives.
    static constexpr grid_int least = Lo * mul + add - grid_int{1};
    static constexpr grid_int most  = Hi * mul + add + den;
    static constexpr bool     pow2  = is_pow2(den);
    // A divisor that is no power of two divides unsigned, so the numerator is lifted by whole Dens above 0.
    static constexpr grid_int lift =
      pow2 || !least.negative() ? grid_int{0} : (-least + den - grid_int{1}) / den;
    static constexpr int bits =
      signed_value_bits({Lo, Hi, mul, add, den, Lo * mul, Hi * mul, least, most, most + lift * den});
    // Den = Odd·2^Twos: ⌊t/Den⌋ = ⌊⌊t/2^Twos⌋/Odd⌋. Past the shift 64 bits may do for a numerator of up to 127.
    struct shifted_divisor
    {
      grid_int Odd;
      int      Twos;
      bool     Ok;
    };
    static constexpr shifted_divisor shifted = []
    {
      shifted_divisor r{den, 0, false};
      if (!has_native_int128 || pow2 || bits <= 63 || bits > 127)
        return r;
      for (grid_int half{r.Odd / grid_int{2}}; half * grid_int{2} == r.Odd; half = r.Odd / grid_int{2})
      {
        r.Odd = half;
        ++r.Twos;
      }
      r.Ok = ((most + lift * den) / (grid_int{1} << r.Twos)).bit_width() <= 64;
      return r;
    }();

    // A Den past 64 bits as a product of two divisors: ⌊t/(a·b)⌋ = ⌊⌊t/a⌋/b⌋.
    // Decimal steps and units give small primes.
    static constexpr std::pair<grid_int, grid_int> factors = []
    {
      std::pair<grid_int, grid_int> r{grid_int{1}, den};
      if (!constant_divisor<den> && bits < 256)
        for (const grid_int p : {grid_int{2}, grid_int{3}, grid_int{5}, grid_int{7}})
          for (grid_int n{r.second / p};
               r.second.bit_width() > 64 && n * p == r.second && (r.first * p).bit_width() <= 64; n = r.second / p)
          {
            r.first  = r.first * p;
            r.second = n;
          }
      return r;
    }();

  public:
    static constexpr bool ok = bits < 256 && constant_divisor<factors.second>;
    using W                  = count_work_t<ok ? bits : 0, pow2 || shifted.Ok>;

  private:
    static constexpr grid_int raw_least = floor_quotient(grid_number{least}, grid_number{den});
    static constexpr grid_int raw_most  = floor_quotient(grid_number{most}, grid_number{den});
    // What the quotients need: past the division, 64 bits do for most of the 128-bit products.
    using Q = std::conditional_t<(sizeof(W) > 8 && signed_value_bits(raw_least, raw_most) <= 63), std::int64_t, W>;

    // ⌊t/Den⌋, with the remainder where it is asked for.
    struct divided
    {
      Q    Quot;
      bool Exact;
    };
    template <bool Remainder>
    [[gnu::always_inline]] static constexpr divided divide(const W& t) noexcept
    {
      if constexpr (den == grid_int{1})
        return {static_cast<Q>(t), true};
      else if constexpr (native_work<W> && pow2)
      {
        constexpr int s{bit_width_of(den) - 1};
        const W       q{static_cast<W>(t >> s)};
        return {static_cast<Q>(q), !Remainder || static_cast<W>(q << s) == t};
      }
      else if constexpr (shifted.Ok)
      {
        constexpr std::uint64_t d{static_cast<std::uint64_t>(shifted.Odd)};
        constexpr std::uint64_t up{(lift * shifted.Odd).template truncate_to<std::uint64_t>()};
        const W                 h{static_cast<W>(t >> shifted.Twos)};
        const std::uint64_t     u{static_cast<std::uint64_t>(h) + up}, q{u / d};
        return {static_cast<Q>(q) - static_cast<Q>(lift),
                !Remainder || (q * d == u && static_cast<W>(h << shifted.Twos) == t)};
      }
      else if constexpr (native_work<W>)
      {
        using D = std::make_unsigned_t<W>;
        constexpr D d{static_cast<D>(den)}, up{static_cast<D>(lift * den)};
        const D     u{static_cast<D>(static_cast<D>(t) + up)}, q{static_cast<D>(u / d)};
        return {static_cast<Q>(q) - static_cast<Q>(lift), !Remainder || q * d == u};
      }
      else if constexpr (factors.first != grid_int{1})
      {
        const auto f{floor_divmod_constant<factors.first>(t)};
        const auto g{floor_divmod_constant<factors.second>(f.Quot)};
        return {static_cast<Q>(g.Quot), !Remainder
                                          || (f.Remainder == decltype(f.Remainder){0}
                                              && g.Remainder == decltype(g.Remainder){0})};
      }
      else
      {
        const auto f{floor_divmod_constant<den>(t)};
        return {static_cast<Q>(f.Quot), !Remainder || f.Remainder == decltype(f.Remainder){0}};
      }
    }

    // The raw that P gives an end of the range: the least of all, or (Upper) the greatest.
    template <policy_flag P, bool Upper>
    static constexpr grid_int raw_end = []
    {
      const grid_int n{Upper ? Hi : Lo}, up{den - grid_int{1}}, half{den / grid_int{2}};
      const bool     even{half * grid_int{2} == den};
      const auto     at = [&](const grid_int& bias)
      { return floor_quotient(grid_number{n * mul + add + bias}, grid_number{den}); };
      if (den == grid_int{1} || !has_flag(P, snap))
        return at(grid_int{0});
      switch (rounding_of(P))
      {
        case round_mode::floor:
          return at(grid_int{0});
        case round_mode::ceil:
          return at(up);
        case round_mode::trunc: // (off 0 the two points around it swap, so both biases count at either end)
          return at((anchored<L> ? n.negative() : Upper) ? up : grid_int{0});
        case round_mode::nearest:
          return at(even && n.negative() ? half - grid_int{1} : half);
        default: // a tie to even may go down
          return at(even && !Upper ? half - grid_int{1} : half);
      }
    }();
    template <policy_flag P>
    static constexpr bool below = raw_end<P, false> < raw_lo_exact<L>;
    template <policy_flag P>
    static constexpr bool above = raw_hi_exact<L> < raw_end<P, true>;

  public:
    // Whether P stores every count without a failure or a hook: then there is no status and no branch.
    // (unsafe keeps the low bits of a raw past the limits, which its caller has ruled out.)
    template <policy_flag P>
    static constexpr bool no_limits = (!below<P> && !above<P>) || (!is_checked(P) && !has_any_flag(P, clamp | wrap));
    template <policy_flag P>
    static constexpr bool total =
      (den == grid_int{1} || has_flag(P, snap))
      && (no_limits<P> || has_flag(P, clamp) || (has_flag(P, wrap) && is_pow2(steps_of<L>() + grid_int{1})));

    // n·U rounded by P (toward −∞ without a mode), as a raw that may lie past L's.
    template <policy_flag P, bool Remainder = false>
    [[gnu::always_inline]] static constexpr divided rounded(const W& n) noexcept
    {
      constexpr W m{count_constant<W>(mul)}, a{count_constant<W>(add)};
      if constexpr (den == grid_int{1} || !has_flag(P, snap))
        return divide<Remainder>(static_cast<W>(n * m + a));
      else
      {
        constexpr round_mode M{rounding_of(P)};
        constexpr bool       even{den / grid_int{2} * grid_int{2} == den}; // so a tie exists
        constexpr W          up{count_constant<W>(den - grid_int{1})}, half{count_constant<W>(den / grid_int{2})};
        // −1 for a negative value, the sign of n (U > 0).
        const auto sign = [&]
        {
          if constexpr (Lo.negative())
            return n < W{0} ? W{-1} : W{0};
          else
            return W{0};
        };
        if constexpr (M == round_mode::floor)
          return divide<false>(static_cast<W>(n * m + a));
        else if constexpr (M == round_mode::ceil)
          return divide<false>(static_cast<W>(n * m + (a + up)));
        else if constexpr (M == round_mode::trunc)
          return divide<false>(static_cast<W>(n * m + a + (sign() & up)));
        else if constexpr (M == round_mode::nearest || !even) // a tie away from 0: down for a negative value
          return divide<false>(static_cast<W>(n * m + (a + half) + (even ? sign() : W{0})));
        else
        {
          // Up on every tie, and back down where that is no even value index.
          auto           d{divide<true>(static_cast<W>(n * m + (a + half)))};
          constexpr bool odd_lo{(raw_lo_exact<L>.template truncate_to<std::uint64_t>() & 1) != 0};
          constexpr bool odd_raw{lower_index_odd<L> == odd_lo};
          const bool     odd{((static_cast<std::uint64_t>(d.Quot) & 1) != 0) == odd_raw};
          d.Quot = d.Quot - (d.Exact && odd ? Q{1} : Q{0});
          return d;
        }
      }
    }

    // The store: P's rounding, then its clamp or wrap. Fold: it may do either here. (A hook has to hear of it.)
    template <policy_flag P, bool Fold>
    [[gnu::always_inline]] static constexpr stored_raw<L> store(const W& n) noexcept
    {
      const auto  d{rounded<P, !has_flag(P, snap)>(n)};
      const Q     q{d.Quot};
      constexpr Q lo{end_in_work<P, false>}, hi{end_in_work<P, true>};
      if constexpr (total<P> && Fold)
        return {folded<P>(q), store_status::ok};
      else
      {
        if constexpr (den != grid_int{1} && !has_flag(P, snap))
          if (!d.Exact) // the value lies between q and q + 1
            return off_notch<L, P, Fold>(below<P> && q < lo, !below_last<P>(q));
        if ((!below<P> || !(q < lo)) && (!above<P> || !(hi < q))) [[likely]]
          return {static_cast<raw_t<L>>(q), store_status::ok};
        if constexpr (Fold && has_flag(P, clamp))
          return {folded<P>(q), store_status::ok};
        else if constexpr (Fold && has_flag(P, wrap))
          return {wrapped(static_cast<S>(static_cast<S>(q) - static_cast<S>(raw_lo_exact<L>))), store_status::ok};
        else if constexpr (is_checked(P) && !has_any_flag(P, clamp | wrap))
          return {raw_t<L>{}, store_status::overflow};
        else
          return {raw_t<L>{}, store_status::open};
      }
    }

  private:
    // Whether the raw q, a floor, lies below the last one.
    template <policy_flag P>
    [[gnu::always_inline]] static constexpr bool below_last(const Q& q) noexcept
    {
      if constexpr (raw_end<P, true> < raw_hi_exact<L>)
        return true;
      else
      {
        constexpr Q last{static_cast<Q>(raw_hi_exact<L>)};
        return q < last;
      }
    }
    // An end of L's raws in the work type, where a raw of P passes it. (Else it may not fit, and is not read.)
    template <policy_flag P, bool Upper>
    static constexpr Q end_in_work = []
    {
      if constexpr (Upper ? above<P> : below<P>)
        return static_cast<Q>(Upper ? raw_hi_exact<L> : raw_lo_exact<L>);
      else
        return Q{0};
    }();
    // A type that holds every raw of L too, for a fold.
    using S = std::conditional_t<(sizeof(Q) < 8 && signed_value_bits(raw_lo_exact<L>, raw_hi_exact<L>) > 31),
                                 std::int64_t, Q>;

    // A slot past L's, folded by the period.
    static constexpr raw_t<L> wrapped(const S& slot) noexcept
    {
      if constexpr (std::same_as<S, native_int128> && has_native_int128)
      {
        wide_sint<2> w;
        w.Word[0] = static_cast<std::uint64_t>(slot);
        w.Word[1] = static_cast<std::uint64_t>(slot >> 64);
        return raw_from_offset<L>(past_range_slot<L, false>(w));
      }
      else if constexpr (std::same_as<S, std::int32_t>)
        return raw_from_offset<L>(past_range_slot<L, false>(std::int64_t{slot}));
      else
        return raw_from_offset<L>(past_range_slot<L, false>(slot));
    }
    // q clamped, or wrapped by a period of 2^k, without a branch.
    template <policy_flag P>
    [[gnu::always_inline]] static constexpr raw_t<L> folded(Q q) noexcept
    {
      constexpr Q lo{end_in_work<P, false>}, hi{end_in_work<P, true>};
      if constexpr (no_limits<P>)
        return static_cast<raw_t<L>>(q);
      else if constexpr (has_flag(P, clamp))
      {
        if constexpr (below<P>)
          q = q < lo ? lo : q;
        if constexpr (above<P>)
          q = hi < q ? hi : q;
        return static_cast<raw_t<L>>(q);
      }
      else
      {
        constexpr S first{static_cast<S>(raw_lo_exact<L>)}, mask{static_cast<S>(steps_of<L>())}; // 2^k − 1
        return static_cast<raw_t<L>>(((static_cast<S>(q) - first) & mask) + first);
      }
    }
  };

  // A target that count_onto serves: a lattice within 64-bit slots, whose period fits int64 where P wraps.
  template <num_like L, policy_flag P>
  inline constexpr bool count_target =
    integer_storage<L> && notched<L> && !point_storage<L> && !wide_index_storage<L>
    && (!has_flag(P, wrap) || max_index_of<L> < (std::uint64_t{1} << 62));

  // The bounds of x·y for x in [Alo, Ahi] and y in [Blo, Bhi].
  consteval std::pair<grid_int, grid_int>
  product_bounds(const grid_int& alo, const grid_int& ahi, const grid_int& blo, const grid_int& bhi)
  {
    return std::minmax({alo * blo, alo * bhi, ahi * blo, ahi * bhi});
  }

  // Values that count in a unit: an integer raw, or a point that is not 0.
  template <num_like B>
  inline constexpr bool counts_in_units = integer_storage<B> && unit_of<B> != 0;

  // x as a count of Units in W. (A native 128-bit integer is no std::integral: it takes int64 counts, or limbs.)
  template <typename W, grid_number Unit, num_like X>
  [[gnu::always_inline]] constexpr W count_of(const X& x) noexcept
  {
    if constexpr (!std::same_as<W, native_int128> || !has_native_int128)
      return value_in_units<W, Unit>(x);
    else if constexpr (signed_value_bits({units_lo<X, Unit>, units_hi<X, Unit>}) <= 63)
      return static_cast<W>(value_in_units<std::int64_t, Unit>(x));
    else
    {
      const auto v{value_in_units<wide_sint<2>, Unit>(x)};
      return static_cast<W>(static_cast<W>(static_cast<std::int64_t>(v.Word[1])) << 64 | v.Word[0]);
    }
  }

  // A num R onto L.
  template <num_like L, num_like R, policy_flag P>
  struct num_count
  {
    static constexpr auto on = []
    {
      if constexpr (count_target<L, P> && counts_in_units<R>)
      {
        constexpr grid_number U{unit_of<R>};
        return std::type_identity<count_onto<L, U, units_lo<R, U>, units_hi<R, U>>>{};
      }
      else
        return std::type_identity<void>{};
    }();
    using onto = typename decltype(on)::type;
    static constexpr bool ok = []
    {
      if constexpr (std::is_void_v<onto>)
        return false;
      else
        return onto::ok;
    }();

    // Whether the store has no failure to report and no hook to call.
    static constexpr bool total = []
    {
      if constexpr (ok)
        return onto::template total<P>;
      else
        return false;
    }();

    template <bool Fold>
    [[gnu::always_inline]] static constexpr stored_raw<L> store(const R& x) noexcept
      requires ok
    {
      return onto::template store<P, Fold>(count_of<typename onto::W, unit_of<R>>(x));
    }
  };

  // A product A·B onto L.
  template <num_like L, num_like A, num_like B, policy_flag P>
  struct product_count
  {
    static constexpr auto on = []
    {
      if constexpr (count_target<L, P> && counts_in_units<A> && counts_in_units<B>)
      {
        constexpr grid_number Ua{unit_of<A>}, Ub{unit_of<B>};
        constexpr auto        b{product_bounds(units_lo<A, Ua>, units_hi<A, Ua>, units_lo<B, Ub>, units_hi<B, Ub>)};
        return std::type_identity<count_onto<L, Ua * Ub, b.first, b.second>>{};
      }
      else
        return std::type_identity<void>{};
    }();
    using onto = typename decltype(on)::type;
    static constexpr bool ok = []
    {
      if constexpr (std::is_void_v<onto>)
        return false;
      else
        return onto::ok;
    }();

    [[gnu::always_inline]] static constexpr stored_raw<L> store(const A& a, const B& b) noexcept
      requires ok
    {
      using W = typename onto::W;
      if constexpr (is_wide_int_v<W>)
        return onto::template store<P, true>(product_in_units<W, unit_of<A>, unit_of<B>>(a, b));
      else
        return onto::template store<P, true>(count_of<W, unit_of<A>>(a) * count_of<W, unit_of<B>>(b));
    }
  };

  // A quotient A/B (b ≠ 0) onto an anchored L: the value index (a·Num)/(b·Den) of two counts, one rounded division.
  // ok when the dividend fits four limbs and the divisor one.
  template <num_like L, num_like A, num_like B, policy_flag P>
  struct quotient_count
  {
    static constexpr bool grids = []
    {
      if constexpr (count_target<L, P> && counts_in_units<A> && counts_in_units<B>)
        return anchored<L>;
      else
        return false;
    }();
    // The unit of the quotient's counts, in notches of L.
    static constexpr grid_number scale = []
    {
      if constexpr (grids)
        return unit_of<A> / (unit_of<B> * notch_of<L>);
      else
        return grid_number{1};
    }();
    template <num_like X>
    static consteval grid_int most()
    {
      if constexpr (grids)
        return grid_numerator(abs_bound<X> / unit_of<X>);
      else
        return grid_int{0};
    }
    static constexpr grid_int dividend = most<A>() * grid_numerator(scale);
    static constexpr grid_int divisor  = most<B>() * grid_denominator(scale);
    static constexpr int      bits     = signed_value_bits({-dividend, dividend, -dividend - slot_base<L>,
                                                            dividend - slot_base<L>, grid_numerator(scale),
                                                            raw_lo_exact<L>, raw_hi_exact<L>});
    static constexpr bool     ok       = grids && bits < 256 && divisor.bit_width() <= 63;
    // Both in 31 bits: one double division, exact when truncated, since a quotient below an integer lies at least
    // 1/divisor under it, far more than half a unit in a double's last place. A loop of them vectorizes.
#if defined(LIBQ_MATH_NO_FP)
    static constexpr bool by_double = false;
#else
    static constexpr bool by_double = ok && bits <= 31 && divisor.bit_width() <= 31;
#endif
    using W = std::conditional_t<by_double, std::int32_t, work_int_t<ok ? bits : 0>>;
    using D = std::conditional_t<by_double, std::int32_t, std::int64_t>;

    [[gnu::always_inline]] static constexpr stored_raw<L> store(const A& a, const B& b) noexcept
      requires ok
    {
      const W n{static_cast<W>(value_in_units<W, unit_of<A>>(a) * static_cast<W>(grid_numerator(scale)))};
      const D d{static_cast<D>(value_in_units<D, unit_of<B>>(b) * static_cast<D>(grid_denominator(scale)))};
      // Truncated, with the remainder on the magnitudes, and then rounded away from zero or not.
      constexpr bool n_signed{lower_of<A> < 0}, d_signed{lower_of<B> < 0};
      const bool     neg{(n_signed && n < W{0}) != (d_signed && d < 0)};
      if constexpr (by_double)
      {
        const W q{static_cast<W>(static_cast<double>(n) / static_cast<double>(d))};
        if constexpr (!n_signed && !d_signed)
          return round<std::uint32_t>(false, q, static_cast<std::uint32_t>(n - q * d), static_cast<std::uint32_t>(d));
        else
          return round<std::uint32_t>(neg, q < 0 ? -q : q, magnitude(static_cast<W>(n - q * d)), magnitude(d));
      }
      else if constexpr (std::integral<W>)
      {
        const std::uint64_t un{magnitude(n)}, ud{magnitude(d)};
        return round<std::uint64_t>(neg, static_cast<W>(un / ud), un % ud, ud);
      }
      else
      {
        constexpr std::size_t K{sizeof(W) / sizeof(std::uint64_t)};
        const auto            qr{divmod_small<K>(static_cast<wide_uint<K>>(n.negative() ? -n : n), magnitude(d))};
        return round<std::uint64_t>(neg, static_cast<W>(qr.Quotient), qr.Remainder, magnitude(d));
      }
    }

  private:
    template <std::integral T>
    static constexpr auto magnitude(T v) noexcept
    {
      using V = std::make_unsigned_t<T>;
      return static_cast<V>(v < 0 ? V{0} - static_cast<V>(v) : static_cast<V>(v));
    }
    static constexpr bool may_be_negative = lower_of<A> < 0 || lower_of<B> < 0;
    // −q or q, without a branch, which a sign that changes at random would mispredict.
    [[gnu::always_inline]] static constexpr W signed_quotient(bool neg, W q) noexcept
    {
      if constexpr (!may_be_negative)
        return q;
      else if constexpr (std::integral<W>)
      {
        const W s{static_cast<W>(-static_cast<W>(neg))};
        return static_cast<W>((q ^ s) - s);
      }
      else
        return neg ? W{0} - q : q;
    }
    // No quotient passes an end of L: none is larger than the dividend's count, rounded up.
    static constexpr bool quotients_fit =
      !may_be_negative && raw_lo_exact<L> == grid_int{0} && lower_of<L> == 0 && !(raw_hi_exact<L> < dividend);
    // |quotient| = q + r/d, its sign neg, rounded by P and stored.
    template <typename R>
    [[gnu::always_inline]] static constexpr stored_raw<L> round(bool neg, W q, R r, R d) noexcept
    {
      if constexpr (has_flag(P, snap))
      {
        constexpr round_mode mode{rounding_of(P)};
        const bool           up = [&]
        {
          if constexpr (mode == round_mode::trunc)
            return false;
          else if constexpr (mode == round_mode::floor)
            return may_be_negative && neg && r != 0;
          else if constexpr (mode == round_mode::ceil)
            return !neg && r != 0;
          else if constexpr (mode == round_mode::nearest)
            return r >= d - r;
          else
            return r > d - r || (r == d - r && (static_cast<std::uint64_t>(q) & 1) != 0);
        }();
        q = q + (up ? W{1} : W{0});
      }
      // (The value index is the raw, or the raw and the base of an index.)
      constexpr W base{index_storage<L> ? static_cast<W>(slot_base<L>) : W{0}};
      constexpr W lo{static_cast<W>(raw_lo_exact<L>)}, hi{static_cast<W>(raw_hi_exact<L>)};
      if constexpr (!has_flag(P, snap))
        if (r != 0)
        {
          const W floor{signed_quotient(neg, q) - base - (may_be_negative && neg ? W{1} : W{0})};
          return off_notch<L, P, true>(floor < lo, !(floor < hi));
        }
      const W     raw{signed_quotient(neg, q) - base};
      if constexpr (has_flag(P, clamp) || quotients_fit)
      {
        const W r1{may_be_negative && raw < lo ? lo : raw};
        return {static_cast<raw_t<L>>(!quotients_fit && hi < r1 ? hi : r1), store_status::ok};
      }
      else if constexpr (!is_checked(P) && !has_flag(P, wrap))
        return {static_cast<raw_t<L>>(raw), store_status::ok};
      else if constexpr (std::integral<W> && has_flag(P, wrap) && is_pow2(steps_of<L>() + grid_int{1}))
      {
        using U = std::make_unsigned_t<W>;
        constexpr U mask{static_cast<U>(steps_of<L>())}, first{static_cast<U>(lo)}; // 2^k − 1
        return {static_cast<raw_t<L>>(static_cast<U>(((static_cast<U>(raw) - first) & mask) + first)),
                store_status::ok};
      }
      else
      {
        if (!(raw < lo) && !(hi < raw)) [[likely]]
          return {static_cast<raw_t<L>>(raw), store_status::ok};
        if constexpr (has_flag(P, wrap))
        {
          if constexpr (std::integral<W>)
            return {raw_from_offset<L>(past_range_slot<L, false>(std::int64_t{raw} - std::int64_t{lo})),
                    store_status::ok};
          else
            return {raw_from_offset<L>(past_range_slot<L, false>(raw - lo)), store_status::ok};
        }
        else
          return {raw_t<L>{}, store_status::overflow};
      }
    }
  };
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_COUNT_SLOT_HPP
