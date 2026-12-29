// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_ASSIGN_EXACT_HPP
#define LIBQ_ID_DETAIL_ASSIGN_EXACT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/grid.hpp>
#include <q/id/detail/call_policy.hpp>

#include <optional>

// The exact store (assign_exact), and what every store shares: the out-of-range cascade, failure reports,
// the grids of the overshoot and the carry, and the same-notch wide mapping.
namespace q::detail
{
  // Whether any out-of-range handler would run. When not (unsafe without an action),
  // the store skips its range branch, and the loop vectorizes.
  template <num_like L, typename P, typename A>
  inline constexpr bool needs_runtime_range_check =
    clamp_action<plain_t<A>> || wrap_action<plain_t<A>> || error_action<plain_t<A>>
    || range_handled(store_flags_of<L, plain_t<P>::Flags>);

  // The cascade: a clamp or wrap action, then the clamp or wrap flag, then an on_error action, then range_fail.
  // True when a handler resolved the store. The callers say how clamp and wrap store;
  // Wrappable is false where there is no wrap action.
  template <bool Wrappable, num_like L, typename P, typename A, typename DoClamp, typename DoWrap>
  constexpr bool dispatch_out_of_range(L& lhs, P&& policy, A&& action, DoClamp do_clamp, DoWrap do_wrap)
  {
    using PA = plain_t<A>;
    // A point grid cannot wrap: its period is 0. (A point type with wrap still comes out of arithmetic, x * 0_q.)
    static_assert(!point_grid<L> || clamp_action<PA>
                    || !(wrap_action<PA> || (uses_flag<L, P, wrap> && !uses_flag<L, P, clamp>)),
                  "libq: wrap onto a point grid - a point has no period to fold by; store the point itself, or "
                  "use clamp or the default policy");
    if constexpr (clamp_action<PA>)
    {
      do_clamp();
      return true;
    }
    else if constexpr (Wrappable && wrap_action<PA>)
    {
      do_wrap();
      return true;
    }
    else if constexpr (uses_flag<L, P, clamp>)
    {
      do_clamp();
      return true;
    }
    else if constexpr (uses_flag<L, P, wrap>)
    {
      do_wrap();
      return true;
    }
    else if constexpr (error_action<PA>) // on_error replaces the failure, not a clamp or wrap
    {
      action.Fn(lhs, error::overflow, error_message(error::overflow));
      return true;
    }
    else
      return range_fail(policy);
  }

  // A failure goes to an on_error action when there is one, else to the policy.
  template <typename L, typename P, typename A>
  constexpr void report_failure(L& lhs, P& policy, A& action, error code)
  {
    if constexpr (error_action<plain_t<A>>)
      action.Fn(lhs, code, error_message(code));
    else
      policy.report(code);
  }

  // The overshoot: the source minus the limit it was clamped to, exactly, as a num.
  // Its grid is the source's grid minus L's limits as a two-point grid. The source's grid is a num's own,
  // an integer type's limits, a double's whole range on its least subnormal (about 2100 bits),
  // a long double's stand-in range (±2^1100 on 2^-1130), or a rational's 64-bit range. ±∞ reports the grid's end.
  template <typename R>
  constexpr grid overshoot_source_grid()
  {
    if constexpr (num_like<R>)
      return grid_of<R>;
    else if constexpr (std::integral<R>)
      return grid{grid_number{std::numeric_limits<R>::min()}, grid_number{std::numeric_limits<R>::max()}};
    else if constexpr (wide_float<R>)
    {
      const grid_number big{grid_int{1} << 1100}, tiny{grid_number{1} / grid_number{grid_int{1} << 1130}};
      return grid{interval{-big, big}, tiny};
    }
    else if constexpr (std::floating_point<R>)
    {
      const grid_number top{static_cast<double>(std::numeric_limits<R>::max())};
      return grid{interval{-top, top}, grid_number{static_cast<double>(std::numeric_limits<R>::denorm_min())}};
    }
    else // rational: |Num| < 2^64, |Den| ≤ 2^63
    {
      const grid_number top{grid_int{~std::uint64_t{0}}};
      return grid{interval{-top, top}, max_denominator{grid_number{grid_int{1} << 63}}};
    }
  }

  // L's limits as a two-point grid (a point L: the point).
  template <num_like L>
  inline constexpr grid limits_grid{lower_of<L> == upper_of<L>
                                      ? grid{lower_of<L>}
                                      : grid{interval{lower_of<L>, upper_of<L>}, upper_of<L> - lower_of<L>}};
  template <num_like L, typename R>
  constexpr grid clamp_overshoot_grid()
  {
    return overshoot_source_grid<R>() - limits_grid<L>;
  }
  template <num_like L, typename R>
  using clamp_overshoot_t = q::id<q::key{clamp_overshoot_grid<L, R>()}>;

  // An exact value of Result's grid as Result, for any storage.
  template <num_like Result, std::size_t K>
  constexpr Result exact_value_result(const wide_rational<K>& v) noexcept
  {
    if constexpr (fraction_storage<Result>)
      return Result::from_raw(fraction_raw_of<raw_t<Result>>(v), unsafe);
    else if constexpr (rational_storage<Result>)
      return Result::from_raw(rational_of(v), unsafe);
    else if constexpr (point_storage<Result>)
      return Result::from_raw(raw_t<Result>{}, unsafe);
    else
      return exact_result<Result>(v);
  }

  // The overshoot from its exact value (the source minus the limit).
  template <num_like L, typename R, std::size_t K>
  constexpr auto make_clamp_overshoot(const wide_rational<K>& over)
  {
    return exact_value_result<clamp_overshoot_t<L, R>>(over);
  }
  // The overshoot of ±∞: the grid's end of that sign.
  template <num_like L, typename R>
  constexpr auto infinite_clamp_overshoot(bool negative)
  {
    using T = clamp_overshoot_t<L, R>;
    return exact_value_result<T>(exact_of<exact_limbs<T>>(negative ? lower_of<T> : upper_of<T>));
  }

  // The carry is a num whose grid holds every carry the source can produce,
  // ⌊(v − Lower)/period⌋ over the source's range, so minutes += carry compiles for every source.
  // The period is the span plus one notch, the span alone on a continuous grid.
  template <num_like L, typename R>
  constexpr grid wrap_carry_grid()
  {
    constexpr grid        G{grid_of<L>};
    constexpr grid_number period{G.Upper - G.Lower + G.Notch};
    if constexpr (period == grid_number{0})
      return grid{grid_number{0}};
    else
    {
      constexpr interval source{overshoot_source_grid<R>().interval()};
      const auto carry_of = [&](const grid_number& v)
      {
        return grid_round<round_mode::floor>((v - G.Lower) / period);
      };
      return grid{carry_of(source.Lower), carry_of(source.Upper)};
    }
  }

  // The carry from the exact fold count q, or from the carry num of another source kind.
  template <num_like L, typename R, typename Q>
  constexpr auto make_wrap_carry(const Q& q)
  {
    static constexpr key carry_key{wrap_carry_grid<L, R>()}; // (once, not at every mention of C)
    using C = q::id<carry_key>;
    if constexpr (std::integral<Q> && notched<C> && !wide_valued<C>)
    {
      C carry;
      from_value(carry, static_cast<std::int64_t>(q)); // in the carry grid by construction
      return carry;
    }
    else if constexpr (std::integral<Q> || num_like<Q>)
      return exact_value_result<C>(exact_of(q));
    else
      return exact_value_result<C>(wide_rational<sizeof(Q) / sizeof(std::uint64_t)>{q, Q{1}});
  }

  // The exact value of a scalar source, for a store into L.
  template <num_like L, typename R>
  constexpr auto exact_of_source(const R& rhs)
  {
    if constexpr (std::floating_point<R>)
      return exact_of_double<L>(static_cast<double>(rhs)); // a float or double: exact
    else if constexpr (std::integral<R>)
      return exact_of(rhs); // any width (__int128 too)
    else
      return exact_of(rational{rhs});
  }

  // Clamp or wrap of an integer v in [SrcLo, SrcHi] onto a unit-notch integer grid, exactly.
  // v − Lower and the period may need 65 bits, so the work type is sized from all of them.
  template <num_like L, grid_int SrcLo, grid_int SrcHi>
  struct unit_fold
  {
    static constexpr grid_int lo = grid_numerator(lower_of<L>);
    static constexpr grid_int hi = grid_numerator(upper_of<L>);
    using W = work_int_t<signed_value_bits({SrcLo, SrcHi, lo, hi, SrcLo - hi, SrcHi - lo, hi - lo + grid_int{1}})>;

    static constexpr W lower = static_cast<W>(lo);
    static constexpr W upper = static_cast<W>(hi);
    static constexpr W span  = static_cast<W>(hi - lo);

    // v = Lower + carry·(span + 1) + offset, 0 ≤ offset ≤ span.
    struct folded
    {
      W Carry;
      W Offset;
    };
    // A source at most one period past either limit, as a sum of two values of L is: one add folds it.
    static constexpr bool one_period =
      !(SrcLo < lo - (hi - lo + grid_int{1})) && !(hi + (hi - lo + grid_int{1}) < SrcHi);

    static constexpr folded fold(const W& v) noexcept
    {
      const W o{v - lower}, period{span + W{1}};
      if constexpr (one_period)
      {
        if (o < W{0})
          return {W{0} - W{1}, o + period};
        if (span < o)
          return {W{1}, o - period};
        return {W{0}, o};
      }
      else
      {
        const auto [q, w] = floor_divmod(o, period);
        return {q, w};
      }
    }
  };

  // The integer range of a source: its type's limits, or ±2^64.
  template <typename R>
  inline constexpr grid_int source_lo = []
  {
    if constexpr (std::integral<R>)
      return grid_int{std::numeric_limits<R>::min()};
    else
      return -(grid_int{1} << 64);
  }();
  template <typename R>
  inline constexpr grid_int source_hi = []
  {
    if constexpr (std::integral<R>)
      return grid_int{std::numeric_limits<R>::max()};
    else
      return grid_int{1} << 64;
  }();

  // A value within L's limits but off its denominator bound, rounded onto it.
  // The limits are on the bound, so the result stays in range.
  template <num_like L, typename P, std::size_t K>
  constexpr wide_rational<std::max(K, exact_limbs<L>)> onto_bound(const wide_rational<K>& v) noexcept
  {
    return round_to_bound<L, P>(wide_rational<std::max(K, exact_limbs<L>)>{v});
  }

  // assign_exact: an exact value into L, wherever neither int64 nor the 64-bit rational holds every value:
  // a wide raw on either side, fine doubles, mul<Out>, parse, sum. It rounds, checks the range,
  // and runs the usual cascade. R is the source type, for the grids of the overshoot and the carry.
  // wide_folded: x folded into [lo, hi), x − q·span with q = ⌊(x − lo)/span⌋, and q.
  template <std::size_t K>
  struct wide_folded
  {
    wide_rational<K> Value;
    wide_sint<K>     Carry;
  };
  template <std::size_t K>
  constexpr wide_folded<K> wide_fold(const wide_rational<K>& x, const wide_rational<K>& lo, const wide_rational<K>& hi)
  {
    const wide_rational<K> span{hi + -lo}, t{(x + -lo) / span};
    const auto             q{floor_divmod(t.Num, t.Den).Quot};
    return {x + -(wide_rational<K>{q, wide_sint<K>{1}} * span), q};
  }

  template <typename R, num_like L, typename P, typename A, std::size_t K>
  constexpr L& assign_exact(L& lhs, const wide_rational<K>& v, P&& policy, A&& action)
  {
    auto fail = [&](error code) { report_failure(lhs, policy, action, code); };
    if constexpr (fraction_storage<L>)
    {
      // A continuous grid past 64 bits: the reduced value itself. (Its raw is sized from the limits and the bound.)
      constexpr std::size_t   KK{std::max(K, exact_limbs<L>)};
      const wide_rational<KK> lo{exact_of<KK>(lower_of<L>)}, hi{exact_of<KK>(upper_of<L>)};
      auto store = [&](const wide_rational<KK>& x)
      {
        // A denominator past the bound is off the grid: rounded, or rounding_error.
        constexpr wide_rational<KK> bound{exact_of<KK>(grid_of<L>.MaxDenominator)};
        if (bound.Num < reduced(x).Den) [[unlikely]]
        {
          if constexpr (uses_flag<L, P, snap>)
          {
            lhs = L::from_raw(fraction_raw_of<raw_t<L>>(onto_bound<L, plain_t<P>>(x)), unsafe);
            return;
          }
          else if (std::is_constant_evaluated() || is_checked(store_flags_of<L, plain_t<P>::Flags>))
            return fail(error::rounding_error);
        }
        lhs = L::from_raw(fraction_raw_of<raw_t<L>>(x), unsafe);
      };
      wide_rational<KK> x{v};
      // Round first: a value just past a limit may round onto it.
      if constexpr (uses_flag<L, P, snap>)
        x = round_to_bound<L, plain_t<P>>(x);
      if (x < lo || hi < x) [[unlikely]]
      {
        const bool low{x < lo};
        dispatch_out_of_range<true>(
          lhs, policy, action,
          [&]
          {
            store(low ? lo : hi);
            if constexpr (clamp_action<plain_t<A>>) // the source minus the limit
              action.Fn(lhs, make_clamp_overshoot<L, R>(wide_rational<KK>{v} + -(low ? lo : hi)));
          },
          [&]
          {
            const auto f{wide_fold(x, lo, hi)};
            store(f.Value);
            if constexpr (wrap_action<plain_t<A>>)
              action.Fn(lhs, make_wrap_carry<L, R>(f.Carry));
          });
        return lhs;
      }
      store(x);
      return lhs;
    }
    else if constexpr (rational_storage<L>)
    {
      // L holds 64-bit values: narrow through the rational. A value that does not fit may still lie within the limits:
      // a policy that rounds puts it onto the bound first. Past a limit the cascade runs on the wide value;
      // else it is off the grid or does not fit.
      // (A range hook gets a number on R's grid, so its cascade runs here too.)
      constexpr bool hooked{!no_range_hook<A>};
      auto           r{try_rational(v)};
      if (hooked || !r) [[unlikely]]
      {
        constexpr std::size_t KK{std::max(K, exact_limbs<L>)};
        wide_rational<KK>     x{v};
        if constexpr (uses_flag<L, P, snap>)
        {
          x = round_to_bound<L, plain_t<P>>(x);
          r = try_rational(x);
        }
        if (hooked || !r)
        {
          const wide_rational<KK> lo{exact_of<KK>(lower_of<L>)}, hi{exact_of<KK>(upper_of<L>)};
          const bool              low{x < lo};
          if (!low && !(hi < x))
          {
            if (r)
              assignment<L, rational>::store_checked(lhs, *r, policy, action);
            else
              fail(error::rounding_error);
            return lhs;
          }
          dispatch_out_of_range<true>(
            lhs, policy, action,
            [&]
            {
              assignment<L, rational>::assign(lhs, low ? lower64<L> : upper64<L>, policy, no_action{});
              if constexpr (clamp_action<plain_t<A>>) // the source minus the limit
                action.Fn(lhs, make_clamp_overshoot<L, R>(wide_rational<KK>{v} + -(low ? lo : hi)));
            },
            [&]
            {
              // Folded into [lo, hi): within 64 bits unless x is off the bound.
              const auto f{wide_fold(x, lo, hi)};
              const auto within{try_rational(f.Value)};
              if (!within)
                return fail(error::rounding_error);
              assignment<L, rational>::assign(lhs, *within, policy, no_action{});
              if constexpr (wrap_action<plain_t<A>>)
                action.Fn(lhs, make_wrap_carry<L, R>(f.Carry));
            });
          return lhs;
        }
      }
      if constexpr (!hooked)
        assignment<L, rational>::assign(lhs, *r, policy, action);
      return lhs;
    }
    else
    {
      const auto slot = [&]
      {
        if constexpr (point_storage<L>)
        {
          // One value and no lattice to divide by: the slot below it, its own, or the one above.
          constexpr std::size_t KP{std::max(K, exact_limbs<L>)};
          using W = wide_sint<KP>;
          const auto c{wide_rational<KP>{v} <=> exact_of<KP>(lower_of<L>)};
          return exact_index_result<KP>{c < 0 ? W{-1} : W{c > 0 ? 1 : 0}, true};
        }
        else
          return exact_index<L, rounding_for<L, plain_t<P>>>(v);
      }();
      using I = decltype(slot.Index);
      constexpr std::size_t KK{sizeof(I) / sizeof(std::uint64_t)};
      const I               index{slot.Index};
      const bool            inexact{!slot.Exact && !uses_flag<L, P, snap> && policy.checks_rounding()};
      constexpr I           count{static_cast<I>(steps_of<L>())};
      // Without rounding, the range test reads the value itself, before the notch:
      // a value off the notch past a limit is out of range.
      bool low{index.negative()}, out{low || index > count};
      if constexpr (!uses_flag<L, P, snap>)
        if (!slot.Exact)
        {
          const wide_rational<KK> x{v};
          low = x < exact_of<KK>(lower_of<L>);
          out = low || exact_of<KK>(upper_of<L>) < x;
        }
      if (out) [[unlikely]]
      {
        if (dispatch_out_of_range<true>(
              lhs, policy, action,
              [&]
              {
                lhs = L::from_raw(raw_of_slot<L>(low ? I{0} : count), unsafe);
                if constexpr (clamp_action<plain_t<A>>)
                {
                  const auto over{v + wide_rational<KK>{I{-1}, I{1}}
                                        * exact_of<KK>(low ? lower_of<L> : upper_of<L>)};
                  action.Fn(lhs, make_clamp_overshoot<L, R>(over));
                }
              },
              [&]
              {
                if (inexact)
                  fail(error::rounding_error); // folds off the notch too
                else
                {
                  const auto [q, w] = floor_divmod(index, count + I{1});
                  lhs = L::from_raw(raw_of_slot<L>(w), unsafe);
                  if constexpr (wrap_action<plain_t<A>>)
                    action.Fn(lhs, make_wrap_carry<L, R>(q));
                }
              }))
          return lhs;
      }
      if (inexact) [[unlikely]]
      {
        fail(error::rounding_error);
        return lhs;
      }
      lhs = L::from_raw(raw_of_slot<L>(index), unsafe);
      return lhs;
    }
  }

  // Wide stores on equal notches: R's raw plus a constant is L's raw.
  template <num_like L, num_like R>
  inline constexpr bool same_notch_raws =
    notched<L> && notch_of<L> == notch_of<R> && !point_storage<L> && !point_storage<R> // so integer raws
    && grid_divides_evenly(lower_of<R> - lower_of<L>, notch_of<L>);                     // on one lattice
  // The shift: the offset between the Lowers in notches, plus the raws of the Lowers. Exact on unanchored lattices too.
  template <num_like L, num_like R>
  inline constexpr grid_int same_notch_shift =
    exact_quotient(lower_of<R> - lower_of<L>, notch_of<L>) + raw_lo_exact<L> - raw_lo_exact<R>;
  template <num_like L, num_like R>
  inline constexpr int same_notch_bits = signed_value_bits({raw_lo_exact<R>, raw_hi_exact<R>,
                                                            raw_lo_exact<R> + same_notch_shift<L, R>,
                                                            raw_hi_exact<R> + same_notch_shift<L, R>,
                                                            raw_lo_exact<L>, raw_hi_exact<L>});
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_ASSIGN_EXACT_HPP
