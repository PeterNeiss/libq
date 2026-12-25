// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_STORAGE_HPP
#define LIBQ_ID_DETAIL_STORAGE_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/introspection.hpp>

#include <algorithm>
#include <bit>
#include <initializer_list>
#include <utility>

// How a num's value lives in its raw (the storage concepts), the conversions between raw and value, the grid shapes,
// and the rounding of quotients that the stores share.
namespace q::detail
{
  // The storage is a function of the grid alone (grid.hpp raw_for). The leaves partition every num:
  //
  //   value_storage: the raw IS the value
  //     rational_storage        a 64-bit rational
  //     fraction_storage        a wide_rational (continuous, past 64 bits)
  //     integer_value_storage   a builtin integer
  //   multiple_storage          a builtin integer, value/Notch ≠ value: a lattice through 0 with values below 0
  //   index_storage: the raw is a 0-based slot index; value = Lower + raw·Notch
  //     point_storage           empty: one slot, the value is in the type
  //     integer_index_storage   a builtin integer
  //     wide_index_storage      a wide_int (more than 2^64 slots)
  //   integer_storage = index_storage | integer_value_storage | multiple_storage
  //
  // Concepts, so that the groups subsume their leaves and can constrain helpers.
  template <typename B>
  concept rational_storage = num_like<B> && std::same_as<raw_t<B>, rational>;

  // A continuous grid past 64 bits: a reduced fraction of as many limbs as its limits need.
  template <typename B>
  concept fraction_storage = num_like<B> && wide_rational_like<raw_t<B>>;

  template <typename B>
  concept integer_value_storage =
    num_like<B> && std::integral<raw_t<B>> && raw_counts_from_zero<grid_of<B>> && bool(notch_of<B> == 1);

  template <typename B>
  concept multiple_storage =
    num_like<B> && std::integral<raw_t<B>> && raw_counts_from_zero<grid_of<B>> && bool(notch_of<B> != 1);

  template <typename B>
  concept integer_index_storage = num_like<B> && std::integral<raw_t<B>> && !raw_counts_from_zero<grid_of<B>>;

  // A point's raw acts as index slot 0.
  template <typename B>
  concept point_storage = num_like<B> && std::same_as<raw_t<B>, point_slot>;

  // The values need the exact wide paths (id/detail/wide_value.hpp).
  template <typename B>
  concept wide_index_storage = num_like<B> && wide_integer<raw_t<B>>;

  template <typename B>
  concept value_storage = rational_storage<B> || fraction_storage<B> || integer_value_storage<B>;

  template <typename B>
  concept index_storage = point_storage<B> || integer_index_storage<B> || wide_index_storage<B>;

  template <typename B>
  concept integer_storage = index_storage<B> || integer_value_storage<B> || multiple_storage<B>;

  // The same raw type and encoding: only then does one num's raw mean the same as another's.
  // ({200, 300} holds an index, {5, 100} the value.)
  template <num_like L, num_like R>
  inline constexpr bool same_storage = std::is_same_v<raw_t<L>, raw_t<R>> && index_storage<L> == index_storage<R>;

  // Grid shapes:
  //   - notched: Notch != 0 (a point may still have Notch 0).
  //   - point_grid: Lower == Upper.
  //   - wide_valued: values past 64 bits, by a wide raw or by grid numbers past 64 bits. They take the exact paths
  //     of id/detail/wide_value.hpp.
  template <num_like B>
  inline constexpr bool notched = notch_of<B> != 0;

  template <num_like B>
  inline constexpr bool point_grid = lower_of<B> == upper_of<B>;

  // The lattice passes through 0, so every value is a whole number of notches, the value index J = value/Notch.
  // Unanchored grids ({{0.5, 10.5}, 1}) take the paths that work from Lower.
  template <num_like B>
  inline constexpr bool anchored = grid_of<B>.anchored();

  template <num_like B>
  inline constexpr bool wide_grid_numbers =
    !fits_rational(grid_of<B>.Lower) || !fits_rational(grid_of<B>.Upper)
    || !fits_rational(grid_of<B>.Notch);

  // A lattice whose values pass the 64-bit rational although its limits fit:
  // {{-1.2e19, 1.2e19}, 1.5} needs numerators to 2.4e19.
  template <num_like B>
  inline constexpr bool lattice_past_rational =
    grid_of<B>.Notch != 0
    && (grid_int{std::numeric_limits<std::int64_t>::max()} < den_bound(grid_of<B>)
        || grid_int{std::numeric_limits<std::uint64_t>::max()} < num_bound(grid_of<B>));

  // Values past the 64-bit rational: a wide index, grid numbers past 64 bits, a lattice past it,
  // or a fraction raw (a bounded continuous grid can need one).
  template <num_like B>
  inline constexpr bool wide_valued =
    wide_index_storage<B> || wide_grid_numbers<B> || lattice_past_rational<B> || fraction_storage<B>;

  // Whether a num converts to the 64-bit rational. A lattice past it still does,
  // and the conversion reports the values that do not fit.
  template <num_like B>
  inline constexpr bool rational_readable =
    !wide_valued<B>
    || (lattice_past_rational<B> && !wide_index_storage<B> && !wide_grid_numbers<B> && !fraction_storage<B>);

  template <num_like B>
  constexpr auto exact_of(const B& b); // wide_value.hpp

  // The value indices of the limits (0 on a continuous grid), exactly, and as 64-bit rationals where both fit.
  template <num_like B>
  inline constexpr grid_number lower_index_of = notched<B> ? lower_of<B> / notch_of<B> : grid_number{0};
  template <num_like B>
  inline constexpr grid_number upper_index_of = notched<B> ? upper_of<B> / notch_of<B> : grid_number{0};
  template <num_like B>
  inline constexpr bool value_indices_fit64 =
    notched<B> && fits_rational(lower_index_of<B>) && fits_rational(upper_index_of<B>);
  template <num_like B>
  inline constexpr rational lower_index64 = to_rational(lower_index_of<B>);
  // Lower/Notch is an integer within int64.
  template <num_like B>
  inline constexpr bool lower_index_fits_int64 =
    notched<B> && grid_denominator(lower_index_of<B>) == grid_int{1}
    && !(lower_index_of<B> < grid_number{std::numeric_limits<std::int64_t>::min()})
    && !(grid_number{std::numeric_limits<std::int64_t>::max()} < lower_index_of<B>);
  template <num_like B>
  inline constexpr rational upper_index64 = to_rational(upper_index_of<B>);
  // Every value index of an anchored grid fits int64, so value_index<std::int64_t> is exact.
  template <num_like B>
  inline constexpr bool value_indices_fit_int64 =
    notched<B> && anchored<B> && !(lower_index_of<B> < grid_number{std::numeric_limits<std::int64_t>::min()})
    && !(grid_number{std::numeric_limits<std::int64_t>::max()} < upper_index_of<B>);

  // Index raw → double in one IEEE operation. With Notch p/q the value is J·p/q.
  // Where |J·p| and q are at most 2^53, both are exact doubles, so double(J·p) / double(q)
  // is the correctly rounded quotient (a multiplication for a power-of-two q).
  struct index_double_codec
  {
    bool         Ok;
    std::int64_t LowerIndex; // Lower / Notch, 0 for a raw that counts from 0
    std::int64_t P;          // Notch numerator
    double       Q;          // Notch denominator
  };
  template <num_like B>
  inline constexpr index_double_codec index_double = []
  {
    if constexpr ((!integer_index_storage<B> && !multiple_storage<B>) || !anchored<B> || wide_valued<B>
                  || !value_indices_fit64<B>)
      return index_double_codec{};
    else
    {
      constexpr std::uint64_t k53{std::uint64_t{1} << 53};
      const rational          n{notch64<B>};
      const auto              lo{lower_index64<B>}, hi{upper_index64<B>};
      if (abs_den(n.Den) > k53)
        return index_double_codec{};
      const std::uint64_t m{lo.Num > hi.Num ? lo.Num : hi.Num}; // max |J|
      if (m > k53 / n.Num)
        return index_double_codec{};
      return index_double_codec{
        true, multiple_storage<B> ? 0 : signed_numerator(lo), static_cast<std::int64_t>(n.Num),
        static_cast<double>(abs_den(n.Den))};
    }
  }();

  // R's interval cannot hold 0, so a / b is a plain num (id/detail/division.hpp).
  template <num_like R>
  inline constexpr bool divisor_excludes_zero = (lower_of<R> > 0) || (upper_of<R> < 0);

  // The limits truncated toward zero, modulo 2^64 (exact on the grids within int64 that read them).
  template <num_like B>
  inline constexpr std::int64_t lower_int64 = static_cast<std::int64_t>(lower64<B>);

  template <num_like B>
  inline constexpr std::int64_t upper_int64 = static_cast<std::int64_t>(upper64<B>);

  // The largest index; 0 when it does not fit uint64, on grids with a wide index, which take the wide paths.
  template <num_like B>
  inline constexpr std::uint64_t max_index_of = max_index(grid_of<B>);
  // The same at any width, computed once for each type.
  template <num_like B>
  consteval grid_int steps_of()
  {
    static constexpr grid_int steps = grid_of<B>.step_count();
    return steps;
  }

  // Every value and every slot fits int64: the gate of the integer fast paths. {0, 2^64−1} takes the exact paths.
  template <num_like B>
  inline constexpr bool values_fit_int64 =
    !wide_valued<B> && fits_int64(interval_of<B>)
    && (value_storage<B> || std::in_range<std::int64_t>(max_index_of<B>));

  // Every value's reduced parts fit int64 too: a value within int64 can still have a numerator past it.
  template <num_like B>
  inline constexpr bool fraction_fits_int64 = []
  {
    if constexpr (!values_fit_int64<B>)
      return false;
    else
      return !(grid_int{std::numeric_limits<std::int64_t>::max()} < num_bound(grid_of<B>));
  }();

  // The notch and Lower are integers, so every value is one.
  template <grid G>
  inline constexpr bool integer_notch =
    grid_denominator(G.Notch) == grid_int{1} && G.Notch != 0 && grid_denominator(G.Lower) == grid_int{1};

  // Every value an integer: an integer lattice or an integer point.
  template <grid G>
  inline constexpr bool integer_grid =
    integer_notch<G> || (G.Lower == G.Upper && grid_denominator(G.Lower) == grid_int{1});
  template <num_like B>
  inline constexpr bool integer_lattice = integer_grid<grid_of<B>>;

  // An index grid: every value an integer from 0 up, within int64.
  template <grid G>
  inline constexpr bool index_shaped = integer_grid<G> && !(G.Lower < 0) && fits_int64(G.interval());

  // Converts the type, not the representation.
  template <num_like B>
  [[nodiscard]] constexpr raw_t<B> raw_cast(auto value) noexcept
  {
    return static_cast<raw_t<B>>(value);
  }

  // The raw widened to int64; to_value(b) is the value. On an index raw the two differ.
  template <num_like B>
    requires(!wide_index_storage<B>) // a wide raw does not fit int64: use the exact wide path
  constexpr std::int64_t raw_int64(B b) noexcept
  {
    return static_cast<std::int64_t>(b.raw());
  }

  // ⌊a / b⌋ for grid numbers (b > 0).
  consteval grid_int floor_quotient(const grid_number& a, const grid_number& b)
  {
    const grid_int n{grid_numerator(a) * grid_denominator(b)}, d{grid_denominator(a) * grid_numerator(b)};
    const grid_int q{n / d};
    return (n % d != grid_int{0} && n.negative()) ? q - grid_int{1} : q;
  }

  // Integer Lower, notch 1/nd, and every value·nd within int64: value ↔ raw is pure integer arithmetic.
  template <num_like B>
  inline constexpr bool q_format_fits = []
  {
    if constexpr (!values_fit_int64<B>) // (first: the 64-bit views below need it)
      return false;
    else if constexpr (abs_den(lower64<B>.Den) != 1 || notch64<B>.Num != 1)
      return false;
    else // every value·nd (so Lower·nd and raw + Lower·nd) in int64
    {
      constexpr grid_number nd{grid_denominator(notch_of<B>)};
      return !(lower_of<B> * nd < grid_number{std::numeric_limits<std::int64_t>::min()})
          && !(grid_number{std::numeric_limits<std::int64_t>::max()} < upper_of<B> * nd);
    }
  }();

  // Every value of a notched lattice as n/K with n = slot·S + M, in integers: Notch = S/K and Lower = M/K over their
  // common denominator. (A Q format has S = 1 and M = Lower·K.) Ok when every slot·S and every n fit int64.
  // MaxDen bounds a source's denominator for the store's shortcut, so that num·K, M·aden and aden·S stay in int64
  // (|num| ≤ |value|·aden, and every in-range |value| is at most Mag); 0 when no denominator does.
  struct lattice_codec_t
  {
    std::int64_t  K, S, M;
    std::uint64_t MaxDen;
    bool          Ok;
  };
  template <num_like L>
  inline constexpr lattice_codec_t lattice_codec = []
  {
    constexpr lattice_codec_t no{0, 0, 0, 0, false};
    if constexpr (!values_fit_int64<L> || !notched<L> || point_storage<L>)
      return no;
    else
    {
      constexpr std::uint64_t cap{static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())};
      const rational          n{notch64<L>}, lo{lower64<L>};
      const std::uint64_t     dn{abs_den(n.Den)}, dl{abs_den(lo.Den)};
      std::uint64_t           k;
      if (mul_overflow(dn / std::gcd(dn, dl), dl, &k) || k > cap)
        return no;
      std::uint64_t s, mm;
      if (mul_overflow(n.Num, k / dn, &s) || s > cap || mul_overflow(lo.Num, k / dl, &mm) || mm > cap)
        return no;
      const std::int64_t m{with_sign(lo.Den < 0, mm)};
      // The largest slot·S, and Upper·K = M + that one.
      std::int64_t span, top;
      if (mul_overflow(static_cast<std::int64_t>(max_index_of<L>), static_cast<std::int64_t>(s), &span)
          || add_overflow(m, span, &top))
        return no;
      // Mag, above every in-range |value|: ⌈max(|Lower|, |Upper|)⌉ + 1, from the grid numbers (|Lower| may be 2^63).
      std::uint64_t      max_den{0};
      constexpr grid_int mag_g{floor_quotient(abs_bound<L>, grid_number{1}) + grid_int{2}}; // ≥ the ceiling + 1
      if constexpr (mag_g < grid_int{std::int64_t{1} << 62})
      {
        const std::uint64_t mag{static_cast<std::uint64_t>(mag_g)};
        std::uint64_t       km, kms;
        if (!mul_overflow(k, mag, &km) && !mul_overflow(km, std::uint64_t{4}, &kms))
        {
          const std::uint64_t by_num{cap / kms}; // num·K and M·aden each below cap/2
          const std::uint64_t by_den{cap / s};   // aden·S
          max_den = by_num < by_den ? by_num : by_den;
        }
      }
      return lattice_codec_t{static_cast<std::int64_t>(k), static_cast<std::int64_t>(s), m, max_den, true};
    }
  }();

  // t = Quot·m + Rem with 0 ≤ Rem < m: division rounded toward −∞, the fold of every wrap.
  // A wide int divides once for both.
  template <typename W>
  struct floored
  {
    W Quot, Rem;
  };
  template <raw_integer W>
  [[nodiscard]] constexpr floored<W> floor_divmod(const W& t, const W& m) noexcept
  {
    floored<W> f;
    if constexpr (wide_integer<W>)
    {
      auto [q, r] = W::divmod(t, m);
      f = {q, r};
    }
    else
      f = {t / m, t % m};
    if (f.Rem < W{0})
    {
      f.Rem += m;
      f.Quot -= W{1};
    }
    return f;
  }

  // ⌊n / D⌋ and the remainder for a constant D > 0: a shift for a power of two, multiplications by the reciprocal
  // for any other D of one limb.
  template <typename W, typename Rem>
  struct constant_floored
  {
    W   Quot;
    Rem Remainder;
  };
  template <grid_int D>
  inline constexpr bool constant_divisor = is_pow2(D) || D.bit_width() <= 64;
  template <grid_int D, raw_integer W>
    requires constant_divisor<D>
  [[gnu::always_inline]] constexpr auto floor_divmod_constant(const W& n) noexcept
  {
    if constexpr (is_pow2(D))
    {
      constexpr int s{bit_width_of(D) - 1};
      const W       q{n >> s};
      if constexpr (std::integral<W>)
        return constant_floored<W, std::uint64_t>{q, static_cast<std::uint64_t>(n - (q << s))};
      else if constexpr (s <= 63)
        return constant_floored<W, std::uint64_t>{q, n.Word[0] & ((std::uint64_t{1} << s) - 1)};
      else
        return constant_floored<W, W>{q, n - (q << s)};
    }
    else if constexpr (std::integral<W>)
    {
      const auto [q, r] = floor_divmod(n, static_cast<W>(D));
      return constant_floored<W, std::uint64_t>{q, static_cast<std::uint64_t>(r)};
    }
    else
    {
      // Limb by limb on the magnitude, by the reciprocal of the normalized D (limb::div_preinv).
      constexpr std::size_t   K{sizeof(W) / sizeof(std::uint64_t)};
      constexpr std::uint64_t d{static_cast<std::uint64_t>(D)};
      constexpr int           s{std::countl_zero(d)};
      constexpr std::uint64_t dn{d << s}, inv{limb::reciprocal(dn)};
      const bool              neg{n.negative()};
      const wide_uint<K>      u{static_cast<wide_uint<K>>(neg ? -n : n)};
      W                       q{0};
      std::uint64_t           rem{s == 0 ? std::uint64_t{0} : u.Word[K - 1] >> (64 - s)};
      for (std::size_t i = K; i-- > 0;)
      {
        const std::uint64_t lo{s == 0 ? u.Word[i]
                                      : (u.Word[i] << s) | (i > 0 ? u.Word[i - 1] >> (64 - s) : std::uint64_t{0})};
        const auto          qr{limb::div_preinv(rem, lo, dn, inv)};
        q.Word[i] = qr.Hi;
        rem       = qr.Lo;
      }
      rem >>= s;
      if (!neg)
        return constant_floored<W, std::uint64_t>{q, rem};
      return rem == 0 ? constant_floored<W, std::uint64_t>{-q, 0}
                      : constant_floored<W, std::uint64_t>{~q, d - rem}; // −q − 1
    }
  }

  // A signed slot offset folded onto L's slots 0 … max_index: a wrap by the period.
  template <num_like L>
  inline constexpr std::int64_t slot_period = static_cast<std::int64_t>(max_index_of<L>) + 1;
  template <num_like L>
  constexpr std::uint64_t fold_slot(std::int64_t offset) noexcept
  {
    const std::int64_t w{offset % slot_period<L>};
    return static_cast<std::uint64_t>(w < 0 ? w + slot_period<L> : w);
  }

  // The slot that a clamp (Clamp) or a wrap without a hook takes for one past L's 0 … max_index.
  template <num_like L, bool Clamp, typename W>
  constexpr std::uint64_t past_range_slot(W slot) noexcept
  {
    if constexpr (Clamp)
      return slot < W{0} ? std::uint64_t{0} : max_index_of<L>;
    else if constexpr (std::same_as<W, std::int64_t>)
      return fold_slot<L>(slot);
    else
      return floor_divmod_constant<grid_int{slot_period<L>}>(slot).Remainder;
  }

  // value → raw, integer math only.
  template <num_like B>
    requires q_format_fits<B>
  constexpr raw_t<B> q_format_encode(std::int64_t value) noexcept
  {
    constexpr std::int64_t nd{notch_int64<B>.Q};
    return raw_cast<B>(index_storage<B> ? (value - lower_int64<B>) * nd : value * nd);
  }

  // The value of a num on an integer lattice as int64, which the caller proves holds it.
  template <num_like B>
    requires integer_lattice<B>
  [[nodiscard]] constexpr std::int64_t to_value(B b) noexcept
  {
    if constexpr (value_storage<B>)
      return raw_int64(b);
    else // in uint64: raw·Notch can pass int64 although the value fits
      return static_cast<std::int64_t>((index_storage<B> ? static_cast<std::uint64_t>(lower_int64<B>) : 0)
                                       + static_cast<std::uint64_t>(raw_int64(b)) * notch64<B>.Num);
  }

  // The raw of L's limits. An index raw starts at 0, any other integer raw at Lower/Notch, which an offset has to add
  // back.
  // (if constexpr: naming lower_int64 instantiates it, and an index raw's grid may have limits past 64 bits.)
  template <num_like B>
  inline constexpr std::int64_t raw_lo = []
  {
    if constexpr (integer_value_storage<B>)
      return lower_int64<B>;
    else if constexpr (multiple_storage<B>)
      return static_cast<std::int64_t>(grid_numerator(multiples<grid_of<B>>.Lower));
    else
      return std::int64_t{0};
  }();

  template <num_like B>
  inline constexpr std::int64_t raw_hi = []
  {
    if constexpr (integer_value_storage<B>)
      return upper_int64<B>;
    else if constexpr (multiple_storage<B>)
      return static_cast<std::int64_t>(grid_numerator(multiples<grid_of<B>>.Upper));
    else
      return static_cast<std::int64_t>(max_index_of<B>);
  }();

  // The exact raw range, which sizes the work types below.
  template <num_like B>
  inline constexpr grid_int raw_lo_exact = index_storage<B> ? grid_int{0} : grid_numerator(lower_index_of<B>);
  template <num_like B>
  inline constexpr grid_int raw_hi_exact = index_storage<B> ? steps_of<B>() : grid_numerator(upper_index_of<B>);

  // The bits that hold every value in a list.
  constexpr int signed_value_bits(std::initializer_list<grid_int> vals) noexcept
  {
    const auto [mn, mx] = std::minmax(vals);
    return signed_value_bits(mn, mx);
  }

  // The signed work type for an intermediate of Bits bits: int64 where that suffices, else a wide_int.
  template <int Bits>
  using work_int_t = int_for_bits_t<(Bits < 63 ? 63 : Bits), true>;

  // Offset → raw. It adds in uint64: the bits are the same, but offset + Lower may pass int64.
  template <num_like L, std::integral W>
  constexpr raw_t<L> raw_from_offset(W offset) noexcept
  {
    return raw_cast<L>(
      static_cast<std::uint64_t>(offset) + static_cast<std::uint64_t>(raw_lo<L>)); // raw_lo: 0 for an index raw
  }

  // Stores an integer of B on an integer lattice (a fold count, a native quotient or remainder).
  template <num_like B>
  constexpr void from_value(B& b, std::int64_t val)
  {
    static_assert(notch64<B>.Num != 0 && abs_den(notch64<B>.Den) == 1 && abs_den(lower64<B>.Den) == 1);
    if constexpr (value_storage<B>)
      b = B::from_raw(raw_cast<B>(val), unsafe);
    else
      b = B::from_raw(raw_from_offset<B>((static_cast<std::uint64_t>(val) - static_cast<std::uint64_t>(lower_int64<B>))
                                         / notch64<B>.Num),
                      unsafe);
  }

  // Raw → offset, the inverse, in uint64.
  template <num_like L, std::integral R>
  constexpr std::uint64_t raw_offset(R raw) noexcept
  {
    return static_cast<std::uint64_t>(static_cast<std::int64_t>(raw)) - static_cast<std::uint64_t>(raw_lo<L>);
  }

  // The raw of L's Lower (low) or Upper.
  template <num_like L>
  constexpr raw_t<L> endpoint_raw(bool low) noexcept
  {
    if constexpr (rational_storage<L>)
      return low ? lower64<L> : upper64<L>;
    else
      return raw_from_offset<L>(low ? std::uint64_t{0} : max_index_of<L>);
  }

  // A value that the lattice codec covers, as n/K with n in int64.
  template <num_like B>
  constexpr std::int64_t lattice_numerator(const B& b) noexcept
  {
    constexpr auto c{lattice_codec<B>};
    return static_cast<std::int64_t>(raw_offset<B>(b.raw())) * c.S + c.M;
  }
  // … as a reduced rational: a power-of-two K by the trailing zeros, any other by the gcd.
  template <num_like B>
  constexpr rational lattice_value(const B& b) noexcept
  {
    constexpr std::int64_t K{lattice_codec<B>.K};
    const std::int64_t     n{lattice_numerator(b)};
    if constexpr (std::has_single_bit(static_cast<std::uint64_t>(K)))
    {
      const std::uint64_t m{n < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(n) : static_cast<std::uint64_t>(n)};
      const int           s{std::countr_zero(m | static_cast<std::uint64_t>(K))};
      return rational_from_parts(m >> s, n < 0 ? -(K >> s) : K >> s);
    }
    else
      return rational{n, K};
  }
  // … and exact in double: every |n| is below 2^53.
  template <num_like B>
  inline constexpr bool lattice_double = []
  {
    if constexpr (!lattice_codec<B>.Ok)
      return false;
    else
    {
      constexpr auto c{lattice_codec<B>};
      std::int64_t   t;
      return max_index_of<B> < (std::uint64_t{1} << 62)
          && !mul_overflow(static_cast<std::int64_t>(max_index_of<B>), c.S, &t)
          && t < (std::int64_t{1} << 53)
          && (c.M < 0 ? -c.M : c.M) < (std::int64_t{1} << 53) - t; // (M alone may be near 2^63)
    }
  }();

  // What to<double>() returns: the value rounded once.
  template <num_like B>
  [[nodiscard]] constexpr double as_double(const B& b) noexcept
  {
    if constexpr (wide_valued<B>)
      return static_cast<double>(exact_of(b));
    else if constexpr (point_storage<B>)
      return static_cast<double>(lower64<B>);
    else if constexpr (value_storage<B>)
      return static_cast<double>(b.raw());
    else if constexpr (constexpr auto c = index_double<B>; c.Ok)
      return static_cast<double>((static_cast<std::int64_t>(b.raw()) + c.LowerIndex) * c.P) / c.Q;
    else if constexpr (lattice_double<B>)
      // Any other lattice: an exact numerator and one correctly rounded division.
      return static_cast<double>(lattice_numerator(b)) / static_cast<double>(lattice_codec<B>.K);
    else
      return static_cast<double>(as_rational(b)); // exact, even where Raw·Notch passes 64 bits
  }

  // Easy to confuse, both needed:
  //   - integer_limits<B>: Lower and Upper are integers (the notch may be fractional), so they can be int64 constants.
  //   - integer_lattice<B>: every value is an integer. It implies integer_limits, not the converse.
  template <num_like B>
  inline constexpr bool integer_limits =
    grid_denominator(lower_of<B>) == grid_int{1} && grid_denominator(upper_of<B>) == grid_int{1};

  // Whether a store into B under the call's policy P uses flag F: P's flags over B's own. All bits of F are needed.
  template <num_like B, typename P, policy_flag F>
  inline constexpr bool uses_flag = has_flag(store_flags_of<B, plain_t<P>::Flags>, F);

  // The rounding of a store into L under the call's policy P: P's mode, else L's.
  template <num_like L, typename P>
  inline constexpr round_mode rounding_for = rounding_of(store_flags_of<L, plain_t<P>::Flags>);

  // The lattice index of Lower, ⌊Lower/Notch⌋. Its parity plus an offset's says which points are even.
  template <num_like B>
  inline constexpr grid_int lower_index_wide = notched<B> ? floor_quotient(lower_of<B>, notch_of<B>) : grid_int{0};
  template <num_like B>
  inline constexpr bool lower_index_odd = (lower_index_wide<B>.template truncate_to<std::uint64_t>() & 1) != 0;

  // Whether the offset index q + r/den (0 ≤ r < den) rounds up onto L's lattice by mode m, in value space:
  // by the value's sign, and a tie to even by the value index's parity.
  template <num_like L, std::integral Q>
  [[nodiscard]] [[gnu::always_inline]] constexpr bool lattice_rounds_up(round_mode m, bool negative, Q q,
                                                                        std::uint64_t r, std::uint64_t den) noexcept
  {
    return rounds_up(m, negative, classify_remainder(m, r, den), ((q & 1) != 0) != lower_index_odd<L>);
  }

  // A double onto a lattice whose values times K stay below 2^51 (2^62 for a power-of-two K):
  // the value index is J = round(v·K / S), from v·K = p + e exactly (e by an fma, or Dekker's product without one),
  // so every mode and every tie is decided on the exact value.
  template <num_like L>
  inline constexpr bool double_lattice = []
  {
    if constexpr (!lattice_codec<L>.Ok || !integer_storage<L>)
      return false;
    else
    {
      // every in-range |v|·K below 2^51
      constexpr grid_int mag_g{floor_quotient(abs_bound<L>, grid_number{1}) + grid_int{2}};
      if constexpr (!(mag_g < grid_int{std::int64_t{1} << 62}))
        return false;
      const std::uint64_t mag{static_cast<std::uint64_t>(mag_g)};
      const std::uint64_t k{static_cast<std::uint64_t>(lattice_codec<L>.K)};
      std::uint64_t       t;
      // (A power-of-two K multiplies exactly, and a double past 2^52 is an integer, so int64 is the only bound.)
      return !mul_overflow(mag, k, &t) && t < (std::uint64_t{1} << (std::has_single_bit(k) ? 62 : 51));
    }
  }();

  // The magnitudes that double_slot takes, in range or not: |v|·K below 2^50, 2^61 for a power-of-two K.
  template <num_like L>
  inline constexpr double double_slot_reach =
    (std::has_single_bit(static_cast<std::uint64_t>(lattice_codec<L>.K)) ? 0x1p61 : 0x1p50)
    / static_cast<double>(lattice_codec<L>.K);

  // The double nearest a limit from inside, so that d ≤ Upper is d ≤ that double (upper), and d ≥ Lower likewise.
  consteval double double_within(const grid_number& limit, bool upper)
  {
    const double d{static_cast<double>(limit)};
    if (upper ? !(limit < grid_number{d}) : !(grid_number{d} < limit))
      return d;
    // One step towards the inside: the magnitude shrinks where upper and positive agree.
    const auto bits{std::bit_cast<std::int64_t>(d)};
    return std::bit_cast<double>(upper == (d > 0) ? bits - 1 : bits + 1);
  }

  // v·k = p + error exactly.
  constexpr double product_error(double v, double k, double p) noexcept
  {
#if LIBQ_HAS_FMA
    return __builtin_fma(v, k, -p);
#else
    constexpr double split{134217729.0}; // 2^27 + 1
    const double     cv{split * v}, vh{cv - (cv - v)}, vl{v - vh};
    const double     ck{split * k}, kh{ck - (ck - k)}, kl{k - kh};
    return ((vh * kh - p) + vh * kl + vl * kh) + vl * kl;
#endif
  }

  struct double_slot_t
  {
    std::int64_t Slot;
    bool         Exact;
  };
  // The slot of v, within double_slot_reach, rounded by M.
  // The directed modes need the floor of v·K and whether anything is left;
  // the nearest ones compare the fraction with 1/2, on the magnitude.
  template <num_like L, round_mode M>
  [[gnu::always_inline]] constexpr double_slot_t double_slot(double v) noexcept
  {
    constexpr auto c{lattice_codec<L>};
    const double   k{static_cast<double>(c.K)};
    const double   p{v * k};
    const double   e{std::has_single_bit(static_cast<std::uint64_t>(c.K)) ? 0.0 : product_error(v, k, p)};
    if constexpr (M == round_mode::floor || M == round_mode::ceil || M == round_mode::trunc)
    {
      std::int64_t pf{static_cast<std::int64_t>(p)};
      pf -= static_cast<double>(pf) > p;              // ⌊p⌋
      const bool whole{static_cast<double>(pf) == p}; // p an integer
      pf -= whole && e < 0;                           // ⌊v·K⌋
      const bool         frac{!whole || e != 0};      // v·K not an integer
      const auto [q, mm] = floor_divmod(pf - c.M, c.S);
      const bool rest{frac || mm != 0};
      const bool up{M == round_mode::ceil ? rest : M == round_mode::trunc ? rest && v < 0 : false};
      return {q + up, !rest};
    }
    else
    {
      // |v·K| = mag + ea. mag − ⌊mag⌋ is exact, since it keeps mag's own bits; 1 + p for a negative p would not be.
      const bool      neg{p < 0};
      const double    mag{neg ? -p : p};
      const double    ea{neg ? -e : e};
      std::int64_t    ia{static_cast<std::int64_t>(mag)}; // ⌊mag⌋
      const double    fa{mag - static_cast<double>(ia)};
      remainder_class t; // the fraction of |v·K| against 0 and 1/2
      if (fa == 0)
      {
        if (ea < 0)
        {
          --ia;
          t = remainder_class::above_half; // 1 + ea, |ea| < 1/2
        }
        else
          t = ea > 0 ? remainder_class::below_half : remainder_class::zero;
      }
      else if (fa == 0.5)
        t = ea > 0 ? remainder_class::above_half : ea < 0 ? remainder_class::below_half : remainder_class::half;
      else
        t = fa < 0.5 ? remainder_class::below_half : remainder_class::above_half;
      // v·K = pf + t with 0 ≤ t < 1. For a negative value the floor is one further down
      // and the fraction its complement.
      std::int64_t pf{neg ? -ia : ia};
      if (neg && t != remainder_class::zero)
      {
        --pf;
        t = t == remainder_class::below_half ? remainder_class::above_half
          : t == remainder_class::above_half ? remainder_class::below_half
          : t;
      }
      // The offset (v·K − M)/S: q = ⌊(pf − M)/S⌋, rounded up or not by the remainder r = (pf − M)
      // mod S + t against S/2, in value space, as round_split does.
      const auto [q, mm] = floor_divmod(pf - c.M, c.S);
      const bool      exact{mm == 0 && t == remainder_class::zero};
      remainder_class r;
      if (exact)
        r = remainder_class::zero;
      else if constexpr (c.S == 1)
        r = t;
      else if constexpr (c.S % 2 == 0)
      {
        constexpr std::int64_t h{c.S / 2};
        r = mm < h ? remainder_class::below_half
                   : (mm == h && t == remainder_class::zero ? remainder_class::half : remainder_class::above_half);
      }
      else
      {
        constexpr std::int64_t h{(c.S - 1) / 2};
        r = mm < h ? remainder_class::below_half
          : mm > h ? remainder_class::above_half
          : (t == remainder_class::half         ? remainder_class::half
             : t == remainder_class::above_half ? remainder_class::above_half
             : remainder_class::below_half);
      }
      const bool up{rounds_up(M, v < 0, r, ((q & 1) != 0) != lower_index_odd<L>)};
      return {q + (up ? 1 : 0), exact};
    }
  }

  // The raw of the same, for a v whose slot lies in L's range: v·K itself where every whole number of 1/K is a point
  // and the raw counts from 0, so that no origin is taken off and added again.
  template <num_like L, round_mode M>
  [[gnu::always_inline]] constexpr raw_t<L> double_raw(double v) noexcept
  {
    constexpr auto c{lattice_codec<L>};
    if constexpr (c.S != 1 || (M != round_mode::nearest && M != round_mode::half_even))
      return raw_from_offset<L>(double_slot<L, M>(v).Slot);
    else
    {
      // The nearest: v·K = p + e with p the product rounded. p ± 1/2 cut off is a candidate j, and p − j is exact.
      // Below 1/2 it proves j: p and j are multiples of p's last place, so v·K lies at least half of one away from the
      // tie, and |e| is at most that. A tie, or a sum p ± 1/2 that was itself rounded, takes the general way.
      // (In 32 bits where the indices fit: a conversion between them and a double is the shorter one.)
      using J = std::conditional_t<signed_value_bits(lower_index_wide<L>, lower_index_wide<L> + steps_of<L>()) <= 30,
                                   std::int32_t, std::int64_t>;
      const double p{v * static_cast<double>(c.K)};
      const J      j{static_cast<J>(p + __builtin_copysign(0.5, p))};
      if (__builtin_fabs(p - static_cast<double>(j)) < 0.5) [[likely]]
        return static_cast<raw_t<L>>(j - static_cast<J>(index_storage<L> ? c.M : std::int64_t{0}));
      return raw_from_offset<L>(double_slot<L, M>(v).Slot);
    }
  }

  // A double onto an anchored lattice of 1/K past double_lattice's reach, its value indices within int64.
  template <num_like L>
  inline constexpr bool fine_double_lattice = []
  {
    if constexpr (!has_native_int128 || double_lattice<L> || !anchored<L> || !integer_storage<L>
                  || wide_index_storage<L>)
      return false;
    else
      return value_indices_fit_int64<L> && grid_numerator(notch_of<L>) == grid_int{1}
          && grid_denominator(notch_of<L>).bit_width() <= 63;
  }();

  // The slot of an in-range v = ±m·2^e, rounded by M: |v|·K = m·K·2^e, m·K exact in 128 bits.
  template <num_like L, round_mode M>
  [[nodiscard]] constexpr double_slot_t fine_double_slot(double v) noexcept
    requires fine_double_lattice<L>
  {
    using wide = conversion_word_t<native_int128>;
    constexpr wide          K    {static_cast<std::uint64_t>(grid_denominator(notch_of<L>))};
    constexpr std::uint64_t first{lower_index_wide<L>.template truncate_to<std::uint64_t>()};
    const std::uint64_t b   {std::bit_cast<std::uint64_t>(v)};
    const int           exp {static_cast<int>((b >> 52) & 0x7ff)};
    const std::uint64_t frac{b & ((std::uint64_t{1} << 52) - 1)};
    const wide          p   {static_cast<wide>(exp == 0 ? frac : frac | std::uint64_t{1} << 52) * K};
    const int           s   {1075 - (exp == 0 ? 1 : exp)}; // v = ±m·2^-s
    std::uint64_t       j;                                 // ⌊|v|·K⌋
    remainder_class     r;
    if (s <= 0) // an integer
    {
      j = static_cast<std::uint64_t>(p << -s);
      r = remainder_class::zero;
    }
    else if (s > 126) // p is below 2^115
    {
      j = 0;
      r = p == 0 ? remainder_class::zero : remainder_class::below_half;
    }
    else
    {
      const wide rest{p & ((static_cast<wide>(1) << s) - 1)}, half{static_cast<wide>(1) << (s - 1)};
      j = static_cast<std::uint64_t>(p >> s);
      r = rest == 0      ? remainder_class::zero
          : rest < half  ? remainder_class::below_half
          : rest == half ? remainder_class::half
                         : remainder_class::above_half;
    }
    const bool neg{v < 0};
    j += rounds_away(M, neg, r, (j & 1) != 0);
    // (The slot can pass int64: its bits are those of the unsigned one.)
    return {static_cast<std::int64_t>((neg ? std::uint64_t{0} - j : j) - first), r == remainder_class::zero};
  }

  // One rounding step onto L's lattice by rounding_for<L, P>: the exact lattice offset q (v/Notch when anchored, else
  // (v − Lower)/Notch) as a base index, and whether to step up from it. A rational index never wraps, however large.
  struct lattice_step
  {
    rational Base;
    bool     Step;
  };
  template <num_like L, typename P>
  [[nodiscard]] constexpr lattice_step lattice_step_of(rational q, bool negative)
  {
    constexpr round_mode m{rounding_for<L, P>};
    if constexpr (anchored<L>)
      return {round_to_integral(q, m), false}; // the value index's own sign rules
    else
    {
      const rational k{round_to_integral(q, round_mode::floor)};
      // q − k = r/d in [0, 1): the remainder of q's numerator, by integers.
      const std::uint64_t d{abs_den(q.Den)}, t{q.Num % d};
      const std::uint64_t r{q.Den < 0 && t != 0 ? d - t : t};
      return {k, lattice_rounds_up<L>(m, negative, k.Num, r, d)};
    }
  }

  // v rounded onto L's lattice for any v, also outside [Lower, Upper], so that wrap can round first and then fold.
  // A result past the rational range is error::overflow.
  template <num_like L, typename P>
  [[nodiscard]] constexpr std::expected<rational, error> try_round_to_lattice(rational v)
  {
    if constexpr (!notched<L>) // a point: apply_wrap's wrap arm is formed, never run (dispatch rejects it)
      return v;
    else
    {
      const auto q{anchored<L>
                     ? try_div(v, notch64<L>)
                     : try_sub(v, lower64<L>).and_then([](rational off) { return try_div(off, notch64<L>); })};
      if (!q)
        return q;
      const auto [base, step] = lattice_step_of<L, P>(*q, v < 0);
      const auto j{step ? try_add(base, rational{1}) : std::expected<rational, error>{base}};
      if (!j)
        return j;
      const auto rel{try_mul(*j, notch64<L>)};
      return (rel && !anchored<L>) ? try_add(lower64<L>, *rel) : rel;
    }
  }

  // Rounding comes before the range check. The limits are lattice points, so rounding keeps an in-range value in range,
  // and only a value outside, within one notch, can come in: round_into_range gives its raw then.
  // A bounded continuous grid rounds onto its bound the same way.
  template <num_like L, typename P>
  inline constexpr bool rounds_before_range_check =
    (notched<L> || grid_of<L>.MaxDenominator != 0) && uses_flag<L, P, snap>;

  // The raw a value rounds to, when it rounds inside the limits (Ok).
  template <num_like L>
  struct rounded_raw
  {
    raw_t<L> Raw;
    bool     Ok;
  };

  // The rounding itself (wide_value.hpp): the slot of a notched L, or the fraction on a continuous L's bound.
  template <num_like L, typename P>
  constexpr rounded_raw<L> exact_round_into_range(const rational& v);

  template <num_like L, typename P>
  [[nodiscard]] constexpr rounded_raw<L> round_into_range(rational v)
  {
    if constexpr (!rounds_before_range_check<L, P>)
      return {raw_t<L>{}, false};
    else
    {
      // A bound past int64: 1/int64 still widens the limits by at least a step.
      // (Only a prefilter: the exact rounding decides.)
      constexpr rational step = []
      {
        if constexpr (notched<L>)
          return notch64<L>;
        else
        {
          constexpr std::uint64_t D{to_rational(grid_of<L>.MaxDenominator).Num};
          constexpr std::uint64_t M{static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())};
          return rational{1, static_cast<std::int64_t>(D < M ? D : M)};
        }
      }();
      constexpr rational lo{try_sub(lower64<L>, step).value_or(lower64<L>)};
      constexpr rational hi{try_add(upper64<L>, step).value_or(upper64<L>)};
      if (v <= lo || v >= hi)
        return {raw_t<L>{}, false};
      return exact_round_into_range<L, P>(v);
    }
  }

  // For the stores: the raw of the rounded value when v rounds inside.
  // Out of line, and the raw comes back in registers:
  //   - a second call site of the large store functions stops GCC inlining them into the hot path
  //     (about 40 instructions per in-range store);
  //   - an escaping address of the target turns on the stack protector there (about 3).
  template <num_like L, typename P>
  [[gnu::cold]] [[gnu::noinline]] constexpr rounded_raw<L> raw_if_rounds_inside(rational v)
  {
    return round_into_range<L, P>(v);
  }

  // The offset quotient q + r/den of an unanchored grid, rounded in value space. The value Lower + (q + r/den)·Notch is
  // negative exactly when num = q·den + r is below c·den, c = −Lower/Notch, compared in wide integers.
  template <num_like L, typename P>
  [[nodiscard]] constexpr std::uint64_t
  round_offset_unanchored(std::uint64_t q, std::uint64_t r, std::uint64_t den) noexcept
  {
    constexpr round_mode m{rounding_for<L, P>};
    bool                 negative{false};
    if constexpr (lower_of<L> < 0)
    {
      constexpr grid_number c{-lower_index_of<L>}; // > 0
      constexpr grid_int    cn{grid_numerator(c)}, cd{grid_denominator(c)};
      using W = wide_uint<limbs_for_bits(64 + std::max(cn.bit_width(), cd.bit_width()))>;
      negative = W{q * den + r} * static_cast<W>(cd) < static_cast<W>(cn) * W{den};
    }
    return q + lattice_rounds_up<L>(m, negative, q, r, den);
  }

  // Rounds the offset quotient q + r/den ≥ 0 (from one division by den, r < den) to a notch index by L's rounding.
  // The tie and sign rules hold in value space, so assigning a value rounds it the way dividing down to it does.
  // With m = Lower/Notch the floor's value index is F = m + q; the value is negative exactly when F is,
  // and rounding moves F up by one or not. An unanchored grid compares the offset instead.
  template <num_like L, typename P>
  [[nodiscard]] constexpr std::uint64_t round_split(std::uint64_t q, std::uint64_t r, std::uint64_t den) noexcept
  {
    if constexpr (!anchored<L>)
      return round_offset_unanchored<L, P>(q, r, den);
    else
    {
      // F < 0 exactly when m < 0 and q < −m.
      constexpr round_mode    mode{rounding_for<L, P>};
      constexpr grid_int      mneg{-lower_index_wide<L>};
      constexpr bool          far_below{grid_int{std::numeric_limits<std::uint64_t>::max()} < mneg};
      constexpr std::uint64_t bound{mneg.negative() || far_below ? std::uint64_t{0}
                                                                 : static_cast<std::uint64_t>(mneg)};
      const bool              negative{far_below || q < bound};
      return q + lattice_rounds_up<L>(mode, negative, q, r, den);
    }
  }

  // The offset quotient num/den, rounded.
  template <num_like L, typename P>
  [[nodiscard]] constexpr std::uint64_t round_quotient(std::uint64_t num, std::uint64_t den) noexcept
  {
    return round_split<L, P>(num / den, num % den, den);
  }

  // Defined in assignment.hpp.
  template <typename L, typename R>
  struct assignment;

  // A point has one value, so it fits when that value lies on L's lattice: 3_q into {{0,9},3} does, 1_q does not.
  // (The interval check has the range, so clamp and wrap still take a point outside.)
  template <typename L, typename R>
  inline constexpr bool point_on_lattice = grid_same_lattice(lower_of<R>, lower_of<L>, notch_of<L>);

  // The notch half of num_assignable, for a num R.
  template <typename L, typename R>
  inline constexpr bool notches_compatible = []
  {
    if constexpr (point_grid<R>)
      return point_on_lattice<L, R>;
    else if constexpr (!notched<L> || !notched<R>)
      // A continuous target holds every value; a continuous source is checked when stored
      return true;
    else
      // Every value of R on L's lattice: the notch a multiple, and the two lattices aligned.
      return grid_divides_evenly(notch_of<R>, notch_of<L>)
          && grid_same_lattice(lower_of<R>, lower_of<L>, notch_of<L>);
  }();

  // The end of the policy cascade: a checked policy reports, with a static message, and the caller returns on true.
  template <typename P>
  constexpr bool range_fail(P&& policy)
  {
    if (policy.checks_range())
    {
      policy.report(error::overflow);
      return true;
    }
    return false;
  }
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_STORAGE_HPP
