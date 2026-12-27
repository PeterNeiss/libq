// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The double-double kernels of the dd tier (math/detail/entry.hpp), for outputs finer than the double tier decides:
// a value is an unevaluated sum Hi + Lo of two doubles (about 106 bits), its sums and products error-free (by fma).
// Two sets of kernels, each with a proved bound: the full ones, within about 2^-100, and the lean ones,
// within about 2^-70 in half the time. Where a bound does not decide, the integer path does (math/detail/tiers.hpp).
// The constants and the small tables are computed at compile time from the integer path's exact series
// (math/detail/adaptive.hpp), the large tables written out (tables.hpp).
#ifndef LIBQ_MATH_DETAIL_DD_HPP
#define LIBQ_MATH_DETAIL_DD_HPP

#include <q/id/detail/config.hpp>

#include <q/math/detail/adaptive.hpp>
#include <q/math/detail/fp.hpp>
#include <q/math/detail/tables.hpp>

#ifndef LIBQ_MATH_NO_FP

  #include <algorithm>
  #include <array>
  #include <bit>
  #include <concepts>
  #include <cstdint>
  #include <iterator>
  #include <numeric>
  #include <ranges>
  #include <utility>

namespace q::math::detail::dd
{
  using namespace ::q::detail;
  namespace engine = ::q::math::detail::engine;
  namespace fpk    = ::q::math::detail::fp;

  using dd = fpk::hilo;

  // Error-free transformations, and the arithmetic on them (as in the QD library).
  using fpk::fast_two_sum;
  using fpk::fenced;
  using fpk::two_sum;

  using fpk::rounded_product;

  // (two_prod and div always inline: with two sets of kernels calling them GCC would not, +10 % on sinh and acosh.)
  [[gnu::always_inline]] constexpr dd two_prod(double a, double b) noexcept
  {
    const double p{rounded_product(a, b)};
    return {p, __builtin_fma(a, b, -p)};
  }

  constexpr dd neg(dd a) noexcept { return {-a.Hi, -a.Lo}; }

  constexpr dd add(dd a, dd b) noexcept
  {
    dd       s{two_sum(a.Hi, b.Hi)};
    const dd t{two_sum(a.Lo, b.Lo)};
    s = fast_two_sum(s.Hi, s.Lo + t.Hi);
    return fast_two_sum(s.Hi, s.Lo + t.Lo);
  }

  constexpr dd add(dd a, double b) noexcept
  {
    const dd s{two_sum(a.Hi, b)};
    return fast_two_sum(s.Hi, s.Lo + a.Lo);
  }

  constexpr dd sub(dd a, dd b) noexcept { return add(a, neg(b)); }

  // a + b for |b| ≤ |a| (or a == 0), as in a Horner step: nothing cancels, so fast_two_sum does for the high parts.
  constexpr dd add_dominant(dd a, dd b) noexcept
  {
    const dd s{fast_two_sum(a.Hi, b.Hi)};
    return fast_two_sum(s.Hi, s.Lo + (a.Lo + b.Lo));
  }

  constexpr dd add_dominant(dd a, double b) noexcept
  {
    const dd s{fast_two_sum(a.Hi, b)};
    return fast_two_sum(s.Hi, s.Lo + a.Lo);
  }

  // a + b for a, b ≥ 0 in any order. Not fast_two_sum: operands equal up to their last bits can have their high parts
  // in the other order, and across a power of two it then depends on how a tie rounds.
  constexpr dd add_positive(dd a, dd b) noexcept
  {
    const dd s{two_sum(a.Hi, b.Hi)};
    return fast_two_sum(s.Hi, s.Lo + (a.Lo + b.Lo));
  }

  constexpr dd mul(dd a, dd b) noexcept
  {
    const dd p{two_prod(a.Hi, b.Hi)};
    return fast_two_sum(p.Hi, p.Lo + (a.Hi * b.Lo + a.Lo * b.Hi));
  }

  constexpr dd mul(dd a, double b) noexcept
  {
    const dd p{two_prod(a.Hi, b)};
    return fast_two_sum(p.Hi, p.Lo + a.Lo * b);
  }

  constexpr dd sqr(dd a) noexcept
  {
    const dd p{two_prod(a.Hi, a.Hi)};
    return fast_two_sum(p.Hi, p.Lo + 2 * a.Hi * a.Lo);
  }

  // a/b: two quotient digits from one reciprocal; the remainder a − q1·b cancels its high part exactly (Sterbenz).
  [[gnu::always_inline]] constexpr dd div(dd a, dd b) noexcept
  {
    const double inv{1 / b.Hi};
    const double q1 {a.Hi * inv};
    const dd     p  {two_prod(q1, b.Hi)};
    const double r  {((a.Hi - p.Hi) - p.Lo) + (a.Lo - q1 * b.Lo)};
    return fast_two_sum(q1, r * inv);
  }

  // a·2^m for |m| ≤ 1022, exact unless the result is subnormal.
  constexpr dd scale(dd a, long m) noexcept
  {
    const double f{std::bit_cast<double>(static_cast<std::uint64_t>(m + 1023) << 52)};
    return {a.Hi * f, a.Lo * f};
  }

  // Constants from the integer path's fixed-point values Y·2^-S.

  // c·2^-S cut into N parts of B bits (the last of 53), so that k·part is exact
  // for |k| < 2^(53−B): Cody–Waite constants.
  template <std::size_t N, std::size_t K>
  constexpr std::array<double, N> parts(wide_sint<K> y, int S, int B) noexcept
  {
    std::array<double, N> r{};
    int                   n{bit_width_of(y)}; // the bits still to place
    for (std::size_t i = 0; i < N && !y.is_zero(); ++i)
    {
      const int          bits{i + 1 < N ? B : 53};
      const int          sh  {n > bits ? n - bits : 0};
      const wide_sint<K> top {y >> sh};
      r[i] = ::q::detail::ldexp(static_cast<double>(static_cast<std::uint64_t>(top)), sh - S);
      y    = y - (top << sh);
      n    = sh;
    }
    return r;
  }

  template <std::size_t K>
  constexpr dd of_fixed(const wide_sint<K>& y, int S) noexcept
  {
    const auto [hi, lo] = parts<2>(y.negative() ? -y : y, S, 53);
    const dd r{fast_two_sum(hi, lo)};
    return y.negative() ? neg(r) : r;
  }

  inline constexpr int scale_bits = 136; // the scale (bits after the point) of the constants
  using fixed = engine::fixed_t<2 * scale_bits + 16>;

  // 1/n! and 1/n at full dd precision.
  template <int S>
  constexpr dd inv_fact(int n) noexcept
  {
    fixed f{1};
    for (int i = 2; i <= n; ++i)
      f = f * fixed{i};
    return of_fixed((fixed{1} << (2 * S)) / f, 2 * S);
  }
  template <int S>
  constexpr dd inv_int(int n) noexcept
  {
    return of_fixed((fixed{1} << (2 * S)) / fixed{n}, 2 * S);
  }

  // 2^(j/2^shift), j = 0 … 63: the powers of 2^(1/2^shift) from the integer exp, at scale S (a unit lost per step).
  template <int S>
  constexpr std::array<dd, 64> exp2_table(int shift) noexcept
  {
    const auto         a   {engine::exp_fixed<S>(static_cast<fixed>(engine::ln2_q<S>) >> shift, 1, 4)};
    const fixed        root{a.Scale == S ? a.Value : a.Value << (S - a.Scale)};
    std::array<dd, 64> t{};
    fixed              p{fixed{1} << S};
    for (std::size_t j = 0; j < 64; ++j)
    {
      t[j] = of_fixed(p, S);
      p    = (p * root) >> S;
    }
    return t;
  }

  // sin(jπ/128), j = 0 … 255: cos and sin of π/128 by five half-angle square roots from cos π/4,
  // then j rotations at scale scale_bits (a unit lost per step).
  template <int S>
  constexpr std::array<dd, 256> sin_table() noexcept
  {
    const fixed one{fixed{1} << S};
    auto        root = [](fixed v) { return engine::isqrt(v << S); }; // √(v·2^-S) at scale S
    fixed       c{root(one >> 1)};                                    // cos π/4
    for (int i = 0; i < 4; ++i)
      c = root((one + c) >> 1); // cos π/64
    const fixed         s1{root((one - c) >> 1)}, c1{root((one + c) >> 1)}; // π/128
    std::array<dd, 256> t{};
    fixed               sj{0}, cj{one};
    for (int j = 0; j <= 64; ++j)
    {
      const dd v{of_fixed(sj, S)};
      t[static_cast<std::size_t>(j)]       = v;
      t[static_cast<std::size_t>(128 - j)] = v;
      t[static_cast<std::size_t>(128 + j)] = neg(v);
      if (j > 0)
        t[static_cast<std::size_t>(256 - j)] = neg(v);
      const fixed sn{(sj * c1 + cj * s1) >> S};
      cj = (cj * c1 - sj * s1) >> S;
      sj = sn;
    }
    t[64]  = dd{1, 0};
    t[192] = dd{-1, 0};
    return t;
  }

  // The points of quick_atan's table (tables.hpp).
  constexpr double quick_atan_point_of(int i) noexcept
  {
    return i == 0                    ? 0.0
         : i == quick_atan_steps + 1 ? 128.0
                                     : std::bit_cast<double>((static_cast<std::uint64_t>(i - 1 + 32 * (1023 - 7)) << 47)
                                                             | std::uint64_t{1} << 46);
  }
  // quick_log's R for step i, times 2^8: the multiple of 2^-8 (z < 1) or 2^-7 (z > 1) nearest 1/z at the step's middle.
  constexpr int quick_log_reciprocal(int i) noexcept
  {
    // z = (352 + 2i + 1)/1024 · 2 below 1 (i < 160), and (256 + i − 160 + ½)/256 above
    if (i < 160)
      return (2 * 256 * 1024 / (704 + 2 * i + 1) + 1) / 2;
    const int d{2 * (i + 96) + 1};
    return 2 * ((2 * 128 * 512 / d + 1) / 2);
  }

  // ∛'s table: c_i = cbrt_num(i)/2^11 is the 11-bit fraction nearest 1/m_i, m_i = 1 + (2i + 1)/256 the middle
  // of the i-th of 128 steps of [1, 2). ∛(1/c_i) and ∛(2^r) come from the integer cube root.
  constexpr int cbrt_num(int i) noexcept { return ((1 << 20) / (257 + 2 * i) + 1) / 2; }
  template <int S>
  constexpr dd cbrt_of(int num, int den) noexcept // ∛(num/den) for num/den in [1, 8)
  {
    using wide = wide_sint<limbs_for_bits(3 * S + 16)>;
    return of_fixed(engine::icbrt((wide{num} << (3 * S)) / wide{den}), S);
  }
  constexpr std::array<double, 128> cbrt_points() noexcept
  {
    std::array<double, 128> t{};
    for (int i = 0; i < 128; ++i)
      t[static_cast<std::size_t>(i)] = cbrt_num(i) * 0x1p-11;
    return t;
  }
  // For m = k/128, k = 0 … 91 (m to √½ and its rounding): the j whose sin(jπ/128) is nearest m.
  constexpr std::array<std::uint8_t, 92> asin_steps(const std::array<dd, 256>& sine) noexcept
  {
    std::array<std::uint8_t, 92> t{};
    std::size_t                  j{0};
    for (std::size_t k = 0; k < t.size(); ++k)
    {
      while (static_cast<double>(k) / 128 - sine[j].Hi > sine[j + 1].Hi - static_cast<double>(k) / 128)
        ++j;
      t[k] = static_cast<std::uint8_t>(j);
    }
    return t;
  }

  // quick_asin's steps: for the smaller m² of x² and 1 − x² in 32 parts of an octave of doubles from 2^-13 to 2^-1
  // (and ½ itself; the first part for all below), the j whose angle jπ/128 is nearest asin m at the part's middle.
  // j = 1 only where 2m ≥ sin(π/128), so that the high products of d lie within a factor of 2.
  inline constexpr std::int64_t quick_asin_first = 32 * (1023 - 13);
  constexpr std::array<std::uint8_t, 385> quick_asin_steps(const std::array<dd, 256>& sine) noexcept
  {
    std::array<std::uint8_t, 385> t{};
    std::size_t                   j{0};
    for (std::size_t i = 0; i < t.size(); ++i)
    {
      const std::uint64_t part{(static_cast<std::uint64_t>(quick_asin_first) + i) << 47};
      const double        least {std::bit_cast<double>(part)};
      const double        middle{std::bit_cast<double>(part | std::uint64_t{1} << 46)};
      // sin²((j + ½)π/128) = (1 − cos((2j + 1)π/128))/2
      while (j < 32 && 2 * middle > 1 - sine[2 * j + 1 + 64].Hi && 4 * least >= sine[j + 1].Hi * sine[j + 1].Hi)
        ++j;
      t[i] = static_cast<std::uint8_t>(j);
    }
    return t;
  }

  // Every constant and table, as members of a class template (D is always dd):
  // computed on first use, so a translation unit that never reaches the dd tier pays nothing.
  // (S is a parameter so that GCC cannot fold the initializers early.)
  template <typename D, int S = scale_bits>
  struct consts
  {
    static constexpr D Ln2    = of_fixed(engine::ln2_q<S>, S);
    static constexpr D Log2e  = of_fixed(engine::log2e_q<S>, S);
    static constexpr D Log10e = of_fixed(engine::log10e_q<S>, S);
    static constexpr D Pi     = of_fixed(engine::pi_q<S>, S);
    static constexpr D HalfPi = scale(Pi, -1);
    // ln 2/4096 in parts of 31 bits (|k| < 2^22: |x| ≤ 700 · 4096/ln 2),
    // and π/128 in parts of 27 bits (|n| < 2^26: |x| ≤ 2^20 · 128/π).
    static constexpr std::array<double, 3> Ln2By4096  = parts<3>(engine::ln2_q<S>, S + 12, 31);
    static constexpr std::array<double, 4> PiBy128    = parts<4>(engine::pi_q<S>, S + 7, 27);
    static constexpr std::array<D, 64>     Exp2By64   = exp2_table<S>(6);
    static constexpr std::array<D, 64>     Exp2By4096 = exp2_table<S>(12);
    static constexpr std::array<D, 256>    Sin        = sin_table<S>();
    static constexpr std::array<std::uint8_t, 92> AsinStep = asin_steps(Sin);
    static constexpr std::array<std::uint8_t, 385> QuickAsinStep = quick_asin_steps(Sin);
    static constexpr D                     PiStep     = scale(Pi, -7); // π/128
    static constexpr std::array<D, 4 * 65> Angle      = angle_points;
    static constexpr std::array<quick_atan_entry, quick_atan_steps + 2> QuickAtan = quick_atan_points;
    static constexpr std::array<quick_log_entry, quick_log_steps> QuickLog = quick_log_points;
    // ln 2 as a multiple of 2^-42 (so that a multiple of it below 2^11 is a double), and what is left
    static constexpr double Ln2Hi = 0x1.62e42fefa38p-1;
    static constexpr double Ln2Lo = 0x1.ef35793c7673p-45;
    static constexpr std::array<D, 97>     Log        = log_points;
    static constexpr std::array<double, 128> CbrtPoint = cbrt_points();
    static constexpr std::array<D, 128>      Cbrt      = cbrt_values;
    static constexpr std::array<D, 3>        Cbrt2     = {D{1, 0}, cbrt_of<S>(2, 1), cbrt_of<S>(4, 1)};
    static constexpr D F2 = inv_fact<S>(2), F3 = inv_fact<S>(3), F4 = inv_fact<S>(4), F5 = inv_fact<S>(5);
    static constexpr D I3 = inv_int<S>(3), I5 = inv_int<S>(5), I7 = inv_int<S>(7);
  };

  inline constexpr double inv_ln2_by_4096 = 4096 * fpk::log2e;
  inline constexpr double inv_pi_by_128   = 128 / fpk::pi_double;

  // x − k·(c0 + c1 + c2 + c3), the parts from parts<>: x.Hi − k·c0 is exact
  // (k·c0 fits 53 bits and lies within a factor 2 of x.Hi), k·c1 and k·c2 are exact and summed beside it,
  // and k·c3 lies far below the result's last bit. So the chain is two sums long.
  inline dd reduce(dd x, double k, double c0, double c1, double c2, double c3) noexcept
  {
    const double a{__builtin_fma(-k, c0, x.Hi)};
    const dd     w{fast_two_sum(k * c1, k * c2)};
    const dd     d{two_sum(a, -w.Hi)};
    return fast_two_sum(d.Hi, d.Lo + ((x.Lo - w.Lo) - k * c3));
  }

  // Error bounds, proved as the double tier's are (math/detail/fp.hpp): every rounding counted at its worst,
  // up() for the second-order terms.
  using fpk::unit_roundoff;
  using fpk::unit_roundoff2;
  using fpk::up;

  // The dd operations' errors, relative to their exact results, for operands with |Lo| ≤ U·|Hi|
  // (as every operation and table entry here leaves them):
  // - a sum (add, sub, add_dominant): 4U² of |a| + |b|: the low parts' sum U², its sum with the high sum's error 2U²
  // (add and sub, accurate, within 3U² of the sum itself, and 2U² with a double);
  // - a product (mul, sqr): 8U²: the cross products U² each, their sum 2U², its sum with the high product's error 3U²,
  // the dropped product of the low parts U²;
  // - a quotient (div): 32U²: the residual a − q1·b, at most 4U of a, rounds three times (9U²), and the second digit,
  // with a reciprocal within 2U, rounds once (12U²);
  // - sqrt: 7U² plus half its argument's: the Newton step's truncation (9/8·U²),
  // the residual's sum with the argument's low part and the quotient (3U²).
  // x ± 1 is exact for 0.5 ≤ |x.Hi| ≤ 2 (Sterbenz: the low part then adds to an exact zero),
  // and within 2U²·(1 + |x|) of itself otherwise.
  inline constexpr double sum_err = 4 * unit_roundoff2, mul_err = 8 * unit_roundoff2, div_err = 32 * unit_roundoff2,
                          sqrt_err = 7 * unit_roundoff2;

  // A table entry or constant (of_fixed: its top 53 bits and the next 53, both cut,
  // from a value within 2^-120 of exact) is within 2^-104 of its value, relatively.
  inline constexpr double table_err = 0x1p-104;

  // reduce()'s error for |x.Lo| ≤ U·|x.Hi|, |k| ≤ Kx·max(1, |x|), the second part below 2^E1 and a residual
  // of the parts below 2^-Res of their sum, in units of max(1, |x|): the roundings of x.Lo − w.Lo
  // (|w.Lo| ≤ U·|k|·2^E1), k·c3 (below |k|·2^E3), their difference and the sum with d.Lo (|d.Lo| ≤ U·R):
  // three of U on the terms, U² of R, and |k|·Res.
  consteval double reduce_abs(double Kx, int E1, int E3, int Res, double R)
  {
    const double t{unit_roundoff * (1 + unit_roundoff) + unit_roundoff * Kx * fpk::pow_n(0.5, -E1)
                   + Kx * fpk::pow_n(0.5, -E3)};
    return up(3 * unit_roundoff * t * (1 + 4 * unit_roundoff) + Kx * fpk::pow_n(0.5, Res) + unit_roundoff2 * R);
  }

  // A partial sum of a series: bounds of its magnitude and its absolute error.
  struct partial_sum
  {
    double Mag, Err;
  };

  // c + z·t as add_dominant(c, zh·t), t a series' tail summed in double at zh = z.Hi (z ≤ Z, zh within 2U of it):
  // the tail's Horner error (horner_error with Dz = 2U) and first omitted term, zh's 2U and the product's U.
  consteval partial_sum tail_step(double c, double Z, fpk::horner_bound t, double omitted)
  {
    const double mag{c + Z * (t.Mag + omitted)};
    return {mag, Z * (t.Err + omitted) + 3 * unit_roundoff * Z * t.Mag + table_err * c + sum_err * mag};
  }
  // c + z·p as add_dominant(c, mul(z, p)), z itself a product.
  consteval partial_sum horner_step(double c, double Z, partial_sum p)
  {
    const double mag{c + Z * p.Mag};
    return {mag, Z * p.Err + 2 * mul_err * Z * p.Mag + table_err * c + sum_err * mag};
  }

  // The reductions, shared by the full and the lean kernels.
  // The kernels are templates on D = dd only so that consts<D> is instantiated on first use.
  template <typename D>
  concept dd_type = std::same_as<D, dd>;

  // e^x for |x| ≤ 700: x = k·ln 2/4096 + r, k = 4096m + 64i + j, e^x = 2^m · 2^(i/64) · 2^(j/4096) · e^r.
  // k's product rounds within 2^-29 of a step and |x.Lo| ≤ 2^-43, so |r| ≤ exp_r.
  inline constexpr double exp_r = 8.462e-5; // ≥ (½ + 2^-29)·ln 2/4096 + 2^-43
  // The reduction's error (reduce_abs: |k| ≤ 5910·max(1, |x|), c1 < 2^-42, no c3,
  // the parts within 2^-127 of ln 2/4096), per max(1, |x|): it moves e^x by as much, relatively.
  inline constexpr double exp_reduce_err = reduce_abs(5910, -42, -1074, 127, exp_r);
  // 2^(i/64)·2^(j/4096), relatively: a product of two entries.
  inline constexpr double exp_table_err = up(2 * table_err + mul_err);

  template <dd_type D>
  struct exp_reduced
  {
    D    R; // the reduced argument
    D    T; // 2^(i/64)·2^(j/4096)
    long M; // the power of 2
  };

  template <dd_type D>
  [[gnu::always_inline]] inline exp_reduced<D> exp_reduce(D x) noexcept
  {
    using C = consts<D>;
    const double k {__builtin_nearbyint(x.Hi * inv_ln2_by_4096)};
    const long   ik{static_cast<long>(k)};
    return {
      reduce(x, k, C::Ln2By4096[0], C::Ln2By4096[1], C::Ln2By4096[2], 0),
      mul(C::Exp2By64[static_cast<std::size_t>((ik >> 6) & 63)], C::Exp2By4096[static_cast<std::size_t>(ik & 63)]),
      ik >> 12};
  }

  // ln x for normal x > 0: x = 2^m·f, f in [0.75, 1.5), c = j/128 the table point nearest f,
  // ln x = m·ln 2 + ln c + 2·atanh s with s = (f − c)/(f + c).
  // |s| ≤ log_s since |f − c| ≤ 1/256 and f + c ≥ 2·0.75 − 1/256; |ln c| ≤ log_c.
  // s is a dd quotient within div_err: its numerator is exact, the denominator one dd sum (2U² of it),
  // the division within 21U² (the quotient's count above).
  inline constexpr double log_s = 0.002612; // ≥ (1/256)/1.4961
  inline constexpr double log_c = 0.4055;   // ≥ ln 1.5

  template <dd_type D>
  struct log_reduced
  {
    long M; // the power of 2
    D    S; // (f − c)/(f + c)
    D    L; // ln c
  };

  // m and j = 128c from a double near x: f ≥ 1.5 carries into the exponent, without a branch.
  struct log_step
  {
    long   M;
    double J;
  };
  [[gnu::always_inline]] inline log_step log_steps(double x) noexcept
  {
    const std::uint64_t bits{std::bit_cast<std::uint64_t>(x)};
    const long          m   {static_cast<long>((bits + (std::uint64_t{1} << 51)) >> 52) - 1023};
    const double        f   {std::bit_cast<double>(bits - (static_cast<std::uint64_t>(m) << 52))};
    return {m, __builtin_nearbyint(f * 128)};
  }

  template <dd_type D>
  [[gnu::always_inline]] inline log_reduced<D> log_reduce(D x) noexcept
  {
    const auto [m, j] = log_steps(x.Hi);
    const D      f{scale(x, -m)};
    const double c{j * 0x1p-7};
    return {m,
            div(fast_two_sum(f.Hi - c, f.Lo), add(f, c)), // f.Hi − c is exact, 0 or past |f.Lo|
            consts<D>::Log[static_cast<std::size_t>(j) - 96]};
  }

  // The same for x = n/d, n ≥ d > 0, with one quotient: s = (n/d − C)/(n/d + C) = (n − C·d)/(n + C·d), C = c·2^m.
  // With n + C·d = 2: n − C·d within 9U² (the high parts subtract exactly; four roundings of the low ones),
  // n + C·d within 11U² of itself, the quotient 32U². So s is within 6U², absolutely,
  // and ln x within twice that (log_ratio_err) past log_bound.
  inline constexpr double log_ratio_err = 12 * unit_roundoff2;
  template <dd_type D>
  [[gnu::always_inline]] inline log_reduced<D> log_reduce(D n, D d) noexcept
  {
    const auto [m, j] = log_steps(n.Hi / d.Hi);
    const double c{scale(D{j * 0x1p-7, 0}, m).Hi};
    const D      p{two_prod(c, d.Hi)};
    const D      u{two_sum(n.Hi, -p.Hi)}, v{two_sum(n.Hi, p.Hi)};
    const double w{p.Lo + c * d.Lo};
    return {m, div(two_sum(u.Hi, u.Lo + (n.Lo - w)), fast_two_sum(v.Hi, v.Lo + (n.Lo + w))),
            consts<D>::Log[static_cast<std::size_t>(j) - 96]};
  }

  struct sincos_t
  {
    dd Sin, Cos;
  };

  // sin and cos for |x| ≤ 2^20: x = n·π/128 + r, then sin(a + r) = sin a + (sin a·(cos r − 1) + cos a·sin r), and
  // the like for cos, with the table. n's product rounds within 2^-26.6 of a step, and |x.Lo| ≤ 2^-33, so |r| ≤ trig_r.
  inline constexpr double trig_r = 0.01228; // ≥ (½ + 2^-26)·π/128 + 2^-33
  // The reduction's error per max(1, |x|) (reduce_abs: |n| ≤ 42·max(1, |x|), c1 < 2^-31, c3 < 2^-86,
  // the parts within 2^-139 of π/128) moves either value by as much, times 1 + trig_r.
  inline constexpr double trig_reduce_err = up(reduce_abs(42, -31, -86, 139, trig_r) * (1 + trig_r));

  template <dd_type D>
  struct trig_reduced
  {
    D R;      // the reduced argument
    D Sa, Ca; // sin and cos of nπ/128
  };

  template <dd_type D>
  [[gnu::always_inline]] inline trig_reduced<D> trig_reduce(D x) noexcept
  {
    using C = consts<D>;
    const double n{__builtin_nearbyint(x.Hi * inv_pi_by_128)};
    const long   j{static_cast<long>(n)};
    return {reduce(x, n, C::PiBy128[0], C::PiBy128[1], C::PiBy128[2], C::PiBy128[3]),
            C::Sin[static_cast<std::size_t>(j & 255)],
            C::Sin[static_cast<std::size_t>((j + 64) & 255)]};
  }

  // atan(n/d) for 0 ≤ n ≤ d (n.Hi ≤ d.Hi), q0 = n/d in double: c = j/64 nearest q0,
  // atan(n/d) = atan c + atan t with t = (n/d − c)/(1 + c·n/d) = (n − c·d)/(d + c·n), |t| ≤ atan_t: one dd quotient.
  // With d = 1: n − c·d within 9U² (the high parts subtract exactly; four roundings of the low ones, within 3U each),
  // d + c·n within 11U² of itself, the quotient 32U²; so t is within 12U², absolutely.
  inline constexpr double atan_t     = 0.0078126; // ≥ 1/128
  inline constexpr double atan_t_err = 12 * unit_roundoff2;
  inline constexpr double angle_max  = 3.1416; // ≥ π

  template <dd_type D>
  struct atan_reduced
  {
    D      T;    // t
    D      Base; // the angle at t = 0: consts::Angle
    double Side; // 1 or −1: whether the angle grows with t
  };

  template <dd_type D>
  [[gnu::always_inline]] inline atan_reduced<D> atan_reduce(D n, D d, double q0, std::size_t octant) noexcept
  {
    const double j{__builtin_nearbyint(q0 * 64)};
    const double c{j * (1.0 / 64)};
    const D      p{two_prod(c, d.Hi)}, r{two_prod(c, n.Hi)};
    const D      u{two_sum(n.Hi, -p.Hi)}, s{fast_two_sum(d.Hi, r.Hi)};
    const D      num{two_sum(u.Hi, u.Lo + (n.Lo - (p.Lo + c * d.Lo)))};
    const D      den{fast_two_sum(s.Hi, s.Lo + (d.Lo + r.Lo + c * n.Lo))};
    return {div(num, den), consts<D>::Angle[octant * 65 + static_cast<std::size_t>(j)],
            octant == 1 || octant == 2 ? -1.0 : 1.0};
  }

  template <dd_type D>
  [[gnu::always_inline]] inline D times_sign(D a, double sign) noexcept
  {
    return {a.Hi * sign, a.Lo * sign};
  }

  // √x: one Newton step from the correctly rounded double root y, whose residual x.Hi − y² is a double exactly (fma).
  template <dd_type D>
  inline D sqrt(D x) noexcept
  {
    if (!(x.Hi > 0))
      return D{0, 0};
    const double y{fpk::fp_sqrt(x.Hi)};
    return fast_two_sum(y, (__builtin_fma(-y, y, x.Hi) + x.Lo) / (2 * y));
  }

  // √(1 − x²) as √((1 − x)(1 + x)): asin x = atan2(x, that), acos x = atan2(that, x).
  template <dd_type D>
  inline D asin_cofactor(D x) noexcept
  {
    return sqrt(mul(add(neg(x), 1.0), add(x, 1.0)));
  }

  // The functions built on a set's sin and cos, exp, log and atan, written once for both sets (Set: full or lean,
  // below). Each comes as its value, fn(x), and with a bound of its absolute error for an exact x, fn(x, bound).
  // The bound follows from x and the value alone, so a kernel's call returns two doubles in registers.
  // (A bound set by the kernel would go through memory, and bring the stack protector.)
  #define LIBQ_DD_BOUNDED(fn, ...)                                                    \
    template <dd_type D>                                                              \
    [[gnu::always_inline]] static D fn(D x, double& bound) noexcept                   \
    {                                                                                 \
      const D v{fn(x)};                                                               \
      bound = __VA_ARGS__;                                                            \
      return v;                                                                       \
    }
  template <class Set>
  struct kernels
  {
    template <dd_type D>
    static D sin(D x) noexcept
    {
      return Set::sincos(x).Sin;
    }
    template <dd_type D>
    static D cos(D x) noexcept
    {
      return Set::sincos(x).Cos;
    }
    LIBQ_DD_BOUNDED(sin, Set::trig_bound(x.Hi))
    LIBQ_DD_BOUNDED(cos, Set::trig_bound(x.Hi))

    // tan = sin/cos, each within e: |s/c − S/C| ≤ e·(1 + |t|)/|C|, and 1/|C| ≤ (1 + |t|)·(1 + 2^-31)
    // while e·(1 + |t|) ≤ 2^-32 (c² + s² is within 4e of 1); plus the quotient's error. Past that no bound (infinity).
    template <dd_type D>
    static D tan(D x) noexcept
    {
      const sincos_t sc{Set::sincos(x)};
      return div(sc.Sin, sc.Cos);
    }
    static double tan_bound(double x, double t) noexcept
    {
      const double at{__builtin_fabs(t)}, g{Set::trig_bound(x) * (1 + at)};
      return g <= 0x1p-32 ? g * (1 + at) * (1 + 0x1p-30) + div_err * at : __builtin_inf();
    }
    LIBQ_DD_BOUNDED(tan, tan_bound(x.Hi, v.Hi))

    template <dd_type D>
    static D exp(D x) noexcept
    {
      return Set::exp_value(x);
    }
    LIBQ_DD_BOUNDED(exp, Set::exp_rel(x.Hi) * v.Hi + fpk::tiny)

    // 2^x = e^y, y = x·ln 2 within table_err + mul_err of itself, which moves e^y by |y| times that, relatively.
    template <dd_type D>
    static D exp2(D x) noexcept
    {
      return Set::exp_value(mul(x, consts<D>::Ln2));
    }
    static double exp2_rel(double x) noexcept
    {
      const double y{0.6932 * __builtin_fabs(x)}; // ≥ |y|
      return Set::exp_rel(y) + (table_err + mul_err) * (1 + 0x1p-40) * y;
    }
    LIBQ_DD_BOUNDED(exp2, exp2_rel(x.Hi) * v.Hi + fpk::tiny)

    // sinh, cosh = (e ± 1/e)/2 with e = e^x within Rel: 1/e within Rel + 32U², which leads for x < 0,
    // and the sum's 4U² of e + 1/e; all within (Rel + 36U²)·cosh x, and cosh ≤ |sinh| + 1.
    // For x ≥ −670: below, e's low part is subnormal and 1/e is off by more, but there the results lie past 2^960 and
    // so past every output (dd_decide leaves them).
    // tanh = (e2 − 1)/(e2 + 1), e2 = e^(2x): e2's Rel moves it by 2·e2·Rel/(e2 + 1)² ≤ Rel/2;
    // the two sums with 1 round within 2U²·(e2 + 1), 2U² of the quotient each; the quotient 32U².
    template <dd_type D>
    static D sinh(D x) noexcept
    {
      const D e{Set::exp_value(x)};
      return scale(sub(e, div(D{1, 0}, e)), -1);
    }
    template <dd_type D>
    static D cosh(D x) noexcept
    {
      const D e{Set::exp_value(x)};
      return scale(add(e, div(D{1, 0}, e)), -1);
    }
    template <dd_type D>
    static D tanh(D x) noexcept
    {
      const D e2{Set::exp_value(scale(x, 1))};
      return div(add(e2, -1.0), add(e2, 1.0));
    }
    static double cosh_rel(double x) noexcept { return (Set::exp_rel(x) + 36 * unit_roundoff2) * (1 + 0x1p-40); }
    LIBQ_DD_BOUNDED(sinh, cosh_rel(x.Hi) * (__builtin_fabs(v.Hi) + 1) + fpk::tiny)
    LIBQ_DD_BOUNDED(cosh, cosh_rel(x.Hi) * v.Hi + fpk::tiny)
    LIBQ_DD_BOUNDED(tanh, (Set::exp_rel(2 * x.Hi) / 2 + 36 * unit_roundoff2) * (1 + 0x1p-40))

    // ln x, and log2 and log10 as ln x times a constant:
    // the bound scales by it and adds table_err + mul_err of the result.
    template <dd_type D>
    static D log(D x) noexcept
    {
      return Set::log_of(log_reduce(x));
    }
    template <dd_type D>
    static D log2(D x) noexcept
    {
      return mul(Set::log_of(log_reduce(x)), consts<D>::Log2e);
    }
    template <dd_type D>
    static D log10(D x) noexcept
    {
      return mul(Set::log_of(log_reduce(x)), consts<D>::Log10e);
    }
    static double logb_bound(double v, double ln_b, double log_e) noexcept // ≥ ln B and ≥ 1/ln B
    {
      const double av{__builtin_fabs(v)};
      return Set::log_bound(av * ln_b) * log_e + (table_err + mul_err) * (1 + 0x1p-40) * av;
    }
    LIBQ_DD_BOUNDED(log, Set::log_bound(v.Hi))
    LIBQ_DD_BOUNDED(log2, logb_bound(v.Hi, 0.6932, 1.4427))
    LIBQ_DD_BOUNDED(log10, logb_bound(v.Hi, 2.3026, 0.4343))

    template <dd_type D>
    static D cbrt(D x) noexcept
    {
      return Set::cbrt_value(x);
    }
    LIBQ_DD_BOUNDED(cbrt, Set::CbrtRel * __builtin_fabs(v.Hi) + fpk::tiny)

    // The inverse hyperbolics as ln w, w within ε relative: within the log's bound plus ε·(1 + 2^-40).
    // - asinh |x|: w = |x| + √(x² + 1): the square 8U², + 1 2U², the root 5U² + 7U², the sum 4U²: ε = 17U².
    // - acosh x ≥ 1: w = x + √((x − 1)(x + 1)): x − 1 exact for x.Hi ≤ 2, else within 2U²·(1 + x)/(x − 1) ≤ 6U²;
    // x + 1 within 2U²·(1 + x)/(x + 1) ≤ 2U²; the product 8U², the root 8U² + 7U², the sum 4U²: ε = 23U².
    // - atanh |x| < 1: ½·ln((1 + a)/(1 − a)): 1 − a exact for a.Hi ≥ 0.5, else within 2U²·(1 + a)/(1 − a) ≤ 6U²;
    // 1 + a 2U²: ε = 8U² and log_ratio_err, and the bound halves.
    template <dd_type D>
    static D asinh(D x) noexcept
    {
      const double sign{x.Hi < 0 ? -1.0 : 1.0};
      const D      a   {times_sign(x, sign)};
      return times_sign(Set::log_of(log_reduce(add_positive(sqrt(add(sqr(a), 1.0)), a))), sign);
    }
    template <dd_type D>
    static D acosh(D x) noexcept
    {
      return Set::log_of(log_reduce(add_positive(x, sqrt(mul(add_dominant(x, -1.0), add_dominant(x, 1.0))))));
    }
    template <dd_type D>
    static D atanh(D x) noexcept
    {
      const double sign{x.Hi < 0 ? -1.0 : 1.0};
      const D      a   {times_sign(x, sign)};
      return times_sign(Set::log_of(log_reduce(add(a, 1.0), add(neg(a), 1.0))), 0.5 * sign);
    }
    LIBQ_DD_BOUNDED(asinh, Set::log_bound(v.Hi) + 17 * unit_roundoff2 * (1 + 0x1p-40))
    LIBQ_DD_BOUNDED(acosh, Set::log_bound(v.Hi) + 23 * unit_roundoff2 * (1 + 0x1p-40))
    LIBQ_DD_BOUNDED(atanh, (Set::log_bound(2 * v.Hi) + 8 * unit_roundoff2 + log_ratio_err) * 0.5 * (1 + 0x1p-40))

    // Set::angle(atan_reduced) is the angle Base + Side·atan t, within Set::Angle.
    static consteval double atan_err() { return Set::Angle; }
    static consteval double atan2_err() { return Set::Angle; }
    static consteval double asin_err() { return Set::Arc; }

    template <dd_type D>
    static D atan(D x) noexcept
    {
      const double sign{x.Hi < 0 ? -1.0 : 1.0};
      const D      a   {times_sign(x, sign)}, one{1, 0};
      return times_sign(a.Hi <= 1 ? Set::angle(atan_reduce(a, one, a.Hi, 0))
                                  : Set::angle(atan_reduce(one, a, 1 / a.Hi, 1)),
                        sign);
    }
    // The octant without a branch, as an input goes either way at random.
    template <dd_type D>
    static D atan2(D y, D x) noexcept
    {
      const double sign{y.Hi < 0 ? -1.0 : 1.0};
      const D      ay  {times_sign(y, sign)}, ax{times_sign(x, x.Hi < 0 ? -1.0 : 1.0)};
      const bool   swap{ay.Hi > ax.Hi};
      const D      n   {swap ? ax.Hi : ay.Hi, swap ? ax.Lo : ay.Lo}, d{swap ? ay.Hi : ax.Hi, swap ? ay.Lo : ax.Lo};
      if (d.Hi == 0)
        return D{0, 0};
      const std::size_t octant{2 * static_cast<std::size_t>(x.Hi < 0) + static_cast<std::size_t>(swap)};
      return times_sign(Set::angle(atan_reduce(n, d, n.Hi / d.Hi, octant)), sign);
    }
    template <dd_type D>
    static D asin(D x) noexcept
    {
      return Set::template arc_value<false>(x);
    }
    template <dd_type D>
    static D acos(D x) noexcept
    {
      return Set::template arc_value<true>(x);
    }
    template <dd_type D>
    [[gnu::always_inline]] static D atan2(D y, D x, double& bound) noexcept
    {
      bound = atan2_err();
      return atan2(y, x);
    }
    LIBQ_DD_BOUNDED(atan, atan_err())
    LIBQ_DD_BOUNDED(asin, asin_err())
    LIBQ_DD_BOUNDED(acos, asin_err())
  };

  // The full kernels: double-double but for the series' tails, whose terms lie below 2^-53 of the sum.

  // sin r = r + r³·S, S = −1/3! + z·(1/5! + z·(−1/7! + z/9! − z²/11!)), z = r²;
  // cos r − 1 = z·C, C = −1/2! + z·(1/4! + z·(−1/6! + z/8! − z²/10! + z³/12!)).
  inline constexpr fpk::poly<3> full_sin_c =
    fpk::series<3>([](int k) { return fpk::term{k % 2 ? 1.0 : -1.0, fpk::factorial(2 * k + 7)}; });
  inline constexpr fpk::poly<4> full_cos_c =
    fpk::series<4>([](int k) { return fpk::term{k % 2 ? 1.0 : -1.0, fpk::factorial(2 * k + 6)}; });

  // All bounds absolute (|sin|, |cos| ≤ 1 in the table, whose least nonzero entry sin(π/128)
  // is past 2·trig_r, so the last sum is a dominant one). fullTrig_err (proofs/Libq/DDTrigFull.lean)
  // proves the kernel within 183U² and the reduction's error:
  // - sin r within 0.42U² and cos r − 1 within 177U² (fullParts_err): z's and the products' roundings,
  // the tails' Horner error and truncation, the sums;
  // - the products with the table, their sum, the sum with the table, the table's own error (fullRotate_err).
  struct full_trig
  {
    static constexpr double Abs = up(183 * unit_roundoff2);
  };

  // e^r − 1 = r + r²·(1/2! + r·(1/3! + r·T)), T = 1/4! + r/5! + r²/6! + r³/7!.
  inline constexpr fpk::poly<4> full_exp_c =
    fpk::series<4>([](int k) { return fpk::term{1.0, fpk::factorial(k + 4)}; });

  // Relative to the table value: p = e^r − 1 (the square's and the product's roundings, the sum with r),
  // the product with the table, the sum with it, the table's own error times 1 + P; over the least e^r.
  struct full_exp
  {
    static constexpr double      R  = exp_r;
    static constexpr partial_sum P1 = tail_step(1.0 / 6, R, fpk::horner_error(full_exp_c, R, 2 * unit_roundoff),
                                                fpk::pow_n(R, 4) / fpk::factorial(8) * 1.0001);
    static constexpr partial_sum P2 = horner_step(1.0 / 2, R, P1);
    static constexpr double      P  = R + R * R * P2.Mag;
    static constexpr double      PE = R * R * (P2.Err + 2 * mul_err * P2.Mag) + sum_err * P;
    static constexpr double      Rel =
      up((PE + mul_err * P + sum_err * (1 + P) + exp_table_err * (1 + P)) / (1 - P));
    static constexpr double RelX = up(exp_reduce_err); // per max(1, |x|)
  };

  // atanh s = s + s·z·(1/3 + z·(1/5 + z·T)), T = 1/7 + z/9 + z²/11, z = s².
  inline constexpr fpk::poly<3> full_log_c = fpk::series<3>([](int k) { return fpk::term{1.0, 2.0 * k + 7}; });

  // All bounds absolute. fullLog_err (proofs/Libq/DDLog.lean) proves the kernel within 8.3U² + 11.3U²·|v|:
  // s's own error, and the kernel's at m, s and ln c within 3.5U² + 7.8U²·|m| (fullLogOf_err):
  // - 2·atanh s: s·z·(…) (z's and the two products' roundings), the sum with s;
  // - ln c's table entry; the sum of m·ln 2 and ln c and the last sum;
  // - per unit of |m|: ln 2's table_err, its product with m and the two sums.
  // Per is per unit of |v| (|m|·ln 2 ≤ |v| + ln 1.5).
  struct full_log
  {
    static constexpr double Abs = up(8.3 * unit_roundoff2);
    static constexpr double Per = up(11.3 * unit_roundoff2);
  };

  // atan t = t + t·z·(−1/3 + z·(1/5 + z·(−1/7 + z·T))), T = 1/9 − z/11 + z²/13 − z³/15,
  // z = t² (|t| ≤ 1/128 leaves t¹⁷/17 < 10^-37).
  inline constexpr fpk::poly<4> full_atan_c =
    fpk::series<4>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, 2.0 * k + 9}; });

  // Absolute, within 28.3U²: the kernel's 16.2U² (fullAngle_err, proofs/Libq/AtanDDK.lean) and t's own error.
  // The kernel's is atan t within 0.271U² (fullAtanSeries_err: z's and the products' roundings,
  // the tail's Horner error and truncation, the sums), the sum with the table entry and its error.
  struct full_atan
  {
    static constexpr double Abs = up(28.3 * unit_roundoff2);
  };

  // (1 + u)^(1/3) = 1 + u/3 + u²·Q(u), Q = −1/9 + 5u/81 − 10u²/243 + … (the binomial series to u⁸).
  inline constexpr fpk::poly<7> lean_cbrt_c = fpk::series<7>(
    [](int k)
    {
      constexpr std::array<fpk::term, 7> c{{{-1, 9}, {5, 81}, {-10, 243}, {22, 729}, {-154, 6561}, {374, 19683},
                                            {-935, 59049}}};
      return c[static_cast<std::size_t>(k)];
    });

  // ∛x for x > 0: x = 2^(3q + r)·f, r = 0 … 2, f in [1, 2) on the table's i-th step, c = c_i, ∛x = 2^q·T·(1 + u)^(1/3),
  // T = ∛(2^r)·∛(1/c) (a dd product, within exp_table_err), u = f·c − 1: |u| ≤ R, half a step over m_i and c_i's
  // rounding. u = uh + ul, uh exactly (f.Hi·c − 1 by Sterbenz after its rounding), ul = the product's error + f.Lo·c.
  // ∛(1 + u) − 1 = th + w: th = uh/3's high part, w = its low part + uh²·Q(uh) + ul·(1/3 + 2uh·Q(uh)) in double.
  // T.Hi·th is error-free and joins T.Hi in an exact fast two-sum.
  // leanCbrt_err (proofs/Libq/CbrtDD.lean) proves the kernel within 2.12·10^-5·U of the result, relative to T:
  // - uh²·Q(uh): uh²'s, Q's (Horner at uh, exact) and the product's roundings,
  // the first omitted term (21505/1594323·u⁹);
  // - ul's term: ul's own roundings, the derivative's omitted part uh²·Q′ (|Q′| ≤ 0.065), its three roundings;
  // - w: three sums; the low parts: 5 roundings, the dropped T.Lo·w, T's error times 1 + |u|;
  // over the least (1 + u)^(1/3).
  struct lean_cbrt
  {
    static constexpr double R   = 0.00416; // ≥ 2^-8 + 2^-12
    static constexpr double Rel = up(2.12e-5 * unit_roundoff);
  };

  struct full : kernels<full>
  {
    template <dd_type D>
    [[gnu::always_inline]] static sincos_t sincos(D x) noexcept
    {
      using C = consts<D>;
      const auto [r, sa, ca] = trig_reduce(x);
      const D      z {sqr(r)};
      const double zh{z.Hi};
      D            s {add_dominant(C::F5, zh * fpk::horner(zh, full_sin_c.C))}; // 1/5! − z/7! + …
      s = add_dominant(neg(C::F3), mul(z, s));
      const D sr{add_dominant(r, mul(mul(r, z), s))}; // sin r
      D       c {add_dominant(C::F4, zh * fpk::horner(zh, full_cos_c.C))}; // 1/4! − z/6! + …
      c = add_dominant(neg(C::F2), mul(z, c));
      const D cm{mul(z, c)}; // cos r − 1
      return {add_dominant(sa, add(mul(sa, cm), mul(ca, sr))), add_dominant(ca, sub(mul(ca, cm), mul(sa, sr)))};
    }
    static double trig_bound(double x) noexcept
    {
      return full_trig::Abs + trig_reduce_err * std::max(1.0, __builtin_fabs(x)) + fpk::tiny;
    }

    template <dd_type D>
    static D exp_value(D x) noexcept
    {
      using C = consts<D>;
      const auto [r, t, m] = exp_reduce(x);
      const double rh{r.Hi};
      D            p {add_dominant(C::F3, rh * fpk::horner(rh, full_exp_c.C))}; // 1/3! + r/4! + …
      p = add_dominant(C::F2, mul(r, p));                                       // 1/2! + r/3! + …
      p = add_dominant(r, mul(sqr(r), p));                                      // e^r − 1
      return scale(add_dominant(t, mul(t, p)), m);
    }
    static double exp_rel(double x) noexcept
    {
      return full_exp::Rel + full_exp::RelX * std::max(1.0, __builtin_fabs(x));
    }

    template <dd_type D>
    static D log_of(const log_reduced<D>& x) noexcept
    {
      using C = consts<D>;
      const auto [m, s, lc] = x;
      const D      z {sqr(s)};
      const double zh{z.Hi};
      D            p {add_dominant(C::I5, zh * fpk::horner(zh, full_log_c.C))};
      p = add_dominant(C::I3, mul(z, p));     // 1/3 + z/5 + …
      p = add_dominant(s, mul(mul(s, z), p)); // atanh s
      const D t{add(mul(C::Ln2, static_cast<double>(m)), lc)};
      return add(t, D{2 * p.Hi, 2 * p.Lo});
    }
    static double log_bound(double v) noexcept { return full_log::Abs + full_log::Per * __builtin_fabs(v); }

    template <dd_type D>
    static D angle(const atan_reduced<D>& a) noexcept
    {
      using C = consts<D>;
      const D      t {a.T}, z{sqr(t)};
      const double zh{z.Hi};
      D            p {add_dominant(neg(C::I7), zh * fpk::horner(zh, full_atan_c.C))}; // −1/7 + z/9 − …
      p = add_dominant(C::I5, mul(z, p));
      p = add_dominant(neg(C::I3), mul(z, p));
      return add_dominant(a.Base, times_sign(add_dominant(t, mul(mul(t, z), p)), a.Side));
    }
    static constexpr double Angle = full_atan::Abs;

    // asin, acos = atan2 with √((1 − x)(1 + x)) as one argument: 1 ∓ x within 6.1U² (exact past ½) and 2.02U²,
    // the product 8.05U² more, the root 13.41U² relative (cofactor_rel), which moves the angle by 0.51 of it:
    // within Angle + 6.84U² (ddArcFull_err, proofs/Libq/AsinFull.lean).
    template <bool Acos, dd_type D>
    static D arc_value(D x) noexcept
    {
      const D w{asin_cofactor(x)};
      return Acos ? kernels<full>::atan2(w, x) : kernels<full>::atan2(x, w);
    }
    static constexpr double Arc = up(Angle + 8 * unit_roundoff2);

    // One Newton step from the lean kernel's root y, a double, so within ε = U + its bound of ∛x relatively:
    // the step leaves ε² (1 % more for its cube); y³'s and the residual's roundings and the correction's add the rest.
    // Within 7U² (fullCbrt_err, proofs/Libq/CbrtNewton.lean).
    template <dd_type D>
    static D cbrt_value(D x) noexcept;
    static constexpr double CbrtRel = up(7 * unit_roundoff2);
  };

  // The lean kernels, which decide nearly every result up to about 2^66 notches:
  // double-double only for the terms that need it (the table values, the reduced argument and its leading products,
  // which are error-free), double for the rest.

  // sin r = r + r³·S(r²), S = −1/3! + z/5! − z²/7!; cos r = 1 − r²/2 + r⁴·C(r²), C = 1/4! − z/6! + z²/8!.
  inline constexpr fpk::poly<3> lean_sin_c =
    fpk::series<3>([](int k) { return fpk::term{k % 2 ? 1.0 : -1.0, fpk::factorial(2 * k + 3)}; });
  inline constexpr fpk::poly<3> lean_cos_c =
    fpk::series<3>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, fpk::factorial(2 * k + 4)}; });

  // sin and cos, reduced as above. With r = rh + rl (|rl| ≤ U·|rh|), z = rh² exactly as zh + zl,
  // and the table's A = sin(nπ/128), B = cos(nπ/128):
  //   sin(a + r) = A + B·sr + A·cm,  sr = sin r = rh + ts,           ts = rh·zh·S + rl
  //   cos(a + r) = B − A·sr + B·cm,  cm = cos r − 1 = −zh/2 + tc,    tc = zh²·C − zl/2 − rh·rl
  // The products B·rh and A·(−zh/2) are error-free and join A in two exact fast two-sums
  // (|A| ≥ sin(π/128) > 2|B·rh| unless A = 0); everything else, ts and tc too, is summed in double.
  // All bounds absolute (|A|, |B| ≤ 1). leanTrig_err (proofs/Libq/DDTrig.lean) proves the kernel within 4.12·10^-22
  // and the reduction's error, the sum of:
  // - sr: 2.7·10^-6·U (leanSin_err): rl·(cos − 1) for rl·cos; rh·zh's two roundings,
  // S's Horner error at zh, its truncation; ts's fma;
  // - cm: 1.02·10^-8·U (leanCos_err): rl·(rh − sin rh) and rl²; zh²'s three roundings, C's Horner error and truncation;
  // the fmas of tc and of rh·rl + zl/2;
  // - the sum of the low parts: 10^-6·U (leanRotate_err), each rounding within U of its own partial sum (the two after
  // B.Hi·ts carry U·|ts| ≤ 3.6·10^-7·U); the dropped B.Lo·ts and A.Lo·tc; the table's 2^-104 of A and B times (1 + R).
  struct lean_trig
  {
    static constexpr double Abs = up(4.12e-22);
  };

  // A + B·(rh + ts) + A·(h + tc), h = −zh/2, as above.
  template <dd_type D>
  [[gnu::always_inline]] inline D lean_rotate(D a, D b, double rh, double ts, double h, double tc) noexcept
  {
    const D p {two_prod(b.Hi, rh)};
    const D q {two_prod(a.Hi, h)};
    const D s1{fast_two_sum(a.Hi, p.Hi)};
    const D s2{fast_two_sum(s1.Hi, q.Hi)};
    double  lo{__builtin_fma(a.Lo, h, __builtin_fma(b.Lo, rh, a.Lo + (p.Lo + q.Lo)))};
    lo = __builtin_fma(a.Hi, tc, lo);
    lo = __builtin_fma(b.Hi, ts, lo);
    return fast_two_sum(s2.Hi, (s1.Lo + s2.Lo) + lo);
  }

  // cos r = 1 + r²·C(r²), C = −1/2! + z/4! − z²/6!.
  inline constexpr fpk::poly<3> quick_cos_c =
    fpk::series<3>([](int k) { return fpk::term{k % 2 ? 1.0 : -1.0, fpk::factorial(2 * k + 2)}; });

  // sin and cos of a double x, for notches far above their bound: the lean kernel with one error-free product.
  // With r = rh + rl (rl past rh's last place, as c2's part stays there), z = rh² and A, B the table's:
  //   A + B·sin r + A·(cos r − 1) = s + lo,  s = A.Hi + B.Hi·rh rounded, which is error-free,
  //   lo = B.Lo·rh + A.Lo + B.Hi·ts + A.Hi·cm,  ts = rh·z·S(z) + rl,  cm = z·C(z) − rh·rl, all in double.
  // The sum stays as it is: |lo| ≤ 7.6·10^-5, not half a last place of s (dd_decide's Loose).
  // The last bits of 1.5·2^52 + x·128/π hold n, the nearest integer, and the last 8 of them the table's index.
  // quickTrig_err (proofs/Libq/QuickTrig.lean) proves the kernel within Abs + Per·max(1, |x|):
  // - Abs: cm's truncation z⁴/8! (1.3·10^-20), and five roundings at the size of z/2: z, C's last two sums, cm, lo;
  // - Per: c2's part of rl grows with x, and the kernel leaves out rl·(cos r − 1) and rl²/2.
  struct quick_trig
  {
    static constexpr double Abs = up(6e-20);
    static constexpr double Per = up(3.1e-21);
  };

  // What a quick kernel gives: the value P + (A·E + Rest), P a double near it and the rest far smaller. The decision
  // (dd_decide_parts) takes P's index off before the last product, which so ends the longest chain of operations;
  // value() is the pair P and the rest rounded.
  struct quick_parts
  {
    double P, A, E, Rest;
    dd     value() const noexcept { return {P, __builtin_fma(A, E, Rest)}; }
  };

  [[gnu::always_inline]] inline quick_parts quick_rotate(dd a, dd b, double rh, double ts, double cm) noexcept
  {
    const dd     p {two_prod(b.Hi, rh)};
    const dd     s {fast_two_sum(a.Hi, p.Hi)};
    const double lo{__builtin_fma(b.Lo, rh, a.Lo + p.Lo)};
    return {s.Hi, a.Hi, cm, __builtin_fma(b.Hi, ts, s.Lo + lo)};
  }

  // Both of them: inlined, what a caller leaves unused costs nothing.
  struct quick_both
  {
    quick_parts Sin, Cos;
  };
  template <dd_type D>
  [[gnu::always_inline]] inline quick_both quick_sincos_both(double k, double scale) noexcept
  {
    using C = consts<D>;
    const double        x {k * scale};
    constexpr double    c2{C::PiBy128[2] + C::PiBy128[3]};
    const double        nm{__builtin_fma(k, inv_pi_by_128 * scale, 0x1.8p52)};
    const double        n {nm - 0x1.8p52};
    const std::uint64_t j {std::bit_cast<std::uint64_t>(nm)};
    const double        t {__builtin_fma(-n, C::PiBy128[0], x)};
    const dd            r {fast_two_sum(t, -(n * C::PiBy128[1]))};
    const double        rh{r.Hi}, rl{__builtin_fma(-n, c2, r.Lo)};
    const double        z {rh * rh};
    const double        ts{__builtin_fma(rh * z, fpk::horner(z, lean_sin_c.C), rl)};
    const double        cm{__builtin_fma(z, fpk::horner(z, quick_cos_c.C), -(rh * rl))};
    const D&            sa{C::Sin[static_cast<std::size_t>(j & 255)]};
    const D&            ca{C::Sin[static_cast<std::size_t>((j + 64) & 255)]};
    return {quick_rotate(sa, ca, rh, ts, cm), quick_rotate(ca, neg(sa), rh, ts, cm)};
  }
  template <bool Cos, dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_sincos(double k, double scale) noexcept
  {
    const quick_both v{quick_sincos_both<D>(k, scale)};
    return Cos ? v.Cos : v.Sin;
  }

  // tan of a double x = S/C, with S = s + sl and C = c + cl the two kernels' pairs: t = s·w next to it, w = 1/C rounded, and
  //   S/C = t + (S − t·C)/C,  S − t·C = (s − t·c) + sl − t·cl, in double: it is at most 7.7·10^-5·(1 + |t|).
  // quickTan_err (proofs/Libq/QuickTan.lean) proves the kernel within (Abs + Per·max(1, |x|))·(1 + |t|)².
  struct quick_tan
  {
    static constexpr double Abs = up(1.2e-19);
    static constexpr double Per = up(3.2e-21);
  };
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_tan_value(double k, double scale) noexcept
  {
    const quick_both v{quick_sincos_both<D>(k, scale)};
    const D          s{v.Sin.value()}, c{v.Cos.value()};
    const double     w{1 / (c.Hi + c.Lo)};
    const double     t{s.Hi * w};
    return {t, w, __builtin_fma(-t, c.Lo, __builtin_fma(-t, c.Hi, s.Hi) + s.Lo), 0};
  }

  // e^r − 1 = r + r²·P(r), P = 1/2! + r/3! + r²/4! + r³/5!.
  inline constexpr fpk::poly<4> lean_exp_c =
    fpk::series<4>([](int k) { return fpk::term{1.0, fpk::factorial(k + 2)}; });

  // e^x, reduced as above. With r = rh + rl and T = 2^(i/64)·2^(j/4096)
  // (within exp_table_err), e^x = 2^m·(T + T·(rh + tp)), tp = rh²·P(rh) + rl in double;
  // T.Hi·rh is error-free and joins T.Hi in an exact fast two-sum.
  // leanExp_err (proofs/Libq/DDExp.lean) proves the kernel within 2.602·10^-8·U of the result
  // and the reduction's 3.03U² per unit of |x| ≤ 701 (under 10^-11·U), relatively:
  // - before the scaling 2.6·10^-8·U of T (leanExpCore_err): rl·(e^rh·(e^rl − 1)/rl − 1);
  // rh²'s rounding, P's Horner error (at rh, exact) and truncation, tp's fma; the low parts' 5 roundings, each within U
  // of its own partial sum; the dropped T.Lo·tp; T's error times 1 + R + |tp|; over the least e^r/T = 1 − R − |tp|;
  // - the result against T: 1.0004 of it.
  struct lean_exp
  {
    static constexpr double Rel = up(2.603e-8 * unit_roundoff);
  };

  // e^r − 1 = r + r²·P(r), P = 1/2! + r/3! + r²/4!.
  inline constexpr fpk::poly<3> quick_exp_c =
    fpk::series<3>([](int k) { return fpk::term{1.0, fpk::factorial(k + 2)}; });

  // e^x of a double x, for notches far above its bound: the lean kernel without its error-free product.
  // |r| < 2^-13.5, so whatever rounds at the size of r is 2^-66.5 of the result: r itself, e^r − 1, and the last sum.
  //   e^x = 2^m·(T + T·(e^r − 1)) = p + lo,  p = A.Hi·B.Hi rounded, A and B the two table entries, 2^m in A,
  //   lo = p·(e^r − 1) + (p's error + A.Hi·B.Lo + A.Lo·B.Hi), in double.
  // The sum stays as it is: |lo| ≤ 8.47·10^-5·p (dd_decide's Loose).
  // quickExp_err (proofs/Libq/QuickExp.lean) proves the kernel within Rel, six roundings at the size of r, 9.4·10^-21
  // each: three for p against T (its own and the entries' low parts), one each for r, e^r − 1 and lo.
  struct quick_exp
  {
    static constexpr double Rel = up(6e-20);
  };
  // From nm, whose last bits are k = 4096·m + 64·(i/64) + j, and the rest r of the argument.
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_exp_of(double nm, double r) noexcept
  {
    using C = consts<D>;
    const std::uint64_t i {std::bit_cast<std::uint64_t>(nm)};
    const double        e {__builtin_fma(r * r, fpk::horner(r, quick_exp_c.C), r)};
    const D&            a {C::Exp2By64[static_cast<std::size_t>((i >> 6) & 63)]};
    const D&            b {C::Exp2By4096[static_cast<std::size_t>(i & 63)]};
    // 2^m, m = k >> 12: its exponent field is (i >> 12) + 1023 below the 2^51 that nm carries.
    const double        q {std::bit_cast<double>(((i >> 12) + 1023) << 52)};
    const double        ah{a.Hi * q}, al{a.Lo * q};
    const D             p {two_prod(ah, b.Hi)};
    return {p.Hi, p.Hi, e, __builtin_fma(ah, b.Lo, __builtin_fma(al, b.Hi, p.Lo))};
  }
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_exp_value(double i0, double scale) noexcept
  {
    using C = consts<D>;
    const double     x {i0 * scale};
    constexpr double c1{C::Ln2By4096[1] + C::Ln2By4096[2]};
    const double     nm{__builtin_fma(i0, inv_ln2_by_4096 * scale, 0x1.8p52)};
    const double     k {nm - 0x1.8p52};
    return quick_exp_of<D>(nm, __builtin_fma(-k, c1, __builtin_fma(-k, C::Ln2By4096[0], x)));
  }
  // 2^x the same way: x − k/4096 is exact, so r rounds once, in its product with ln 2.
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_exp2_value(double i0, double scale) noexcept
  {
    const double x {i0 * scale};
    const double nm{__builtin_fma(i0, 4096 * scale, 0x1.8p52)};
    const double k {nm - 0x1.8p52};
    return quick_exp_of<D>(nm, __builtin_fma(k, -0x1p-12, x) * consts<D>::Ln2.Hi);
  }

  // 2·atanh s = 2s + 2s·z·P(z), P = 1/3 + z/5 + z²/7.
  inline constexpr fpk::poly<3> lean_log_c = fpk::log_tail_c<3>;

  // ln x, reduced as above. m·Ln2.Hi, ln c's high part and 2s join in two exact fast two-sums
  // (|m·ln 2| ≥ ln 2 > B unless m = 0, and |m·ln 2 + ln c| ≥ ln(129/128) > 2S unless it is 0);
  // the tail t = 2·sh·zh·P(zh) (sh = s.Hi, zh = sh²) and the low parts are summed in double.
  // All bounds absolute, with S = log_s and B = log_c. leanLog_err (proofs/Libq/DDLog.lean)
  // proves the kernel within 1.26·10^-7·U + 21U²·|v|: s's own error, and the kernel's at m, s and ln c (leanLogOf_err)
  // within 1.25·10^-7·U + 14.5U²·|m|:
  // - t: zh, sh·zh and the product with P round (3U of |t|); P's Horner error at zh; the truncation (2S⁹/9);
  // t taken at sh, not s (|s.Lo| ≤ U·S moves it by 2S²·U·S);
  // - 2s: 64U²·S;
  // - the low sum: 7 roundings, each within U of its own partial sum; per unit of |m| its part of them,
  // the product m·Ln2.Lo's rounding and Ln2's 2^-104;
  // - ln c's table entry: 2^-104 of B.
  // Per is per unit of |v| (|m|·ln 2 ≤ |v| + ln 1.5).
  struct lean_log
  {
    static constexpr double Abs = up(1.26e-7 * unit_roundoff);
    static constexpr double Per = up(21 * unit_roundoff2);
  };

  // atan t = t − t·z·P(z), P = 1/3 − z/5 + z²/7 − z³/9 + z⁴/11.
  inline constexpr fpk::poly<5> lean_atan_c =
    fpk::series<5>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, 2.0 * k + 3}; });

  // The angle A ± (t + T) from the table's A, T = −th·zh·P(zh) in double (th = t.Hi, zh = th²);
  // A ± t.Hi in one exact fast two-sum (A ≥ atan(1/64) > S unless A = 0). Absolute:
  // within 1.77·10^-22 (leanAngle_err, proofs/Libq/AtanDDK.lean), and t's error of 12U²:
  // - th·zh·P(zh): 7.07·10^-23 (atanTail_err): zh's and th·zh's roundings, P's Horner error at zh,
  // the alternating series' first omitted term S¹³/13;
  // - T taken at th, not t: 5.31·10^-23 (arctan_shift);
  // - the product with P, t.Lo + T and the last sum: three roundings within U·1.5904·10^-7 each; s.Lo + A.Lo: 6.4U²;
  // the table's 3.2·2^-105 of A.
  struct lean_atan
  {
    static constexpr double Abs = up(1.7701e-22);
  };

  // atan t = t − t·z·P(z), P = 1/3 − z/5 + z²/7 − z³/9.
  inline constexpr fpk::poly<4> quick_atan_c =
    fpk::series<4>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, 2.0 * k + 3}; });

  // atan x of a double x, with c from its first bits: atan |x| = atan c + atan t, t = u/v, u = |x| − c exactly,
  // v = 1 + c·|x| = vh + vl, and w = 1/vh. th = u·w, and R = u − th·vh − th·vl what it leaves, so t = th + R·w.
  //   |atan x| = P + (R·w + Rest),  P = atan c's high part + th, error-free (|th| ≤ 1/128, 0 or below that part),
  //   Rest = P's error + atan c's low part − th·z·Q(z),  z = th².
  // All of it is odd, so the sign goes to u and to the table's parts.
  // For |x| ≤ 2^45: a far larger one loses the 1 in v. quickAtan_err (proofs/Libq/QuickAtan.lean) proves it within Abs.
  struct quick_atan
  {
    static constexpr double Abs = up(3.2e-22);
  };
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_atan_value(double k, double scale) noexcept
  {
    // The first bits of a number, as an integer: its exponent and the 32nd of its octave.
    // Those of |x| are those of |k|, but for the scale's exponent.
    const auto          bits = [](double y) { return std::bit_cast<std::uint64_t>(y); };
    const auto          step = [&](std::uint64_t b) { return static_cast<std::int64_t>(b >> 47); };
    const std::uint64_t sign {bits(k) & std::uint64_t{1} << 63};
    const auto          odd  = [&](double y) { return std::bit_cast<double>(bits(y) ^ sign); };
    const std::int64_t  first{32 * (2 * 1023 - 7) - 1 - step(bits(scale))};
    const std::int64_t  i    {std::clamp<std::int64_t>(step(bits(k) ^ sign) - first, 0, quick_atan_steps + 1)};
    const quick_atan_entry& c   {consts<D>::QuickAtan[static_cast<std::size_t>(i)]};
    const double            x   {k * scale};
    const double            a   {__builtin_fabs(x)};
    const double            u   {odd(a - c.C)};
    const double            vh  {__builtin_fma(a, c.C, 1.0)}, vl{__builtin_fma(a, c.C, 1.0 - vh)};
    const double            w   {1 / vh};
    const double            th  {u * w};
    const double            z   {th * th};
    const double            R   {__builtin_fma(-th, vl, __builtin_fma(-th, vh, u))};
    const dd                s   {fast_two_sum(odd(c.Hi), th)};
    return {s.Hi, R, w, __builtin_fma(-(th * z), fpk::horner(z, quick_atan_c.C), s.Lo + odd(c.Lo))};
  }

  // ln(1 + t) = t − t²/2 + t³·P(t), P = 1/3 − t/4 + t²/5 − … + t⁶/9.
  inline constexpr fpk::poly<7> quick_log_c =
    fpk::series<7>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, 1.0 * k + 3}; });

  // ln x of a normal double x > 0: x = 2^e·z with z in [11/16, 11/8), R near 1/z from the table, and t = z·R − 1, a
  // double exactly with |t| ≤ 0.00666. So ln x = (e·ln 2 − ln R) + ln(1 + t).
  //   P = the high parts' sum, a multiple of 2^-42 and exact, plus t, error-free: that sum is 0 or at least |t|.
  //   −t²/2 = A·E is left to the decision, unrounded: it is the largest of the small terms.
  //   Rest = P's error + the low parts + t³·P(t).
  // quickLogParts_err (proofs/Libq/QuickLog.lean): the parts' sum lies within 1.3·10^-22 of ln x. Abs is the roundings
  // at the size of t²/2 ≤ 2.22·10^-5 that dd_decide_parts and dd_decide's Loose add, 5·2^-53 of it.
  struct quick_log
  {
    static constexpr double Abs = up(1.3e-20);
  };
  // Of w·(1 + δ), |δ| far below 2^-34, whose square is dropped: δ joins the low parts.
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_log_of(double w, double delta) noexcept
  {
    using C = consts<D>;
    const auto             b   {std::bit_cast<std::uint64_t>(w)};
    const std::uint64_t    from{b - quick_log_first};
    const quick_log_entry& r   {C::QuickLog[static_cast<std::size_t>(from >> 44 & 255)]};
    const auto             e   {static_cast<double>(static_cast<std::int64_t>(from) >> 52)};
    const double           z   {std::bit_cast<double>(b - (from & ~std::uint64_t{0} << 52))};
    const double           t   {__builtin_fma(z, r.R, -1.0)};
    const double           hi  {__builtin_fma(e, C::Ln2Hi, r.Hi)};
    const dd               s   {fast_two_sum(hi, t)};
    const double           t2  {t * t};
    const double           lo  {__builtin_fma(e, C::Ln2Lo, r.Lo + s.Lo + delta)};
    return {s.Hi, -0.5 * t, t, __builtin_fma(t2 * t, fpk::horner(t, quick_log_c.C), lo)};
  }
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_log_value(double k, double scale) noexcept
  {
    return quick_log_of<D>(k * scale, -0.0); // (x + −0 is x: no operation)
  }

  // The inverse hyperbolics of a double x as ln w, w = wh·(1 + δ), δ the low parts over wh by one division beside the
  // logarithm of wh. quickAsinh_near, quickAcosh_near and quickAtanh_near (proofs/Libq/QuickAHyp.lean) prove the parts'
  // sum within 5·10^-21; Abs is the roundings of the pair.
  struct quick_ahyp
  {
    static constexpr double Abs = up(1.4e-20);
  };
  // asinh |x| = ln(|x| + √(x² + 1)), acosh x = ln(x + √(x² − 1)): h + l = x² ± 1 with an error-free square and sum,
  // y = √h rounded, r = h − y² + l what it leaves, so the root is y + r/(2y); and wh + wl = |x| + y, error-free.
  //   δ = (wl + r/(2y))/wh = (wl·2y + r)/(2y·wh).
  // (acosh 1 has y = 0 and r = 0: the denominator's 2^-1000 makes that δ = 0.)
  template <bool Cosh, dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_ahyp_value(double k, double scale) noexcept
  {
    const double        x   {k * scale};
    const double        a   {Cosh ? x : __builtin_fabs(x)};
    const dd            p   {two_prod(a, a)};
    const dd            h   {Cosh ? fast_two_sum(p.Hi, -1) : two_sum(p.Hi, 1)};
    const double        y   {fpk::fp_sqrt(h.Hi)};
    const double        r   {__builtin_fma(-y, y, h.Hi) + (h.Lo + p.Lo)};
    const dd            w   {two_sum(a, y)};
    const double        y2  {2 * y};
    const quick_parts   v   {quick_log_of<D>(w.Hi, __builtin_fma(w.Lo, y2, r) / __builtin_fma(y2, w.Hi, 0x1p-1000))};
    if constexpr (Cosh)
      return v;
    const std::uint64_t sign{std::bit_cast<std::uint64_t>(x) & std::uint64_t{1} << 63};
    const auto          odd = [&](double z) { return std::bit_cast<double>(std::bit_cast<std::uint64_t>(z) ^ sign); };
    return {odd(v.P), odd(v.A), v.E, odd(v.Rest)};
  }
  // atanh x = ½·ln((1 + x)/(1 − x)), |x| < 1: q the quotient of the high parts, δ what it leaves over the numerator.
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_atanh_value(double k, double scale) noexcept
  {
    const double      x{k * scale};
    const dd          n{fast_two_sum(1, x)}, d{fast_two_sum(1, -x)};
    const double      q{n.Hi / d.Hi};
    const quick_parts v{quick_log_of<D>(q, (__builtin_fma(-q, d.Hi, n.Hi) + __builtin_fma(-q, d.Lo, n.Lo)) / n.Hi)};
    return {0.5 * v.P, 0.5 * v.A, v.E, 0.5 * v.Rest};
  }

  // log2 x and log10 x: ln x's parts times c = 1/ln B. P·c.Hi is error-free, and A·E keeps its product for the decision.
  // quickLogB_err (proofs/Libq/QuickLog.lean) proves the bounds, again 5·2^-53 of the largest A·E.
  struct quick_logb
  {
    static constexpr double Abs2  = up(1.9e-20);
    static constexpr double Abs10 = up(6e-21);
  };
  template <dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_logb_value(double k, double scale, const D& c) noexcept
  {
    const quick_parts v{quick_log_value<D>(k, scale)};
    const D           p{two_prod(v.P, c.Hi)};
    return {p.Hi, v.A * c.Hi, v.E, __builtin_fma(v.Rest, c.Hi, __builtin_fma(v.P, c.Lo, p.Lo))};
  }

  // asin d = d + d³·P(d²), P = 1/6 + 3t/40 + 5t²/112 + 35t³/1152 + 63t⁴/2816.
  inline constexpr fpk::poly<5> lean_asin_c = fpk::series<5>(
    [](int k)
    {
      constexpr std::array<fpk::term, 5> c{{{1, 6}, {3, 40}, {5, 112}, {35, 1152}, {63, 2816}}};
      return c[static_cast<std::size_t>(k)];
    });

  // asin and acos for |x| ≤ 1, a = |x|, w = √(1 − a²): with θ = jπ/128 near asin a,
  // asin a = θ + asin(sin(asin a − θ)) = θ + asin d, d = a·cos θ − w·sin θ; acos x = π/2 − asin x.
  // j comes from the smaller m of a and w (m ≤ √½, the other side by 64 − j): the table's step at m rounded to 1/128,
  // where |asin m − θ| ≤ 0.0171 on every step (step_angle, proofs/Libq/AsinDD.lean), so |d.Hi| ≤ R.
  // 1 − a² = 1 − p − (p's error + 2a.Hi·a.Lo) in an exact sum, within 10.1U², and w within 2^-75 (arcRoot_err).
  // d = dh + dl: the products' high parts are subtracted exactly, |dl| ≤ 7U (arcD_err).
  // asin d = dh + e + c: e = dl·(1 + t/2) in one fma, c = dh·t·P(t) with t = dh². The last fma takes c's product
  // with the small terms s = v.Lo + q.Lo + n·π/128's low part ± e already summed, so only it rounds at c's size.
  // Absolute: within 5.35·10^-22 (ddArcLean_err, proofs/Libq/AsinLean.lean), the sum of:
  // - the tail: 4.12·10^-22 (arcTail_err): t's and dh·t's roundings, P's Horner error at t (Dz = U),
  // the first omitted term (231/13312·d¹³), dl's slope 1 + t/2 (omitted: ⅜t²); d's own error, 2.67·10^-23, mostly w's;
  // - the sums: 0.96·10^-22 (arcSum_err): the last fma at |c| ≤ 8.634·10^-7, s's three roundings,
  // and nπ/128's error (n ≤ 128), which joins dh in an exact fast two-sum (π/128 > R, or n = 0).
  struct lean_asin
  {
    static constexpr double R   = 0.0173; // ≥ |d.Hi|
    static constexpr double Abs = up(5.35e-22);
  };

  // asin d = d + d³·P(d²), P = 1/6 + 3t/40 + 5t²/112 + 35t³/1152.
  inline constexpr fpk::poly<4> quick_asin_c = fpk::series<4>(
    [](int k)
    {
      constexpr std::array<fpk::term, 4> c{{{1, 6}, {3, 40}, {5, 112}, {35, 1152}}};
      return c[static_cast<std::size_t>(k)];
    });

  // asin and acos of a double x as above, but for the choice of θ = jπ/128: the first bits of the smaller of x² and
  // 1 − x² give |j| (quick_asin_steps), so the table is read while the root runs. j carries the sign of x.
  //   h + l = 1 − x², y = √h rounded, the root is y + r/(2y) with r = h − y² + l,
  //   d = x·cos θ − (y + r/(2y))·sin θ = dh + dl, dh the difference of the high products, exact (Sterbenz, or j = 0),
  //   asin x = θ + dh + (dl·(1 + t/2) + dh·t·P(t)), t = dh².
  // quickArc_near (proofs/Libq/QuickArc.lean) proves the parts' sum within 1.45·10^-21.
  struct quick_asin
  {
    static constexpr double Abs = up(1.5e-21);
  };
  template <bool Acos, dd_type D>
  [[gnu::always_inline]] inline quick_parts quick_arc_value(double k, double scale) noexcept
  {
    using C = consts<D>;
    const auto          bits = [](double z) { return static_cast<std::int64_t>(std::bit_cast<std::uint64_t>(z)); };
    const double        x   {k * scale};
    const dd            p   {two_prod(x, x)};
    const dd            h   {fast_two_sum(1, -p.Hi)};
    const std::int64_t  high{-static_cast<std::int64_t>(bits(h.Hi) < bits(p.Hi))}; // all ones: |x| > √½
    const std::int64_t  least{std::min(bits(p.Hi), bits(h.Hi)) >> 47};
    const std::int64_t  part{std::max(least, quick_asin_first) - quick_asin_first};
    const std::int64_t  step{C::QuickAsinStep[static_cast<std::size_t>(part)]};
    const std::int64_t  size{((step ^ high) - high) + (high & 64)}; // step, or 64 − step
    const std::int64_t  neg {bits(x) >> 63};
    const std::int64_t  j   {(size ^ neg) - neg};
    const D&            s   {C::Sin[static_cast<std::size_t>(j & 255)]};
    const D&            c   {C::Sin[static_cast<std::size_t>((j + 64) & 255)]};
    const double        y   {fpk::fp_sqrt(h.Hi)};
    const double        r   {__builtin_fma(-y, y, h.Hi) + (h.Lo - p.Lo)};
    const double        yl  {r / __builtin_fma(2, y, 0x1p-1000)};
    const dd            p1  {two_prod(x, c.Hi)}, p2{two_prod(y, s.Hi)};
    const double        dh  {p1.Hi - p2.Hi};
    const double        dl  {__builtin_fma(x, c.Lo, p1.Lo - p2.Lo) - __builtin_fma(y, s.Lo, yl * s.Hi)};
    const double        t   {dh * dh};
    const double        side{Acos ? -1.0 : 1.0};
    const double        n   {static_cast<double>(Acos ? 64 - j : j)};
    const dd            q   {two_prod(n, C::PiStep.Hi)};
    const dd            v   {fast_two_sum(q.Hi, side * dh)};
    const double        e   {__builtin_fma(dl, 0.5 * t, dl)};
    return {v.Hi, side * (dh * t), fpk::horner(t, quick_asin_c.C),
            v.Lo + (q.Lo + __builtin_fma(n, C::PiStep.Lo, side * e))};
  }

  // x^e = e^(e·ln x) for doubles x > 0 and e, |e·ln x| ≤ 700: ln x = P + l and e·P = yh + yp, error-free, so the
  // exponent is yh + (e·l + yp). k, the nearest multiple of ln 2/4096, comes from that sum rounded.
  // quickPow_near (proofs/Libq/QuickPow.lean) proves the parts' sum within 1.04·10^-19 + 1.01·10^-20·|e| of the result
  // for |e| ≤ 2^33: the logarithm's rest rounds at e times its size.
  template <dd_type D>
  struct quick_power
  {
    quick_parts V;
    double      Y; // e·ln x, rounded
  };
  template <dd_type D>
  [[gnu::always_inline]] inline quick_power<D> quick_pow_value(double x, double e) noexcept
  {
    using C = consts<D>;
    const quick_parts l {quick_log_of<D>(x, -0.0)};
    const double      y {e * (l.P + __builtin_fma(l.A, l.E, l.Rest))};
    constexpr double  c1{C::Ln2By4096[1] + C::Ln2By4096[2]};
    const double      nm{__builtin_fma(y, inv_ln2_by_4096, 0x1.8p52)};
    const double      n {nm - 0x1.8p52};
    const dd          h {two_prod(e, l.P)};
    const double      yl{__builtin_fma(e, __builtin_fma(l.A, l.E, l.Rest), h.Lo)};
    return {quick_exp_of<D>(nm, __builtin_fma(-n, C::Ln2By4096[0], h.Hi) + __builtin_fma(-n, c1, yl)), y};
  }

  struct lean : kernels<lean>
  {
    template <dd_type D>
    [[gnu::always_inline]] static sincos_t sincos(D x) noexcept
    {
      const auto [r, sa, ca] = trig_reduce(x);
      const double rh{r.Hi}, rl{r.Lo};
      const D      z {two_prod(rh, rh)};
      const double zh{z.Hi};
      const double ts{__builtin_fma(fpk::rounded_product(rh, zh), fpk::horner(zh, lean_sin_c.C), rl)};
      const double tc{
        __builtin_fma(fpk::rounded_product(zh, zh), fpk::horner(zh, lean_cos_c.C), -__builtin_fma(rh, rl, 0.5 * z.Lo))};
      const double h{-0.5 * zh};
      return {lean_rotate(sa, ca, rh, ts, h, tc), lean_rotate(ca, neg(sa), rh, ts, h, tc)};
    }

    static double trig_bound(double x) noexcept
    {
      return lean_trig::Abs + trig_reduce_err * std::max(1.0, __builtin_fabs(x)) + fpk::tiny;
    }

    template <dd_type D>
    [[gnu::always_inline]] static D exp_value(D x) noexcept
    {
      const auto [r, t, m] = exp_reduce(x);
      const double rh{r.Hi};
      const double tp{__builtin_fma(fpk::rounded_product(rh, rh), fpk::horner(rh, lean_exp_c.C), r.Lo)};
      const D      p {two_prod(t.Hi, rh)};
      const D      s {fast_two_sum(t.Hi, p.Hi)};
      const double lo{__builtin_fma(t.Hi, tp, __builtin_fma(t.Lo, rh, s.Lo + (p.Lo + t.Lo)))};
      return scale(fast_two_sum(s.Hi, lo), m);
    }

    static constexpr double exp_rel(double) noexcept { return lean_exp::Rel; }

    template <dd_type D>
    [[gnu::always_inline]] static D log_of(const log_reduced<D>& x) noexcept
    {
      const auto [m, s, lc] = x;
      const double sh{s.Hi}, zh{sh * sh};
      const double t {2 * (fpk::rounded_product(sh, zh) * fpk::horner(zh, lean_log_c.C))};
      const double md{static_cast<double>(m)};
      const D      a {two_prod(md, consts<D>::Ln2.Hi)};
      const D      s1{fast_two_sum(a.Hi, lc.Hi)};
      const D      s2{fast_two_sum(s1.Hi, 2 * s.Hi)};
      const double lo{(((s1.Lo + s2.Lo) + (a.Lo + md * consts<D>::Ln2.Lo)) + (lc.Lo + 2 * s.Lo)) + t};
      return fast_two_sum(s2.Hi, lo);
    }
    static double log_bound(double v) noexcept { return lean_log::Abs + lean_log::Per * __builtin_fabs(v); }

    template <dd_type D>
    [[gnu::always_inline]] static D angle(const atan_reduced<D>& a) noexcept
    {
      const double th{a.T.Hi}, zh{th * th};
      const double T {-(fpk::rounded_product(th, zh) * fpk::horner(zh, lean_atan_c.C))};
      const D      s {fast_two_sum(a.Base.Hi, a.Side * th)};
      return fast_two_sum(s.Hi, (s.Lo + a.Base.Lo) + a.Side * (a.T.Lo + T));
    }
    static constexpr double Angle = lean_atan::Abs;

    template <dd_type D>
    static D cbrt_value(D x) noexcept
    {
      using C = consts<D>;
      if (x.Hi == 0)
        return D{0, 0};
      const std::uint64_t bits{std::bit_cast<std::uint64_t>(x.Hi)};
      const std::uint64_t e   {(bits >> 52) & 0x7ff}; // biased by 1023 = 3·341
      const std::size_t   i   {static_cast<std::size_t>((bits >> 45) & 127)};
      const double        sign{std::bit_cast<double>((bits & 0x8000000000000000u) | 0x3ff0000000000000u)};
      const D             f   {scale(x, 1023 - static_cast<long>(e))};
      const double        c   {C::CbrtPoint[i] * sign}; // so f·c > 0
      const D             t   {mul(C::Cbrt[i], C::Cbrt2[static_cast<std::size_t>(e % 3)])};
      const D             p   {two_prod(f.Hi, c)};
      const double        uh  {p.Hi - 1}, ul{__builtin_fma(f.Lo, c, p.Lo)};
      const double        q   {fpk::horner(uh, lean_cbrt_c.C)};
      const D             th  {two_prod(uh, fpk::third)};
      const double        w   {__builtin_fma(uh * uh, q, __builtin_fma(ul, __builtin_fma(2 * uh, q, fpk::third),
                                                                    __builtin_fma(uh, fpk::third_lo, th.Lo)))};
      const D             h   {two_prod(t.Hi, th.Hi)};
      const D             s   {fast_two_sum(t.Hi, h.Hi)};
      const double        lo  {s.Lo + (h.Lo + (t.Lo + __builtin_fma(t.Hi, w, t.Lo * th.Hi)))};
      const D             v   {scale(fast_two_sum(s.Hi, lo), static_cast<long>(e / 3) - 341)};
      return {v.Hi * sign, v.Lo * sign};
    }
    static constexpr double CbrtRel = lean_cbrt::Rel;

    template <bool Acos, dd_type D>
    static D arc_value(D x) noexcept
    {
      using C = consts<D>;
      const double sign{__builtin_copysign(1.0, x.Hi)};
      const D      a   {x.Hi * sign, x.Lo * sign};
      const D      p   {two_prod(a.Hi, a.Hi)};
      const D      h   {fast_two_sum(1, -p.Hi)};
      const D      w   {sqrt(two_sum(h.Hi, h.Lo - (p.Lo + 2 * a.Hi * a.Lo)))};
      const bool   high{a.Hi > w.Hi};
      const int    k   {C::AsinStep[static_cast<std::size_t>((high ? w.Hi : a.Hi) * 128 + 0.5)]};
      const int    j   {high ? 64 - k : k};
      const D      sj  {C::Sin[static_cast<std::size_t>(j)]}, cj{C::Sin[static_cast<std::size_t>(j + 64)]};
      const D      p1  {two_prod(a.Hi, cj.Hi)}, p2{two_prod(w.Hi, sj.Hi)};
      const D      d   {two_sum(p1.Hi, -p2.Hi)};
      const double dl  {(d.Lo + (p1.Lo - p2.Lo))
                        + (__builtin_fma(a.Hi, cj.Lo, a.Lo * cj.Hi) - __builtin_fma(w.Hi, sj.Lo, w.Lo * sj.Hi))};
      const double t   {d.Hi * d.Hi};
      const double e   {__builtin_fma(dl, 0.5 * t, dl)};
      const double side{Acos ? -sign : 1.0};
      const double n   {Acos ? 64 - sign * j : static_cast<double>(j)};
      const D      q   {two_prod(n, C::PiStep.Hi)};
      const D      v   {fast_two_sum(q.Hi, side * d.Hi)};
      const double s   {v.Lo + (q.Lo + (n * C::PiStep.Lo + side * e))};
      const D      r   {fast_two_sum(v.Hi, __builtin_fma(side * (d.Hi * t), fpk::horner(t, lean_asin_c.C), s))};
      return Acos ? r : D{r.Hi * sign, r.Lo * sign};
    }
    static constexpr double Arc = lean_asin::Abs;
  };

  template <dd_type D>
  inline D full::cbrt_value(D x) noexcept
  {
    if (x.Hi == 0)
      return D{0, 0};
    const double y{lean::cbrt_value(x).Hi};
    const D      e{sub(mul(two_prod(y, y), y), x)}; // y³ − x
    return fast_two_sum(y, -e.Hi / (3 * y * y));
  }

  // The square roots: one kernel each, with the dd operations' own bound.
  template <dd_type D>
  [[gnu::always_inline]] inline D sqrt(D x, double& bound) noexcept
  {
    const D v{sqrt(x)};
    bound = sqrt_err * (1 + 0x1p-30) * v.Hi + fpk::tiny;
    return v;
  }

  // √(x² + y²): the squares 8U², their sum 4U², the root 6U² + 7U².
  template <dd_type D>
  [[gnu::always_inline]] inline D hypot(D x, D y, double& bound) noexcept
  {
    const D v{sqrt(add(sqr(x), sqr(y)))};
    bound = (6 * unit_roundoff2 + sqrt_err) * (1 + 0x1p-30) * v.Hi + fpk::tiny;
    return v;
  }
  #undef LIBQ_DD_BOUNDED
} // namespace q::math::detail::dd

#endif // !LIBQ_MATH_NO_FP

#endif // LIBQ_MATH_DETAIL_DD_HPP
