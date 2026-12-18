// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The double-double kernels of the math engine's dd tier (math/detail/entry.hpp):
// values as an unevaluated sum Hi + Lo of two doubles (about 106 bits),
// with error-free sums and products (std::fma), for outputs finer than the double tier decides.
// Every constant (ln 2, π, the 2^(j/64), 2^(j/4096) and sin(jπ/128) tables, the Taylor coefficients)
// comes at compile time from the integer path's exact series (math/detail/adaptive.hpp), never from a generator.
// Two sets of kernels, each with a proved bound: the full ones, within about 2^-100,
// and the lean ones, within about 2^-70 in half the time.
// The dd tier (math/detail/tiers.hpp) lets the integer path decide whenever the bound does not.
#ifndef LIBQ_MATH_DETAIL_DD_HPP
#define LIBQ_MATH_DETAIL_DD_HPP

#include <q/id/detail/config.hpp>

#include <q/math/detail/adaptive.hpp>
#include <q/math/detail/fp.hpp>

#ifndef LIBQ_MATH_NO_FP

  #include <algorithm>
  #include <array>
  #include <bit>
  #include <cmath> // std::fma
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

  // Error-free transformations and the arithmetic on them (QD-library style), products by std::fma.
  using fpk::fast_two_sum;
  using fpk::fenced;
  using fpk::two_sum;

  using fpk::rounded_product;

  // (two_prod and div always inline: with two sets of kernels calling them GCC would not, +10% on sinh and acosh.)
  [[gnu::always_inline]] constexpr dd two_prod(double a, double b) noexcept
  {
    const double p{rounded_product(a, b)};
    return {p, std::fma(a, b, -p)};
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

  // a + b for |b| ≤ |a| (or a == 0), as in a Horner step: no cancellation,
  // so the high parts need only fast_two_sum.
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

  // a + b for a, b ≥ 0 of any order: no cancellation, and two_sum on the high parts.
  // For operands that may be equal up to their last bits: there rounding can put the larger one's high part
  // below the other's, and across a power of two fast_two_sum then depends on how a tie rounds.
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

  // a·2^m for |m| ≤ 1022 (a power-of-two factor, exact unless the result is subnormal).
  constexpr dd scale(dd a, long m) noexcept
  {
    const double f{std::bit_cast<double>(static_cast<std::uint64_t>(m + 1023) << 52)};
    return {a.Hi * f, a.Lo * f};
  }

  // Constants from the integer path's fixed-point values Y·2^-S.

  // c·2^-S cut into N parts of B bits each (the last one of 53), so that k·part is exact for |k| < 2^(53−B):
  // Cody–Waite reduction constants.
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

  // 2^(j/2^shift), j = 0 … 63: the root 2^(1/2^shift) from the integer exp,
  // then its powers at scale S (a unit lost per step).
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

  // atan(j/32) at scale S, from the integer atan:
  // one constant expression per entry, so each has the compiler's whole evaluation budget.
  template <int S, int J>
  inline constexpr fixed atan_entry = static_cast<fixed>(engine::atan_fixed<S>(fixed{J} << (S - 5), 0).Value);

  // The angle of a point (x, y), y ≥ 0, from u = atan of the smaller coordinate over the larger, by octant:
  // u, π/2 − u (y > x ≥ 0), π − u (x < 0), π/2 + u (y > −x > 0); here at u = atan(j/32), j = 0 … 32.
  template <int S>
  constexpr std::array<dd, 4 * 33> angle_table() noexcept
  {
    const fixed half{static_cast<fixed>(engine::pi_q<S - 1>)}, pi{static_cast<fixed>(engine::pi_q<S>)};
    return [&]<int... J>(std::integer_sequence<int, J...>)
    {
      return std::array<dd, 4 * 33>{of_fixed(atan_entry<S, J>, S)..., of_fixed(half - atan_entry<S, J>, S)...,
                                    of_fixed(pi - atan_entry<S, J>, S)..., of_fixed(half + atan_entry<S, J>, S)...};
    }(std::make_integer_sequence<int, 33>{});
  }

  // ln(j/128), j = 96 … 192: sums of ln(i/(i − 1)) = 2·atanh(1/(2i − 1)) outward from j = 128,
  // each a short series at scale S + 16 (a unit lost per term).
  template <int S>
  constexpr std::array<dd, 97> log_table() noexcept
  {
    constexpr int W{S + 16};
    auto          step = [](int i)
    {
      const fixed s{engine::inverse_series<engine::limbs_of<fixed>>(2 * i - 1, +1, W)};
      return s + s;
    };
    const auto         to_dd = [](const fixed& s) { return of_fixed(s, W); };
    std::array<dd, 97> r{}; // r[32] = ln 1 = 0
    // Upward: r[j − 96] = Σ step(i), i = 129 … j.
    std::array<fixed, 64> up;
    std::ranges::transform(std::views::iota(129, 193), up.begin(), step);
    std::inclusive_scan(up.begin(), up.end(), up.begin());
    std::ranges::transform(up, r.begin() + 33, to_dd);
    // Downward: r[j − 96] = −Σ step(i), i = j + 1 … 128, j = 127 … 96.
    std::array<fixed, 32> down;
    std::ranges::transform(
      std::views::iota(97, 129) | std::views::reverse, down.begin(), [&](int i) { return -step(i); });
    std::inclusive_scan(down.begin(), down.end(), down.begin());
    std::ranges::transform(down, std::make_reverse_iterator(r.begin() + 32), to_dd);
    return r;
  }

  // ∛'s table points c_i = cbrt_num(i)/2^11, the 11-bit fraction nearest 1/m_i, m_i = 1 + (2i + 1)/256 the middle of
  // the i-th of 128 steps of [1, 2); ∛(1/c_i), and ∛(2^r), from the integer cube root.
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
  template <int S>
  constexpr std::array<dd, 128> cbrt_table() noexcept
  {
    std::array<dd, 128> t{};
    for (int i = 0; i < 128; ++i)
      t[static_cast<std::size_t>(i)] = cbrt_of<S>(1 << 11, cbrt_num(i));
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

  // Every constant and table, as members of a class template:
  // computed on first use only, so a translation unit that never reaches the dd tier pays nothing for them
  // (the scale S is a parameter so that GCC cannot fold the initializers early). D is always dd.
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
    static constexpr D                     PiStep     = scale(Pi, -7); // π/128
    static constexpr std::array<D, 4 * 33> Angle      = angle_table<S>();
    static constexpr std::array<D, 97>     Log        = log_table<S>();
    static constexpr std::array<double, 128> CbrtPoint = cbrt_points();
    static constexpr std::array<D, 128>      Cbrt      = cbrt_table<S>();
    static constexpr std::array<D, 3>        Cbrt2     = {D{1, 0}, cbrt_of<S>(2, 1), cbrt_of<S>(4, 1)};
    static constexpr D F2 = inv_fact<S>(2), F3 = inv_fact<S>(3), F4 = inv_fact<S>(4), F5 = inv_fact<S>(5);
    static constexpr D I3 = inv_int<S>(3), I5 = inv_int<S>(5), I7 = inv_int<S>(7);
  };

  inline constexpr double inv_ln2_by_4096 = 4096 * fpk::log2e;
  inline constexpr double inv_pi_by_128   = 128 / fpk::pi_double;

  // x − k·(c0 + c1 + c2 + c3), the parts from parts<>:
  // x.Hi − k·c0 is exact (k·c0 fits 53 bits and lies within a factor 2 of x.Hi),
  // k·c1 and k·c2 are exact and summed beside it, and k·c3 is far below the result's last bit,
  // so the chain is two sums long.
  inline dd reduce(dd x, double k, double c0, double c1, double c2, double c3) noexcept
  {
    const double a{std::fma(-k, c0, x.Hi)};
    const dd     w{fast_two_sum(k * c1, k * c2)};
    const dd     d{two_sum(a, -w.Hi)};
    return fast_two_sum(d.Hi, d.Lo + ((x.Lo - w.Lo) - k * c3));
  }

  // Error bounds.
  // Every bound below is proved the way the double tier's are (math/detail/fp.hpp):
  // every rounding counted at its worst, up() for the second-order terms.
  using fpk::unit_roundoff;
  using fpk::unit_roundoff2;
  using fpk::up;

  // The dd operations' errors, relative to their exact results
  // (operands with |Lo| ≤ U·|Hi|, as every operation and table entry here leaves them):
  // - a sum (add, sub, add_dominant) rounds within 4U² of |a| + |b|: the low parts' sum U²,
  //   its sum with the high sum's error 2U²
  //   (add and sub, accurate, within 3U² of the sum itself, and 2U² with a double);
  // - a product (mul, sqr) within 8U²: the cross products U² each, their sum 2U²,
  //   its sum with the high product's error 3U², the dropped product of the low parts U²;
  // - a quotient (div) within 32U²: the residual a − q1·b, at most 4U of a, rounds three times (9U²),
  //   and the second digit, with a reciprocal within 2U, rounds once (12U²);
  // - sqrt within 7U² plus half its argument's: the Newton step's truncation (9/8·U²), the residual's sum with the
  //   argument's low part and the quotient (3U²).
  // x ± 1 is exact for 0.5 ≤ |x.Hi| ≤ 2 (Sterbenz: the low part then adds to an exact zero),
  // and within 2U²·(1 + |x|) of itself otherwise.
  inline constexpr double sum_err = 4 * unit_roundoff2, mul_err = 8 * unit_roundoff2, div_err = 32 * unit_roundoff2,
                          sqrt_err = 7 * unit_roundoff2;

  // A table entry or constant (of_fixed: the top 53 bits and the next 53, both cut,
  // from a value within 2^-120 of exact) is within 2^-104 of its value, relatively.
  inline constexpr double table_err = 0x1p-104;

  // reduce()'s error for |x.Lo| ≤ U·|x.Hi|, |k| ≤ Kx·max(1, |x|), the second part below 2^E1
  // and a residual of the parts below 2^-Res of their sum: in units of max(1, |x|),
  // the roundings of x.Lo − w.Lo (|w.Lo| ≤ U·|k|·2^E1), k·c3 (below |k|·2^E3), their difference
  // and the sum with d.Lo (|d.Lo| ≤ U·R): three of U on the terms, U² of R, and |k|·Res.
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

  // c + z·t, t a series' tail summed in double at zh = z.Hi (z ≤ Z, zh within 2U of it),
  // as add_dominant(c, zh·t): the tail's Horner error (horner_error with Dz = 2U) and first omitted term,
  // zh's 2U and the product's U.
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
  // Horner steps add a small product to a larger coefficient, so they use add_dominant.
  // The kernels are templates on D = dd only so that consts<D> is instantiated on first use.
  template <typename D>
  concept dd_type = std::same_as<D, dd>;

  // e^x for |x| ≤ 700: x = k·ln 2/4096 + r, k = 4096m + 64i + j, e^x = 2^m · 2^(i/64) · 2^(j/4096) · e^r.
  // k's product rounds within 2^-29 of a step and |x.Lo| ≤ 2^-43, so |r| ≤ exp_r.
  inline constexpr double exp_r = 8.462e-5; // ≥ (½ + 2^-29)·ln 2/4096 + 2^-43
  // The reduction's error at |x| (reduce_abs: |k| ≤ 5910·max(1, |x|), c1 < 2^-42, no c3,
  // the parts within 2^-127 of ln 2/4096), per max(1, |x|): it moves e^x by as much, relatively.
  inline constexpr double exp_reduce_err = reduce_abs(5910, -42, -1074, 127, exp_r);
  // The table value 2^(i/64)·2^(j/4096), relatively: a product of two entries.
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
  // s is a dd quotient: its numerator is exact, the denominator one dd sum (2U² of it) and the division within 21U²
  // (the quotient's count above), so s is within div_err.
  inline constexpr double log_s = 0.002612; // ≥ (1/256)/1.4961
  inline constexpr double log_c = 0.4055;   // ≥ ln 1.5

  // A log kernel's bound Abs + PerM·|m| from its value v instead: |m|·ln 2 ≤ |ln x| + ln 1.5.
  template <class L>
  inline constexpr double log_per = up(L::PerM / 0.6931);
  template <class L>
  inline constexpr double log_abs = up(L::Abs + log_per<L> * log_c);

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

  // The same for x = n/d, n ≥ d > 0: s = (n/d − C)/(n/d + C) = (n − C·d)/(n + C·d), C = c·2^m: one quotient.
  // With n + C·d = 2: n − C·d within 9U² (the high parts subtract exactly; four roundings of the low ones),
  // n + C·d within 11U² of itself, the quotient 32U²; so s is within 6U², absolutely, and ln x by twice that
  // more than where s is exact: log_ratio_err past log_bound.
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

  // sin and cos for |x| ≤ 2^20: x = n·π/128 + r, then sin(a + r) = sin a + (sin a·(cos r − 1) + cos a·sin r)
  // and the like with the table.
  // n's product rounds within 2^-26.6 of a step, and |x.Lo| ≤ 2^-33, so |r| ≤ trig_r.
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

  // atan(n/d) for 0 ≤ n ≤ d (n.Hi ≤ d.Hi), q0 = n/d in double: c = j/32 nearest q0,
  // atan(n/d) = atan c + atan t with t = (n/d − c)/(1 + c·n/d) = (n − c·d)/(d + c·n), |t| ≤ atan_t: one dd quotient.
  // With d = 1: n − c·d within 9U² (the high parts subtract exactly; four roundings of the low ones, within 3U each),
  // d + c·n within 11U² of itself, the quotient 32U²; so t is within 12U², absolutely.
  inline constexpr double atan_t     = 0.015626; // ≥ 1/64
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
    const double j{__builtin_nearbyint(q0 * 32)};
    const double c{j * (1.0 / 32)};
    const D      p{two_prod(c, d.Hi)}, r{two_prod(c, n.Hi)};
    const D      u{two_sum(n.Hi, -p.Hi)}, s{fast_two_sum(d.Hi, r.Hi)};
    const D      num{two_sum(u.Hi, u.Lo + (n.Lo - (p.Lo + c * d.Lo)))};
    const D      den{fast_two_sum(s.Hi, s.Lo + (d.Lo + r.Lo + c * n.Lo))};
    return {div(num, den), consts<D>::Angle[octant * 33 + static_cast<std::size_t>(j)],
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
    return fast_two_sum(y, (std::fma(-y, y, x.Hi) + x.Lo) / (2 * y));
  }

  // √(1 − x²) as √((1 − x)(1 + x)): asin x = atan2(x, that), acos x = atan2(that, x).
  template <dd_type D>
  inline D asin_cofactor(D x) noexcept
  {
    return sqrt(mul(add(neg(x), 1.0), add(x, 1.0)));
  }

  // The functions built on a set's sin and cos, exp, log and atan, once for both sets (Set: full or lean, below).
  // Each comes as its value, fn(x), and with a bound of its absolute error, given x exactly: fn(x, bound).
  // The bound follows from x and the value alone, so a call of the kernel returns two doubles in registers
  // (a bound set by the kernel itself would go through memory, and bring the stack protector).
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
    // For x ≥ −670: below, e's low part is subnormal and 1/e is off by more,
    // but there the results lie past 2^960 and so past every output (dd_decide leaves them).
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

    // ln x, and log2 and log10: ln x times the constant, so the bound scales by it and adds
    // table_err + mul_err of the result.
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
    // - acosh x ≥ 1: w = x + √((x − 1)(x + 1)): x − 1 exact for x.Hi ≤ 2, else
    //   within 2U²·(1 + x)/(x − 1) ≤ 6U²; x + 1 2U²·(1 + x)/(x + 1) ≤ 2U²;
    //   the product 8U², the root 8U² + 7U², the sum 4U²: ε = 23U².
    // - atanh |x| < 1: ½·ln((1 + a)/(1 − a)): 1 − a exact for a.Hi ≥ 0.5, else
    //   within 2U²·(1 + a)/(1 − a) ≤ 6U²; 1 + a 2U²: ε = 8U² and log_ratio_err, and the bound halves.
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
    // The octant without a branch: which way one goes is random.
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

  // All bounds are absolute (|sin|, |cos| ≤ 1 in the table, whose least nonzero entry sin(π/128) is past 2·trig_r,
  // so the last sum is a dominant one):
  // - sin r: r³·S (z's and the two products' roundings) and the sum with r;
  // - cos r − 1: z·C;
  // - the products with the table, their sum, the sum with the table, the table's own error times 1 + P.
  struct full_trig
  {
    static constexpr double      R  = trig_r, Z = R * R;
    static constexpr partial_sum S1 = tail_step(1.0 / 120, Z, fpk::horner_error(full_sin_c, Z, 2 * unit_roundoff),
                                                fpk::pow_n(Z, 3) / fpk::factorial(13));
    static constexpr partial_sum S  = horner_step(1.0 / 6, Z, S1);
    static constexpr partial_sum C1 = tail_step(1.0 / 24, Z, fpk::horner_error(full_cos_c, Z, 2 * unit_roundoff),
                                                fpk::pow_n(Z, 4) / fpk::factorial(14));
    static constexpr partial_sum C  = horner_step(1.0 / 2, Z, C1);
    static constexpr double      SinMag = R + R * Z * S.Mag, CosMag = Z * C.Mag, P = SinMag + CosMag;
    static constexpr double      SinErr = R * Z * (S.Err + 3 * mul_err * S.Mag) + sum_err * SinMag;
    static constexpr double      CosErr = Z * (C.Err + 2 * mul_err * C.Mag);
    static constexpr double      Abs =
      up(SinErr + CosErr + (mul_err + sum_err) * P + sum_err * (1 + P) + table_err * (1 + P));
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

  // All bounds absolute:
  // - 2·atanh s: s·z·(…) (z's and the two products' roundings), the sum with s, and s's own error (slope ≤ 1.0001);
  // - ln c's table entry; the sum of m·ln 2 and ln c and the last sum;
  // - per unit of |m|: ln 2's table_err, its product with m and the two sums (PerM).
  struct full_log
  {
    static constexpr double      Z  = log_s * log_s;
    static constexpr partial_sum P1 = tail_step(1.0 / 5, Z, fpk::horner_error(full_log_c, Z, 2 * unit_roundoff),
                                                fpk::pow_n(Z, 3) / 13 * 1.01);
    static constexpr partial_sum P  = horner_step(1.0 / 3, Z, P1);
    static constexpr double      A  = log_s + log_s * Z * P.Mag; // ≥ |atanh s|
    static constexpr double      AE =
      log_s * Z * (P.Err + 3 * mul_err * P.Mag) + sum_err * A + div_err * log_s * 1.0001;
    static constexpr double Abs  = up(2 * AE + table_err * log_c + sum_err * log_c + sum_err * (log_c + 2 * A));
    static constexpr double PerM = up(0.6932 * (table_err + mul_err + 2 * sum_err));
  };

  // atan t = t + t·z·(−1/3 + z·(1/5 + z·(−1/7 + z·T))), T = 1/9 − z/11 + … − z⁵/19, z = t².
  inline constexpr fpk::poly<6> full_atan_c =
    fpk::series<6>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, 2.0 * k + 9}; });

  // Absolute: atan t (z's and the two products' roundings, the sum with t, t's own error),
  // the sum with the table entry and its error.
  struct full_atan
  {
    static constexpr double      Z  = atan_t * atan_t;
    static constexpr partial_sum P1 = tail_step(1.0 / 7, Z, fpk::horner_error(full_atan_c, Z, 2 * unit_roundoff),
                                                fpk::pow_n(Z, 6) / 21);
    static constexpr partial_sum P  = horner_step(1.0 / 3, Z, horner_step(1.0 / 5, Z, P1));
    static constexpr double      A  = atan_t + atan_t * Z * P.Mag; // ≥ |atan t|
    static constexpr double      AE =
      atan_t * Z * (P.Err + 3 * mul_err * P.Mag) + sum_err * A + atan_t_err;
    static constexpr double Abs = up(AE + sum_err * (angle_max + A) + table_err * angle_max);
  };

  // (1 + u)^(1/3) = 1 + u/3 + u²·Q(u), Q = −1/9 + 5u/81 − 10u²/243 + … (the binomial series to u⁸).
  inline constexpr fpk::poly<7> lean_cbrt_c = fpk::series<7>(
    [](int k)
    {
      constexpr std::array<fpk::term, 7> c{{{-1, 9}, {5, 81}, {-10, 243}, {22, 729}, {-154, 6561}, {374, 19683},
                                            {-935, 59049}}};
      return c[static_cast<std::size_t>(k)];
    });

  // ∛x for x > 0: x = 2^(3q + r)·f, r = 0 … 2, f in [1, 2) on the table's i-th step, c = c_i,
  // ∛x = 2^q·T·(1 + u)^(1/3), T = ∛(2^r)·∛(1/c) (a dd product, within exp_table_err), u = f·c − 1:
  // |u| ≤ R, half a step over m_i and c_i's rounding. u = uh + ul, uh exactly (f.Hi·c − 1 by Sterbenz after its
  // rounding), ul = the product's error + f.Lo·c (UL ≥ |ul|).
  // ∛(1 + u) − 1 = th + w: th = uh/3's high part, w = its low part + uh²·Q(uh) + ul·(1/3 + 2uh·Q(uh)) in double.
  // T.Hi·th is error-free and joins T.Hi in an exact fast two-sum. Relative to T:
  // - uh²·Q(uh): uh²'s, Q's (Horner at uh, exact) and the product's roundings, the first omitted term (21505/1594323·u⁹);
  // - ul's term: ul's own roundings (3U²), the derivative's omitted part uh²·Q′ (|Q′| ≤ 0.065), its three roundings;
  // - w: three sums within W;
  // - the low parts: 5 roundings within L, the dropped T.Lo·w, T's error times 1 + R;
  // over the least (1 + u)^(1/3).
  struct lean_cbrt
  {
    static constexpr double            R  = 0.00416; // ≥ 2^-8 + 2^-12
    static constexpr double            UL = 2.02 * unit_roundoff;
    static constexpr fpk::horner_bound HP = fpk::horner_error(lean_cbrt_c, R, 0);
    static constexpr double Q  = R * R * (HP.Mag + HP.Err);
    static constexpr double EQ = R * R * (HP.Err + 2 * unit_roundoff * HP.Mag) + 0.0135 * fpk::pow_n(R, 9) * 1.01;
    static constexpr double EL = UL * (R * R * 0.065 + 3 * unit_roundoff) + 3 * unit_roundoff2;
    static constexpr double W  = Q + unit_roundoff * R + UL * 0.34;
    static constexpr double L  = unit_roundoff * (2 + 3 * R) + W;
    static constexpr double Rel =
      up((EQ + EL + 4 * unit_roundoff * W + 5 * unit_roundoff * L + unit_roundoff * W + exp_table_err * (1 + R))
         / (1 - R));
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
    static double log_bound(double v) noexcept { return log_abs<full_log> + log_per<full_log> * __builtin_fabs(v); }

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

    // asin, acos = atan2 with √((1 − x)(1 + x)) as one argument: 1 ∓ x within 6U² (as x ± 1 above),
    // the product 8U², the root 8U² + 7U², 15U² relative, which moves the angle by at most half of it.
    template <bool Acos, dd_type D>
    static D arc_value(D x) noexcept
    {
      const D w{asin_cofactor(x)};
      return Acos ? kernels<full>::atan2(w, x) : kernels<full>::atan2(x, w);
    }
    static constexpr double Arc = up(Angle + 8 * unit_roundoff2);

    // One Newton step from the lean kernel's root y, a double, so within ε = U + its bound of ∛x relatively:
    // the step leaves ε² (1% more for its cube); y³'s and the residual's roundings add U²,
    // the correction's (the residual's low part, 3y² and the quotient) 4U of its ε.
    template <dd_type D>
    static D cbrt_value(D x) noexcept;
    static constexpr double CbrtEps = up(unit_roundoff + lean_cbrt::Rel);
    static constexpr double CbrtRel =
      up(1.01 * CbrtEps * CbrtEps + 4 * unit_roundoff * CbrtEps + 4 * unit_roundoff2);
  };

  // The lean kernels, which decide nearly every result up to about 2^66 notches:
  // they carry in double-double only the terms that need it
  // (the table values, the reduced argument and its leading products, which are error-free)
  // and the rest in double.

  // sin r = r + r³·S(r²), S = −1/3! + z/5! − z²/7!; cos r = 1 − r²/2 + r⁴·C(r²), C = 1/4! − z/6! + z²/8!.
  inline constexpr fpk::poly<3> lean_sin_c =
    fpk::series<3>([](int k) { return fpk::term{k % 2 ? 1.0 : -1.0, fpk::factorial(2 * k + 3)}; });
  inline constexpr fpk::poly<3> lean_cos_c =
    fpk::series<3>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, fpk::factorial(2 * k + 4)}; });

  // sin and cos, reduced as above.
  // With r = rh + rl (|rl| ≤ U·|rh|), z = rh² exactly as zh + zl,
  // and the table's A = sin(nπ/128), B = cos(nπ/128):
  //   sin(a + r) = A + B·sr + A·cm,  sr = sin r = rh + ts,
  //   cos(a + r) = B − A·sr + B·cm,  cm = cos r − 1 = −zh/2 + tc,
  // ts = rh·zh·S + rl and tc = zh²·C − zl/2 − rh·rl in double.
  // The products B·rh and A·(−zh/2) are error-free and join A in two exact fast two-sums
  // (|A| ≥ sin(π/128) > 2|B·rh| unless A = 0); everything else is summed in double.
  // All bounds are absolute (|A|, |B| ≤ 1):
  // - sr: rl·(cos − 1) for rl·cos (U·R³/2); rh·zh's two roundings, S's
  //   Horner error at zh (horner_error with Dz = U), its truncation; ts's
  //   fma (U·|ts|);
  // - cm: rl·(rh − sin rh) and rl² (U·R⁴/6, U²·Z); zh²'s three roundings,
  //   C's Horner error and truncation; the fmas of tc and of rh·rl + zl/2;
  // - the sum of the low parts: at most 10 roundings of U, each partial sum
  //   within Lmax; the dropped B.Lo·ts and A.Lo·tc; the table's 2^-104 of A
  //   and B times (1 + R).
  struct lean_trig
  {
    static constexpr double            R  = trig_r;
    static constexpr double            Z  = R * R, R3 = Z * R, R4 = Z * Z;
    static constexpr fpk::horner_bound HS = fpk::horner_error(lean_sin_c, Z, unit_roundoff);
    static constexpr fpk::horner_bound HC = fpk::horner_error(lean_cos_c, Z, unit_roundoff);
    static constexpr double TS =
      R3 * HS.Mag * (1 + 4 * unit_roundoff) + unit_roundoff * R * (1 + unit_roundoff); // ≥ |ts|
    static constexpr double TC =
      R4 * HC.Mag * (1 + 4 * unit_roundoff) + 1.5 * unit_roundoff * Z * (1 + unit_roundoff); // ≥ |tc|
    static constexpr double SinR =
      unit_roundoff * R3 / 2 + R3 * (2 * unit_roundoff * HS.Mag + HS.Err + fpk::pow_n(Z, 3) / fpk::factorial(9))
      + unit_roundoff * TS;
    static constexpr double CosR =
      unit_roundoff * R4 / 6 + 2 * unit_roundoff2 * Z
      + R4 * (3 * unit_roundoff * HC.Mag + HC.Err + fpk::pow_n(Z, 3) / fpk::factorial(10)) + unit_roundoff * TC;
    static constexpr double Lmax = 2 * unit_roundoff * (1 + R + Z) + unit_roundoff * R + unit_roundoff * Z / 2
                                 + unit_roundoff + TS + unit_roundoff * R + TC + unit_roundoff * Z / 2;
    static constexpr double Abs =
      up(SinR + CosR + 10 * unit_roundoff * Lmax + unit_roundoff * (TS + TC) + table_err * (1 + R));
  };

  // A + B·(rh + ts) + A·(h + tc), h = −zh/2, as above.
  template <dd_type D>
  [[gnu::always_inline]] inline D lean_rotate(D a, D b, double rh, double ts, double h, double tc) noexcept
  {
    const D p {two_prod(b.Hi, rh)};
    const D q {two_prod(a.Hi, h)};
    const D s1{fast_two_sum(a.Hi, p.Hi)};
    const D s2{fast_two_sum(s1.Hi, q.Hi)};
    double  lo{std::fma(a.Lo, h, std::fma(b.Lo, rh, a.Lo + (p.Lo + q.Lo)))};
    lo = std::fma(a.Hi, tc, lo);
    lo = std::fma(b.Hi, ts, lo);
    return fast_two_sum(s2.Hi, (s1.Lo + s2.Lo) + lo);
  }

  // e^r − 1 = r + r²·P(r), P = 1/2! + r/3! + r²/4! + r³/5!.
  inline constexpr fpk::poly<4> lean_exp_c =
    fpk::series<4>([](int k) { return fpk::term{1.0, fpk::factorial(k + 2)}; });

  // e^x, reduced as above.
  // With r = rh + rl and T = 2^(i/64)·2^(j/4096) (within exp_table_err),
  // e^x = 2^m·(T + T·(rh + tp)), tp = rh²·P(rh) + rl in double;
  // T.Hi·rh is error-free and joins T.Hi in an exact fast two-sum. Relative to T:
  // - rh + tp: rl·(e^rh·(e^rl − 1)/rl − 1) (U·R²·(1 + R)); rh²'s rounding,
  //   P's Horner error (at rh, exact) and truncation, tp's fma;
  // - the low parts: 5 roundings within Lmax, the dropped T.Lo·tp, T's error
  //   times 1 + R + TP;
  // divided by the least e^r/T = 1 − R − TP,
  // plus the reduction's error at |x| = 700.
  struct lean_exp
  {
    static constexpr double            R  = exp_r;
    static constexpr fpk::horner_bound HP = fpk::horner_error(lean_exp_c, R, 0);
    static constexpr double TP =
      R * R * HP.Mag * (1 + 3 * unit_roundoff) + unit_roundoff * R * (1 + unit_roundoff); // ≥ |tp|
    static constexpr double ER =
      unit_roundoff * R * R * (1 + R) + R * R * (unit_roundoff * HP.Mag + HP.Err + fpk::pow_n(R, 4) / 720 * 1.0001)
      + unit_roundoff * TP;
    static constexpr double Lmax =
      unit_roundoff * (1 + R) + unit_roundoff * R + unit_roundoff + TP + unit_roundoff * R;
    static constexpr double Rel =
      up((ER + exp_table_err * (1 + R + TP) + 5 * unit_roundoff * Lmax + unit_roundoff * TP) / (1 - R - TP)
         + 700 * exp_reduce_err);
  };

  // 2·atanh s = 2s + 2s·z·P(z), P = 1/3 + z/5 + z²/7.
  inline constexpr fpk::poly<3> lean_log_c = fpk::log_tail_c<3>;

  // ln x, reduced as above.
  // m·Ln2.Hi, ln c's high part and 2s join in two exact fast two-sums
  // (|m·ln 2| ≥ ln 2 > B unless m = 0, and |m·ln 2 + ln c| ≥ ln(129/128) > 2S unless it is 0);
  // the tail t = 2·sh·zh·P(zh) (sh = s.Hi, zh = sh²) and the low parts are summed in double.
  // All bounds absolute, with S = log_s and B = log_c:
  // - t: zh, sh·zh and the product with P round (3U of |t|); P's Horner
  //   error at zh; the truncation (2S⁹/9, widened 1%); and t taken at sh, not
  //   s (|s.Lo| ≤ U·S moves it by 2S²·U·S);
  // - 2s: 64U²·S;
  // - the low sum: 7 roundings within Lsum = 5U·(B + 2S) + |t|, plus per
  //   unit of |m|·ln 2 the same 5U in Lsum (35U²), the product
  //   m·Ln2.Lo's rounding (U²) and Ln2's 2^-104 (PerM);
  // - ln c's table entry: 2^-104 of B.
  struct lean_log
  {
    static constexpr double            S  = log_s;
    static constexpr double            Z  = S * S;
    static constexpr double            B  = log_c;
    static constexpr fpk::horner_bound HP = fpk::horner_error(lean_log_c, Z, unit_roundoff);
    static constexpr double            TT = 2 * S * Z * HP.Mag * (1 + 4 * unit_roundoff); // ≥ |t|
    static constexpr double ET   = 3 * unit_roundoff * TT + 2 * S * Z * HP.Err + 2 * fpk::pow_n(S, 9) / 9 * 1.01
                                 + 2 * Z * unit_roundoff * S * 1.0001;
    static constexpr double Lsum = 5 * unit_roundoff * (B + 2 * S) + TT;
    static constexpr double Abs  = up(ET + 64 * unit_roundoff2 * S + 7 * unit_roundoff * Lsum + table_err * B);
    static constexpr double PerM = up(0.6932 * (36 * unit_roundoff2 + table_err));
  };

  // atan t = t − t·z·P(z), P = 1/3 − z/5 + z²/7 − z³/9 + z⁴/11.
  inline constexpr fpk::poly<5> lean_atan_c =
    fpk::series<5>([](int k) { return fpk::term{k % 2 ? -1.0 : 1.0, 2.0 * k + 3}; });

  // The angle A ± (t + T) from the table's A, T = −th·zh·P(zh) in double (th = t.Hi, zh = th²);
  // A ± t.Hi in one exact fast two-sum (A ≥ atan(1/32) > S unless A = 0). Absolute:
  // - T: three roundings (3U of |T|), P's Horner error at zh, the
  //   alternating series' first omitted term S¹³/13, and T taken at th, not
  //   t (U·S·S²);
  // - t: atan_t_err;
  // - the low sum: 4 roundings within Lsum; the table's 2^-104 of A.
  struct lean_atan
  {
    static constexpr double            S  = atan_t;
    static constexpr double            Z  = S * S;
    static constexpr double            A  = angle_max;
    static constexpr fpk::horner_bound HP = fpk::horner_error(lean_atan_c, Z, unit_roundoff);
    static constexpr double            TT = S * Z * HP.Mag * (1 + 4 * unit_roundoff); // ≥ |T|
    static constexpr double ET =
      3 * unit_roundoff * TT + S * Z * HP.Err + fpk::pow_n(S, 13) / 13 + unit_roundoff * S * Z;
    static constexpr double Lsum = 2 * unit_roundoff * (A + S) + unit_roundoff * A + unit_roundoff * S + TT;
    static constexpr double Abs  = up(ET + atan_t_err + 4 * unit_roundoff * Lsum + table_err * A);
  };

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
  // so |d| ≤ R: the rounding moves asin m by 1/256·1.43, and sin θ is the nearest to it (π/256 and a hair).
  // 1 − a² = 1 − p − (p's error + 2a.Hi·a.Lo), in an exact sum: for p ≥ ½ the sum is exact but for
  // a.Lo's terms (4U², 0 for a double a), and w ≥ 2^-26.5 there, or a.Hi = 1 and 1 − a² = −2a.Lo within 2^-54 of it;
  // below, within 9U² with w ≥ √½. So w is within DW.
  // d = dh + dl: the products' high parts are subtracted exactly. All bounds absolute (|a|, |w|, the table ≤ 1):
  // - dl: 8 roundings within 7U, the dropped products of low parts (3U²), the table's error in both products, DW;
  // - asin dh = dh + dh·t·P(t): four roundings, P's Horner error at t (Dz = U), the first omitted term (231/13312·d¹³);
  //   dl's slope 1 + t/2 (omitted: ⅜t², with its rounding);
  // - nπ/128 (n ≤ 128): the product's low part and π's error; it joins dh in an exact fast two-sum (π/128 > R, or n = 0);
  // - the low sum: 4 roundings within L.
  struct lean_asin
  {
    static constexpr double            R  = 0.0183, T = R * R;
    static constexpr double            DW = 0x1p-78;
    static constexpr double            DL = 7 * unit_roundoff; // ≥ |dl|
    static constexpr fpk::horner_bound HP = fpk::horner_error(lean_asin_c, T, unit_roundoff);
    static constexpr double C  = R * T * HP.Mag; // ≥ |dh³·P|
    static constexpr double ED = 8 * unit_roundoff * DL + 3 * unit_roundoff2 + 2 * table_err + DW;
    static constexpr double EC = R * T * HP.Err + 4 * unit_roundoff * C + 0.01736 * fpk::pow_n(R, 13) * 1.01
                               + DL * (0.4 * T * T + 2 * unit_roundoff);
    static constexpr double L  = C + DL + 8 * unit_roundoff;
    static constexpr double Abs = up(ED + EC + 4 * unit_roundoff * L + (table_err + 2 * unit_roundoff2) * 3.1416);
  };

  struct lean : kernels<lean>
  {
    template <dd_type D>
    [[gnu::always_inline]] static sincos_t sincos(D x) noexcept
    {
      const auto [r, sa, ca] = trig_reduce(x);
      const double rh{r.Hi}, rl{r.Lo};
      const D      z {two_prod(rh, rh)};
      const double zh{z.Hi};
      const double ts{std::fma(fpk::rounded_product(rh, zh), fpk::horner(zh, lean_sin_c.C), rl)};
      const double tc{
        std::fma(fpk::rounded_product(zh, zh), fpk::horner(zh, lean_cos_c.C), -std::fma(rh, rl, 0.5 * z.Lo))};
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
      const double tp{std::fma(fpk::rounded_product(rh, rh), fpk::horner(rh, lean_exp_c.C), r.Lo)};
      const D      p {two_prod(t.Hi, rh)};
      const D      s {fast_two_sum(t.Hi, p.Hi)};
      const double lo{std::fma(t.Hi, tp, std::fma(t.Lo, rh, s.Lo + (p.Lo + t.Lo)))};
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
    static double log_bound(double v) noexcept { return log_abs<lean_log> + log_per<lean_log> * __builtin_fabs(v); }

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
      const double        uh  {p.Hi - 1}, ul{std::fma(f.Lo, c, p.Lo)};
      const double        q   {fpk::horner(uh, lean_cbrt_c.C)};
      const D             th  {two_prod(uh, fpk::third)};
      const double        w   {std::fma(uh * uh, q, std::fma(ul, std::fma(2 * uh, q, fpk::third),
                                                              std::fma(uh, fpk::third_lo, th.Lo)))};
      const D             h   {two_prod(t.Hi, th.Hi)};
      const D             s   {fast_two_sum(t.Hi, h.Hi)};
      const double        lo  {s.Lo + (h.Lo + (t.Lo + std::fma(t.Hi, w, t.Lo * th.Hi)))};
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
                        + (std::fma(a.Hi, cj.Lo, a.Lo * cj.Hi) - std::fma(w.Hi, sj.Lo, w.Lo * sj.Hi))};
      const double t   {d.Hi * d.Hi};
      const double lo  {std::fma(dl, 0.5 * t, dl) + d.Hi * t * fpk::horner(t, lean_asin_c.C)};
      const double side{Acos ? -sign : 1.0};
      const double n   {Acos ? 64 - sign * j : static_cast<double>(j)};
      const D      q   {two_prod(n, C::PiStep.Hi)};
      const D      v   {fast_two_sum(q.Hi, side * d.Hi)};
      const D      r   {fast_two_sum(v.Hi, v.Lo + (q.Lo + (n * C::PiStep.Lo + side * lo)))};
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

  // The square roots: one kernel each, whose bound is the dd operations' own.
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
