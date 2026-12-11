// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The double kernels of the math engine's double tier (math/detail/entry.hpp):
// a small libm in `double`, polynomials in Horner form with explicit std::fma, Cody-Waite range reduction,
// and only std::fma / sqrt / nearbyint from <cmath>.
// sin, cos and sinh evaluate Taylor series;
// exp, log, atan and asin minimax fits (math/detail/minimax.hpp, generated with Sollya,
// each with a certified bound of its relative error).
//
// A kernel takes a target T in bits:
// its polynomials get the fewest terms whose approximation error stays below 2^-T relative,
// and its error bound for that size is proved at compile time from the coefficients and argument range:
// the first omitted term or the fit's certified bound, each Horner step's rounding,
// the constants' and the reduction's roundings.
// These are first-order bounds of IEEE round-to-nearest
// (each operation within U = unit_roundoff = 2^-53, relatively);
// up() widens each by 2^-30 of itself for the second-order terms and the bound arithmetic's roundings.
#ifndef LIBQ_MATH_DETAIL_FP_HPP
#define LIBQ_MATH_DETAIL_FP_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/float_bits.hpp> // frexp, scale_pow2 (constexpr, reproducible)
#include <q/math/detail/minimax.hpp>  // the certified minimax fits

#ifndef LIBQ_MATH_NO_FP // ===== FP engine present (needs <cmath> + an FPU) =====

  #include <algorithm>
  #include <array>
  #include <cmath> // std::fma, std::sqrt, std::nearbyint ONLY
  #include <concepts>
  #include <cstddef>
  #include <utility>

namespace q::math::detail::fp
{
  using std::fma;

  // c0·z^n + c1·z^(n-1) + … + cn as an fma chain from the highest coefficient down (Horner):
  // the same operation order as writing the chain out by hand.
  template <std::floating_point T, typename... C>
  [[gnu::always_inline]] inline T horner(T z, T c0, C... cs)
  {
    T p{c0};
    ((p = fma(p, z, static_cast<T>(cs))), ...);
    return p;
  }

  // The same over a coefficient array, highest degree first.
  template <std::size_t N>
  [[gnu::always_inline]] inline double horner(double z, const std::array<double, N>& c)
  {
    return [&]<std::size_t... I>(std::index_sequence<I...>)
    {
      double p{c[0]};
      ((p = fma(p, z, c[I + 1])), ...);
      return p;
    }(std::make_index_sequence<N - 1>{});
  }

  inline constexpr double half_pi_lo  = 0x1.1a62633145c07p-54; // π/2 − pi_half
  inline constexpr double two_over_pi = 0x1.45f306dc9c883p-1;  // 2/π
  inline constexpr double ln2_hi      = 0x1.62e42fee00000p-1;  // ln2  high (33 bits)
  inline constexpr double ln2_lo      = 0x1.a39ef35793c76p-33; // ln2  low
  inline constexpr double log2e       = 0x1.71547652b82fep+0;  // 1/ln2
  inline constexpr double ln2_full    = 0x1.62e42fefa39efp-1;  // ln2
  inline constexpr double log10e      = 0x1.bcb7b1526e50ep-2;  // 1/ln10
  inline constexpr double sqrt_half   = 0x1.6a09e667f3bcdp-1;  // √½
  inline constexpr double pi_double   = 0x1.921fb54442d18p+1;  // π
  inline constexpr double pi_half     = 0x1.921fb54442d18p+0;  // π/2
  inline constexpr double pi_sixth    = 0x1.0c152382d7366p-1;  // π/6
  inline constexpr double inv_sqrt3   = 0x1.279a74590331cp-1;  // 1/√3 = tan(π/6)
  inline constexpr double tan_pi12    = 0x1.126145e9ecd56p-2;  // tan(π/12) ≈ 0.2679
  inline constexpr double third       = 1.0 / 3.0;
  inline constexpr double third_lo    = 0x1.5555555555555p-56; // 1/3 − third = 2^-54/3

  // Under -ffp-contract=fast (GCC's default) a product feeding a later sum may be fused into an fma,
  // which adds the exact product where an error-free transformation expects the rounded one.
  // fenced() keeps an operand of an error-free sum out of that, at no runtime cost.
  constexpr double fenced(double x) noexcept { return __builtin_assoc_barrier(x); }

  // The product rounded once, which the compiler cannot fuse further:
  // fma(a, b, +0) (+0 keeps it from folding back to a·b), one instruction with hardware FMA;
  // without it nothing contracts.
  constexpr double rounded_product(double a, double b) noexcept
  {
  #if LIBQ_HAS_FMA
    return std::fma(a, b, 0.0);
  #else
    return a * b;
  #endif
  }

  // A value as the unevaluated sum Hi + Lo of two doubles,
  // and the error-free sums that make one (the dd tier's arithmetic builds on them).
  struct hilo
  {
    double Hi;
    double Lo;
  };

  constexpr hilo two_sum(double a, double b) noexcept
  {
    a = fenced(a);
    b = fenced(b);
    const double s{a + b}, bb{s - a};
    return {s, (a - (s - bb)) + (b - bb)};
  }

  // |a| ≥ |b| (or a == 0).
  constexpr hilo fast_two_sum(double a, double b) noexcept
  {
    a = fenced(a);
    b = fenced(b);
    const double s{a + b};
    return {s, b - (s - a)};
  }

  // The bound arithmetic.
  inline constexpr double unit_roundoff  = 0x1p-53; // U in the comments
  inline constexpr double unit_roundoff2 = unit_roundoff * unit_roundoff;
  // Absolute slack for results near the bottom of the double range
  // (a subnormal or underflowing ldexp, a square below 2^-1022): far below every grid the tier serves.
  inline constexpr double tiny = 0x1p-500;

  // How far each constant is from its value (computed offline at 300 bits, rounded up).
  inline constexpr double half_pi_res   = 0x1p-109;       // |π/2 − Hi − Lo|      (2^-109.04)
  inline constexpr double ln2_res       = 0x1p-86;        // |ln2 − Hi − Lo|      (2^-86.15)
  inline constexpr double ln2_full_err  = 1.25 * 0x1p-55; // relative          (2^-54.73)
  inline constexpr double log2e_err     = 1.02 * 0x1p-56; // relative          (2^-55.98)
  inline constexpr double log10e_err    = 1.0 * 0x1p-55;  // relative          (2^-55.13)
  inline constexpr double pi_err        = 1.11 * 0x1p-53; // absolute          (2^-52.86)
  inline constexpr double pi_half_err   = 1.11 * 0x1p-54; // absolute          (2^-53.86)
  inline constexpr double pi_sixth_err  = 1.0 * 0x1p-54;  // absolute          (2^-54.05)
  inline constexpr double inv_sqrt3_err = 1.21 * 0x1p-55; // absolute          (2^-54.73)

  constexpr double up(double b) { return b * (1 + 0x1p-30); }
  constexpr double pow_n(double x, int n)
  {
    double r{1};
    for (int i = 0; i < n; ++i)
      r *= x;
    return r;
  }
  constexpr double factorial(int n)
  {
    double r{1};
    for (int i = 2; i <= n; ++i)
      r *= i;
    return r;
  }

  // A polynomial's coefficients, highest degree first, each with its relative distance from the exact rational it
  // stands for.
  template <std::size_t N>
  struct poly
  {
    std::array<double, N> C;
    std::array<double, N> Err;
  };

  // Σ_{k<N} sign(k)/den(k)·z^k: each coefficient one correctly rounded division of integers below 2^53,
  // so within U of its value (exact when den is a power of two).
  template <std::size_t N, typename F>
  consteval poly<N> series(F term)
  {
    poly<N> p{};
    for (std::size_t k = 0; k < N; ++k)
    {
      const auto [sign, den] = term(static_cast<int>(k));
      if (!(den < 0x1p53))
        std::unreachable(); // a denominator must be a double exactly
      int        e{0};
      const bool pow2{::q::detail::frexp(den, &e) == 0.5};
      p.C[N - 1 - k]   = sign / den;
      p.Err[N - 1 - k] = pow2 ? 0.0 : unit_roundoff;
    }
    return p;
  }

  struct term
  {
    double Sign, Den;
  };

  // Horner's evaluation of p (one fma per step) for |z| ≤ Z,
  // where the z it is given lies within relative Dz of the exact argument:
  // Mag bounds |p| and Err the distance of the computed value from p at the exact argument.
  // Step k's value lies within Err of p_k = p_(k−1)·z + c_k; the fma's rounding adds U of it.
  struct horner_bound
  {
    double Mag, Err;
  };

  template <std::size_t N>
  consteval horner_bound horner_error(const poly<N>& p, double Z, double Dz)
  {
    double P{__builtin_fabs(p.C[0])}, E{__builtin_fabs(p.C[0]) * p.Err[0]};
    for (std::size_t k = 1; k < N; ++k)
    {
      E = E * Z * (1 + Dz) + P * Z * Dz + __builtin_fabs(p.C[k]) * p.Err[k];
      P = P * Z + __builtin_fabs(p.C[k]);
      E += unit_roundoff * (P + E);
    }
    return {P, E};
  }

  // The fewest terms n ≤ Max whose truncation trunc(n) is at most 2^-T.
  template <std::invocable<int> F>
  consteval int terms_for(int T, int Max, F trunc)
  {
    for (int n = 1; n < Max; ++n)
      if (trunc(n) <= pow_n(0.5, T))
        return n;
    return Max;
  }

  // The fewest terms of a minimax fit (math/detail/minimax.hpp) whose certified error is at most 2^-T,
  // from its errors by terms − min; the most it has past them.
  template <std::size_t M>
  consteval int fit_terms(int T, int min, const std::array<double, M>& errs)
  {
    for (std::size_t i = 0; i + 1 < M; ++i)
      if (errs[i] <= pow_n(0.5, T))
        return min + static_cast<int>(i);
    return min + static_cast<int>(M) - 1;
  }
  // A fit as a poly for horner_error: its coefficients are the doubles themselves, exact (Err 0);
  // the fit's own Err is the approximation term.
  template <std::size_t N>
  consteval poly<N> exact_poly(const minimax::fit<N>& f)
  {
    poly<N> p{};
    p.C = f.C;
    return p;
  }

  // The target of the full kernels: truncation below 2^-58, a thirty-second of their rounding error.
  inline constexpr int full_bits = 58;

  // sinh, asinh and acosh have a sharp form, which reaches 47 bits but costs 15–40% more,
  // and a plain one, which reaches 46: targets up to plain_bits (fp_target = bits + 10) take the plain one.
  inline constexpr int plain_bits = 56;

  // sin and cos on the reduced argument r, |r| ≤ r_trig.
  // The reduction of |x| ≤ 2^20 leaves |r| ≤ π/4 + 2^-32 (x·2/π is within 2^-32.6 of exact).
  inline constexpr double r_trig  = 0x1.9220p-1; // 0.78540039 ≥ π/4 + 2^-30
  inline constexpr double z_trig  = r_trig * r_trig;
  inline constexpr double sin_min = 1 - z_trig / 6; // ≤ sin r / r
  inline constexpr double cos_min = 1 - z_trig / 2 + z_trig * z_trig / 24 - z_trig * z_trig * z_trig / 720; // ≤ cos r

  // sin r = r·Σ (−1)^k z^k/(2k+1)!; cos r = Σ (−1)^k z^k/(2k)!, z = r².
  // Both series alternate with falling terms, so the first omitted term bounds the tail.
  constexpr double sin_trunc(int n) { return pow_n(z_trig, n) / factorial(2 * n + 1) / sin_min; }
  constexpr double cos_trunc(int n) { return pow_n(z_trig, n) / factorial(2 * n) / cos_min; }
  template <int T>
  inline constexpr int sin_terms = terms_for(T, 9, sin_trunc);
  template <int T>
  inline constexpr int cos_terms = terms_for(T, 10, cos_trunc);

  template <int N>
  inline constexpr poly<N> sin_c = series<N>([](int k) { return term{k % 2 ? -1.0 : 1.0, factorial(2 * k + 1)}; });
  template <int N>
  inline constexpr poly<N> cos_c = series<N>([](int k) { return term{k % 2 ? -1.0 : 1.0, factorial(2 * k)}; });

  // Relative errors of sin_poly and cos_poly at the r they are given:
  // the Horner error and the truncation over the least |sin r / r| or cos r,
  // and for sin the final product's rounding.
  template <int N>
  inline constexpr double sin_poly_rel = []
  {
    const horner_bound h{horner_error(sin_c<N>, z_trig, unit_roundoff)};
    return up((h.Err + sin_trunc(N) * sin_min) / sin_min + unit_roundoff);
  }();
  template <int N>
  inline constexpr double cos_poly_rel = []
  {
    const horner_bound h{horner_error(cos_c<N>, z_trig, unit_roundoff)};
    return up((h.Err + cos_trunc(N) * cos_min) / cos_min);
  }();

  template <int N>
  [[gnu::always_inline]] inline double sin_poly(double r)
  {
    const double z{r * r};
    return r * horner(z, sin_c<N>.C);
  }

  template <int N>
  [[gnu::always_inline]] inline double cos_poly(double r)
  {
    return horner(r * r, cos_c<N>.C);
  }

  // Quadrant reduction: x → r = x − k·π/2 and q = k mod 4.
  // r1 = x − k·Hi is exact: k ≠ 0 needs |x| > ½, so both terms are multiples of 2^-53, and |r1| < 1.
  // The second fma rounds once, and Hi + Lo misses π/2 by half_pi_res:
  // r is within U·|r| + |k|·half_pi_res of x − k·π/2.
  inline double reduce_quadrant(double x, long& q, double& k)
  {
    k = std::nearbyint(x * two_over_pi);
    double r{fma(-k, pi_half, x)};
    r = fma(-k, half_pi_lo, r);
    q = static_cast<long>(k) & 3;
    return r;
  }

  // sin, cos and tan of |x| ≤ 2^20, sized to T bits.
  // The reduction's U·|r| moves sin r by U·|r| ≤ U·|sin r|/sin_min and cos r by U·r² ≤ U·z_trig/cos r, relatively;
  // its |k|·half_pi_res is absolute, with |k| ≤ 1.2·max(1, |x|).
  // So each value is within Rel·|v| + AbsX·max(1, |x|).
  template <int T>
  struct trig_k
  {
    static constexpr int    NS = sin_terms<T>, NC = cos_terms<T>;
    static constexpr double Rel =
      up(std::max(sin_poly_rel<NS> + unit_roundoff / sin_min, cos_poly_rel<NC> + unit_roundoff * z_trig / cos_min));
    static constexpr double AbsX = up(1.2 * half_pi_res);
    // tan = s/c or −c/s: both relative errors and the division's;
    // the reduction's U·|r| moves tan r by 2U·|r|/|sin 2r| ≤ 1.571U of it,
    // and |k|·half_pi_res by sec² = 1 + t² times itself.
    static constexpr double TanRel = up(sin_poly_rel<NS> + cos_poly_rel<NC> + unit_roundoff + 1.5710 * unit_roundoff);

    // sin x is sin, cos, −sin, −cos of r in quadrants 0…3; cos x is sin x one quadrant on.
    static double quadrant(double x, long shift, double& bound)
    {
      long         q;
      double       k;
      const double r{reduce_quadrant(x, q, k)};
      q = (q + shift) & 3;
      const double p{q & 1 ? cos_poly<NC>(r) : sin_poly<NS>(r)};
      const double v{q & 2 ? -p : p};
      bound = Rel * __builtin_fabs(v) + AbsX * std::max(1.0, __builtin_fabs(x)) + tiny;
      return v;
    }
    static double sin(double x, double& bound) { return quadrant(x, 0, bound); }
    static double cos(double x, double& bound) { return quadrant(x, 1, bound); }

    // False on a pole (odd quadrant with s == 0).
    static bool tan(double x, double& t, double& bound)
    {
      long         q;
      double       k;
      const double r{reduce_quadrant(x, q, k)};
      const double s{sin_poly<NS>(r)}, c{cos_poly<NC>(r)};
      if (q & 1)
      {
        if (s == 0.0)
          return false;
        t = -c / s;
      }
      else
        t = s / c;
      const double mx{std::max(1.0, __builtin_fabs(x))};
      bound = TanRel * __builtin_fabs(t) + (1 + t * t) * AbsX * mx + tiny;
      return true;
    }
  };

  // e^r on |r| ≤ r_exp: the minimax fit of N terms (math/detail/minimax.hpp),
  // within its certified Err of e^r, relatively.
  inline constexpr double r_exp   = 0x1.63p-2; // 0.34668 ≥ ln2/2 + 2^-40 (the fit's interval)
  inline constexpr double exp_max = 1.4144;    // ≥ e^r_exp
  template <int T>
  inline constexpr int exp_terms = fit_terms(T, minimax::exp_min, minimax::exp_err);

  // Relative error of exp_poly at the r it is given: Horner's, absolute, over e^r ≥ 1/exp_max, and the fit's Err.
  template <int N>
  inline constexpr double exp_poly_rel = []
  {
    const horner_bound h{horner_error(exact_poly(minimax::exp_fit<N>), r_exp, 0)};
    return up(h.Err * exp_max + minimax::exp_fit<N>.Err);
  }();

  template <int N>
  [[gnu::always_inline]] inline double exp_poly(double r)
  {
    return horner(r, minimax::exp_fit<N>.C);
  }

  // sinh a = a + a·z·P(z) for 0 ≤ a < ln 2, z = a² ≤ z_sinh, P = Σ z^k/(2k+3)!.
  // Relative to sinh a ≥ a: z·P's truncation (the first omitted term, widened by 1% for the rest),
  // z and a·z rounding (2U of z·P), P's Horner error at z, and the fma's rounding.
  inline constexpr double z_sinh = 0.4805; // ≥ (ln 2)² = 0.480453
  constexpr double sinh_trunc(int n) { return pow_n(z_sinh, n + 1) / factorial(2 * n + 3) * 1.01; }
  template <int T>
  inline constexpr int sinh_terms = terms_for(T, 9, sinh_trunc);

  template <int N>
  inline constexpr poly<N> sinh_c = series<N>([](int k) { return term{1.0, factorial(2 * k + 3)}; });

  template <int N>
  inline constexpr double sinh_poly_rel = []
  {
    const horner_bound h{horner_error(sinh_c<N>, z_sinh, unit_roundoff)};
    return up(z_sinh * (2 * unit_roundoff * h.Mag + h.Err) + sinh_trunc(N) + unit_roundoff);
  }();

  // e^x = 2^k·e^r, x = k·ln2 + r, for |x| ≤ 745 (|k| ≤ 1100):
  // larger |x| overflow to infinity or underflow to 0, both within the bound's tiny or failing every test downstream.
  // r1 = x − k·Hi is exact (Hi has 33 bits, k at most 11, and x − k·Hi is a multiple of 2^-54 below ½);
  // the second fma rounds once (U·|r|, moving e^r by U·r_exp relatively)
  // and Hi + Lo misses ln 2 by ln2_res (|k|·ln2_res).
  // An optional low part of x adds one more rounding of r.
  template <int T>
  struct exp_k
  {
    static constexpr int    N     = exp_terms<T>;
    static constexpr double Rel   = up(exp_poly_rel<N> + unit_roundoff * r_exp + 1100 * ln2_res);
    static constexpr double RelLo = up(Rel + unit_roundoff * r_exp);

    [[gnu::always_inline]] static double reduce(double x, double& k)
    {
      k = std::nearbyint(x * log2e);
      return fma(-k, ln2_lo, fma(-k, ln2_hi, x));
    }
    [[gnu::always_inline]] static double value(double x)
    {
      double       k;
      const double r{reduce(x, k)};
      return ::q::detail::scale_pow2(exp_poly<N>(r), static_cast<int>(k));
    }
    [[gnu::always_inline]] static double value(double x, double lo)
    {
      double       k;
      const double r{reduce(x, k) + lo};
      return ::q::detail::scale_pow2(exp_poly<N>(r), static_cast<int>(k));
    }
    static double exp(double x, double& bound)
    {
      const double v{value(x)};
      bound = Rel * v + tiny;
      return v;
    }

    // 2^x = 2^k·e^((x − k)·ln 2): x − k is exact (|x| < 2^52),
    // and its product with ln 2 rounds once on top of the constant's 2^-54.5.
    static constexpr double Rel2 = up(exp_poly_rel<N> + (unit_roundoff + ln2_full_err) * r_exp);
    static double exp2(double x, double& bound)
    {
      const double k{std::nearbyint(x)};
      const double r{(x - k) * ln2_full};
      const double v{::q::detail::scale_pow2(exp_poly<N>(r), static_cast<int>(k))};
      bound = Rel2 * v + tiny;
      return v;
    }

    // The hyperbolics from e = e^x within Rel:
    // cosh's two positive terms keep it relative (1/e adds one rounding, the sum another);
    // tanh = (e^2x − 1)/(e^2x + 1) is within Rel + |t|·(Rel + 3U).
    // sinh of a = |x| ≥ ln 2 (ln2_full is above it) takes (e − 1/e)/2 with e ≥ 2:
    // e's Rel and 1/e's Rel + U over the difference are at most Rel·coth a + U/(e² − 1) ≤ Rel·5/3 + U/3,
    // and the difference rounds once; below ln 2 the odd series, relative (sinh_poly_rel).
    // The plain form takes the difference throughout: within (Rel + U)·cosh x + U·|sinh x|, and cosh ≤ |sinh| + 1.
    static constexpr int    NSh = sinh_terms<T>;
    static constexpr double SinhRel =
      up(std::max(sinh_poly_rel<NSh>, Rel * 5 / 3 + unit_roundoff / 3 + unit_roundoff));
    static constexpr double SinhPlainRel = up(Rel + 2 * unit_roundoff), SinhPlainAbs = up(Rel + unit_roundoff);
    static constexpr double CoshRel = up(Rel + 2 * unit_roundoff);
    static constexpr double TanhRel = up(Rel + 3 * unit_roundoff), TanhAbs = up(Rel);

    static double sinh(double x, double& bound)
    {
      if constexpr (T <= plain_bits)
      {
        const double e{value(x)};
        const double v{(e - 1.0 / e) * 0.5};
        bound = SinhPlainRel * __builtin_fabs(v) + SinhPlainAbs + tiny;
        return v;
      }
      const double a{x < 0 ? -x : x};
      double       m;
      if (a < ln2_full)
      {
        const double z{a * a};
        m = fma(a * z, horner(z, sinh_c<NSh>.C), a);
      }
      else
      {
        const double e{value(a)};
        m = (e - 1.0 / e) * 0.5;
      }
      bound = SinhRel * m + tiny;
      return x < 0 ? -m : m;
    }
    static double cosh(double x, double& bound)
    {
      const double e{value(x)};
      const double v{(e + 1.0 / e) * 0.5};
      bound = CoshRel * v + tiny;
      return v;
    }
    static double tanh(double x, double& bound)
    {
      const double e{value(x + x)};
      const double v{(e - 1.0) / (e + 1.0)};
      bound = TanhRel * __builtin_fabs(v) + TanhAbs + tiny;
      return v;
    }
  };

  // ln x for x > 0: frexp to m ∈ [√½, √2), ln x = e·ln2 + 2·atanh f with f = (m − 1)/(m + 1), |f| ≤ f_max:
  // 2·atanh f ≈ 2f·q(f²), the minimax fit over |f| ≤ f_max.
  // The Hi + Lo form (value_hl) keeps the series 2f·Σ f^2k/(2k+1),
  // whose tail is at most f^2n/((2n+1)(1 − f²)) of the sum (which is ≥ 1).
  inline constexpr double f_max = 0.1716; // ≥ (√2 − 1)/(√2 + 1) = 0.171573 (the fit's interval)
  inline constexpr double z_log = f_max * f_max;
  constexpr double log_trunc(int n) { return pow_n(z_log, n) / ((2 * n + 1) * (1 - z_log)); }
  template <int T>
  inline constexpr int log_terms = terms_for(T, 11, log_trunc);

  // The series without its constant term, over z: Σ z^k/(2k+3).
  template <int N>
  inline constexpr poly<N> log_tail_c = series<N>([](int k) { return term{1.0, 2.0 * k + 3}; });

  // m − 1 is exact (Sterbenz), m + 1 and the quotient round: f within 2U, which moves atanh f by 2U/(1 − f²) of
  // itself. The Horner error and the truncation are relative (the sum is ≥ 1); 2f·p rounds once.
  // Then e·Hi is exact and the two fmas round once each, relative to |v|:
  // for e ≠ 0, |v| ≥ ln2/2 ≥ |2 atanh f|, and |e|·ln2_res ≤ 3·ln2_res·|v|;
  // for e = 0 both fmas return 2f·p exactly.
  // value's polynomial is the minimax fit of atanh f / f (math/detail/minimax.hpp) of N terms,
  // within its certified Err;
  // value_hl's is the series' tail of NT terms (log_tail_c), whose truncation is log_trunc(NT).
  template <int T>
  struct log_k
  {
    static constexpr int    N    = fit_terms(T, minimax::atanh_min, minimax::atanh_err);
    static constexpr int    NT   = log_terms<T>;
    static constexpr double MRel = []
    {
      const horner_bound h{horner_error(exact_poly(minimax::atanh_fit<N>), z_log, unit_roundoff)};
      return h.Err + minimax::atanh_fit<N>.Err + unit_roundoff + 2 * unit_roundoff / (1 - z_log);
    }();
    static constexpr double Rel   = up(MRel + 2 * unit_roundoff + 3 * ln2_res);
    static constexpr double Rel2  = up(Rel + unit_roundoff + log2e_err);
    static constexpr double Rel10 = up(Rel + unit_roundoff + log10e_err);

    // x = m·2^e with m ∈ [√½, √2).
    [[gnu::always_inline]] static double mantissa(double x, int& e)
    {
      double m{::q::detail::frexp(x, &e)};
      if (m < sqrt_half)
      {
        m += m;
        --e;
      }
      return m;
    }

    [[gnu::always_inline]] static double value(double x)
    {
      int          e;
      const double m   {mantissa(x, e)};
      const double f   {(m - 1.0) / (m + 1.0)};
      const double logm{2.0 * f * horner(f * f, minimax::atanh_fit<N>.C)};
      const double r   {fma(static_cast<double>(e), ln2_hi, logm)};
      return fma(static_cast<double>(e), ln2_lo, r);
    }
    // ln x as Hi + Lo, for pow and cbrt, whose y = c·ln x multiplies the log's error by |y|.
    // With b + Bl = m + 1 exactly (both differences exact by Sterbenz)
    // and r = a − f·b exact (f is the rounded quotient),
    // Fl = (r − f·Bl)/b puts f + Fl within 4U² of a/(m + 1), and |Fl| ≤ 2U·|f|.
    // Then ln m = 2f + T, T = 2Fl + 2f·z·q(z), q = Σ z^k/(2k+3),
    // and 2f joins e·Hi in an exact two-sum; only T and the low parts round.
    // Relative to |ln x|, the error is HlRel:
    // - e = 0 (|ln x| ≥ |2f|), in units of |2f|: q evaluated at f, not f +
    //   Fl (the slope of 2·atanh f − 2f is 2z/(1 − z): 2U·z_log/(1 −
    //   z_log)); Fl's own error; Horner and the truncation; the product
    //   2f·z and T's fma (U each);
    // - e ≠ 0 (|ln x| ≥ 0.3466·|e|, |2f| ≤ 0.3432): that, plus the two
    //   additions of the low parts, e·Lo's rounding and ln2_res, per |e|.
    static constexpr double HlRel = []
    {
      const horner_bound h{horner_error(log_tail_c<NT - 1>, z_log, unit_roundoff)};
      const double       t{z_log * h.Mag + 2 * unit_roundoff}; // |T|/|2f|
      const double a2f{2 * unit_roundoff * z_log / (1 - z_log) + 4 * unit_roundoff2 / (1 - z_log) + log_trunc(NT)
                       + z_log * (h.Err + unit_roundoff * h.Mag) + unit_roundoff * t};
      const double per_e{2 * unit_roundoff * (0.7 * unit_roundoff + ln2_lo) + unit_roundoff * ln2_lo + ln2_res};
      const double rest {2 * unit_roundoff * (0.35 * unit_roundoff + 0.3432 * t)};
      return up(std::max(a2f, (0.3432 * a2f + rest + per_e) / 0.3466));
    }();
    [[gnu::always_inline]] static double value_hl(double x, double& lo)
    {
      int          e;
      const double m{mantissa(x, e)};
      const double a{m - 1.0}, b{m + 1.0};
      const double bl{m - (b - 1.0)};
      const double f {a / b};
      const double fl{fma(-f, bl, fma(-f, b, a)) / b};
      const double z {f * f};
      const double f2{f + f};
      const double t {fma(fenced(f2 * z), horner(z, log_tail_c<NT - 1>.C), fl + fl)};
      const double ed{static_cast<double>(e)};
      const hilo   h {two_sum(ed * ln2_hi, f2)};
      const hilo   v {fast_two_sum(h.Hi, (h.Lo + ed * ln2_lo) + t)};
      lo = v.Lo;
      return v.Hi;
    }

    static double log(double x, double& bound)
    {
      const double v{value(x)};
      bound = Rel * __builtin_fabs(v) + tiny;
      return v;
    }
    static double log2(double x, double& bound)
    {
      const double v{value(x) * log2e};
      bound = Rel2 * __builtin_fabs(v) + tiny;
      return v;
    }
    static double log10(double x, double& bound)
    {
      const double v{value(x) * log10e};
      bound = Rel10 * __builtin_fabs(v) + tiny;
      return v;
    }

    // asinh and acosh as A = ln(1 + u), u ≥ 0 given as uh + ul with |ul| ≤ U·uh, through ln's Hi + Lo:
    // 1 + uh = wh + e1 exactly, wl = e1 + ul rounds once, and A = ln wh + ln(1 + q), q = wl/wh.
    // If wh = 1, q = wl and only wl's rounding is left;
    // below 2, |wl| ≤ U·wh and A ≥ U, so |q| ≤ A·(1 + 2^-50); from 2 on, |q| ≤ 2U ≤ 3U·A.
    // Relative to A: ln wh within HlRel of |ln wh| ≤ 2A;
    // wl's rounding, the quotient's, the sum with ln wh's Lo and the final sum (U each, as |q| ≤ A);
    // q − ln(1 + q) ≤ q²/2 (½U). Log1pRel collects these; the callers add u's own error.
    static constexpr double Log1pRel = up(2 * HlRel + 4 * unit_roundoff * (1 + 0x1p-50) + 0.5 * unit_roundoff);
    [[gnu::always_inline]] static double log1p_hl(double uh, double ul)
    {
      const hilo   w {two_sum(1.0, uh)};
      const double wl{w.Lo + ul};
      double       lo;
      const double v{value_hl(w.Hi, lo)};
      return v + (lo + wl / w.Hi);
    }
    // asinh a, a = |x| ≤ 2^500: u = a + t, t = a²/(1 + √(1 + a²)), the sum exact.
    // t is within 4.5U (a², the fma's ½U through the root, the root, 1 + √ and the quotient),
    // which moves A by 4.5U·t/(1 + u) absolutely;
    // with a = sinh A, t = cosh A − 1, so relative to A that is 4.5U·(1 − e^-A)²/(2A) ≤ 4.5U·0.2037
    // (the maximum, at A ≈ 1.26).
    static constexpr double AsinhRel = up(Log1pRel + 4.5 * unit_roundoff * 0.2037);
    // The plain form: below 1, ln(a + √(a² + 1)), whose argument is within 2.5U (fma, √, sum);
    // above, ln a + ln(1 + √(1 + 1/a²)), the second argument within 2U and the sum one more rounding.
    // Both: within (Rel + U)·|v| + 2.5U.
    static constexpr double AhRel = up(Rel + unit_roundoff), AsinhAbs = up(2.5 * unit_roundoff);
    static double asinh(double x, double& bound)
    {
      const double a{x < 0 ? -x : x};
      if constexpr (T <= plain_bits)
      {
        const double m{a <= 1.0 ? value(a + std::sqrt(fma(a, a, 1.0)))
                                : value(a) + value(1.0 + std::sqrt(1.0 + 1.0 / (a * a)))};
        bound = AhRel * m + AsinhAbs + tiny;
        return x < 0 ? -m : m;
      }
      const double t{(a * a) / (1.0 + std::sqrt(fma(a, a, 1.0)))};
      const hilo   u{two_sum(a, t)};
      const double m{log1p_hl(u.Hi, u.Lo)};
      bound = AsinhRel * m + tiny;
      return x < 0 ? -m : m;
    }

    // acosh x, 1 ≤ x ≤ 2^500: u = y + s, y = x − 1, s = √(y² + 2y) (one fma), the sum exact.
    // y is exact below 2^53; above, its rounding moves A by at most U·y/(1 + u) ≤ U, and A ≥ 37.
    // s is within 1.5U, which moves A by 1.5U·s/(1 + u);
    // with s = sinh A, 1 + u = e^A, relative to A that is 1.5U·(1 − e^-2A)/(2A) ≤ 1.5U.
    static constexpr double AcoshRel = up(Log1pRel + 1.5 * unit_roundoff + unit_roundoff / 37);
    // The plain form: ln x + ln(1 + s), s = √d, d = 1 − 1/x².
    // 1/x² is within 2U, and d (exact by Sterbenz, else one rounding of at most U·d) within 2U of 1 − 1/x²,
    // which moves √d by at most 2U/s; the root, the sum and the logs add (Rel + U)·|v| + 2U.
    // At x = 1, s = 0 makes the bound infinite.
    static double acosh(double x, double& bound)
    {
      if constexpr (T <= plain_bits)
      {
        const double s{std::sqrt(1.0 - 1.0 / (x * x))};
        const double v{value(x) + value(1.0 + s)};
        bound = AhRel * v + up(2 * unit_roundoff) + up(2 * unit_roundoff * (1 + 0x1p-50)) / s + tiny;
        return v;
      }
      const double y{x - 1.0};
      const double s{std::sqrt(fma(y, y, y + y))};
      const hilo   u{two_sum(y, s)};
      const double v{log1p_hl(u.Hi, u.Lo)};
      bound = AcoshRel * v + tiny;
      return v;
    }

    // atanh |x| < 1: ½·ln((1 + a)/(1 − a)), the quotient within 3U.
    static constexpr double AtanhAbs = up(1.5 * unit_roundoff);
    static double atanh(double x, double& bound)
    {
      const double a{x < 0 ? -x : x};
      const double m{0.5 * value((1.0 + a) / (1.0 - a))};
      bound = Rel * m + AtanhAbs + tiny;
      return x < 0 ? -m : m;
    }
  };

  // atan: |x| > 1 through π/2 − atan(1/x); then a > tan(π/12) through the π/6 addition formula,
  // so |t| ≤ t_max; atan t ≈ t·q(t²), the minimax fit over |t| ≤ t_max.
  inline constexpr double t_max    = 0.2681; // ≥ tan(π/12) = 0.267949 (the fit's interval)
  inline constexpr double z_atan   = t_max * t_max;
  inline constexpr double atan_min = 1 - z_atan / 3; // ≤ atan t / t

  // atan(n/d), n, d ≥ 0, with at most one division: n ≤ d after a swap (the swap is π/2 − r),
  // and where n/d > tan(π/12) the π/6 step folds into the quotient,
  // t = (n − c·d)/(d + c·n) = tan(atan(n/d) − atan c), chosen by n > tan(π/12)·d without dividing first.
  // Unreduced (|x| ≤ tan(π/12), the only case where |v| can be small):
  // the Horner error and truncation over atan t / t, and fma(t, p, 0)'s rounding, relative.
  // Every other path adds absolute errors, in units of U:
  // t's roundings (at most three: the two fmas and the quotient, or the quotient alone) move atan by 3·t_max;
  // the constants c and π/6 by 0.23 and 0.5 (atan(c̃) is within |c̃ − c|·¾ of π/6); fma(t, p, π/6) rounds by π/4;
  // ½ more for a quotient rounded before the step (none is now, so this is slack);
  // π/2 − r by 0.56 (the constant) and π/2 (the rounding); and t·(Horner + truncation) of the polynomial itself.
  // The polynomial is the minimax fit of atan t / t (math/detail/minimax.hpp) of N terms:
  // within Err·(atan t / t) ≤ Err of it, absolutely.
  template <int T>
  struct atan_k
  {
    static constexpr int    N       = fit_terms(T, minimax::atan_min, minimax::atan_err);
    static constexpr double PolyAbs = []
    {
      const horner_bound h{horner_error(exact_poly(minimax::atan_fit<N>), z_atan, unit_roundoff)};
      return h.Err + minimax::atan_fit<N>.Err;
    }();
    static constexpr double Rel = up(PolyAbs / atan_min + unit_roundoff);
    static constexpr double Abs =
      up(t_max * PolyAbs + 3 * t_max * unit_roundoff + inv_sqrt3_err * 0.75 + pi_sixth_err + r_trig * unit_roundoff
         + 0.5 * unit_roundoff + pi_half_err + 1.5708 * unit_roundoff);

    [[gnu::always_inline]] static double core(double t, double off)
    {
      return fma(t, horner(t * t, minimax::atan_fit<N>.C), off);
    }
    // atan(lo/hi), 0 ≤ lo ≤ hi, hi > 0.
    [[gnu::always_inline]] static double reduced(double lo, double hi)
    {
      if (lo > tan_pi12 * hi)
        return core(fma(-inv_sqrt3, hi, lo) / fma(inv_sqrt3, lo, hi), pi_sixth);
      return core(lo / hi, 0.0);
    }
    // atan(n/d), n, d ≥ 0, not both 0.
    [[gnu::always_inline]] static double ratio(double n, double d)
    {
      if (n > d)
        return pi_half - reduced(d, n);
      return reduced(n, d);
    }
    [[gnu::always_inline]] static double value(double x)
    {
      const bool   neg{x < 0};
      const double a  {neg ? -x : x};
      double       r;
      if (a > 1.0)
        r = pi_half - reduced(1.0, a);
      else if (a > tan_pi12)
        r = core(fma(-inv_sqrt3, 1.0, a) / fma(inv_sqrt3, a, 1.0), pi_sixth);
      else
        r = core(a, 0.0); // no division
      return neg ? -r : r;
    }
    static double atan(double x, double& bound)
    {
      const double v{value(x)};
      bound = Rel * __builtin_fabs(v) + Abs + tiny;
      return v;
    }

    // atan2: atan(|y|/|x|) by ratio, which takes |y| and |x| as they are (the ½U of a rounded y/x is slack now);
    // x < 0 takes π − r (its constant and one rounding).
    static constexpr double Atan2Rel = up(Rel + unit_roundoff), Atan2Abs = up(Abs + 0.5 * unit_roundoff + pi_err);
    static double atan2(double y, double x, double& bound)
    {
      double v;
      if (x == 0.0)
        v = y > 0.0 ? pi_half : y < 0.0 ? -pi_half : 0.0;
      else
      {
        const double r{ratio(y < 0.0 ? -y : y, x < 0.0 ? -x : x)};
        const double q{x < 0.0 ? pi_double - r : r};
        v = y < 0.0 ? -q : q;
      }
      bound = Atan2Rel * __builtin_fabs(v) + Atan2Abs + tiny;
      return v;
    }
  };

  // asin and acos without a division:
  // on |x| ≤ ½, asin x = x·q(x²) with q the minimax fit (math/detail/minimax.hpp) of N terms,
  // within Err of asin x / x (≥ 1) relatively, Err certified by Sollya.
  // Above ½, asin x = π/2 − 2·asin s with u = (1 − x)/2 ≤ ¼ (1 − x exact by Sterbenz, the halving exact)
  // and s = √u, and asin s = s·q(u): u is s² exactly, so q takes it without a rounded square.
  template <int N>
  inline constexpr poly<N> asin_q = exact_poly(minimax::asin_fit<N>);

  // Relative errors, in units of the value:
  // - |x| ≤ ½ (Lo): q at fl(x²) (Horner's error over q ≥ 1, with the
  //   argument's U), Err, and the product x·q;
  // - w = s·q(u) (W): the root's U, Horner at the exact u, Err, the product;
  // - π/2 − 2w above ½ (Hi): v ≥ π/6 and 2w ≤ π/3 within W of itself, so
  //   2W of v, the fma's rounding, and π/2's constant over π/6.
  // acos: π/2 − asin x on |x| ≤ ½ (v ≥ π/3, |asin x| ≤ π/6: Lo/2, the subtraction, π/2's constant over π/3);
  // 2w above ½ (W: the doubling is exact, and nothing cancels near 1);
  // π − 2w below −½ (v ≥ 2π/3, 2w ≤ π/3: W/2, the fma, π's constant over 2π/3).
  template <int T>
  struct asin_k
  {
    static constexpr int    N     = fit_terms(T, minimax::asin_min, minimax::asin_err);
    static constexpr double Err   = minimax::asin_fit<N>.Err;
    static constexpr double LoRel = up(horner_error(asin_q<N>, 0.25, unit_roundoff).Err + Err + unit_roundoff);
    static constexpr double W     = up(horner_error(asin_q<N>, 0.25, 0).Err + Err + 2 * unit_roundoff);
    static constexpr double HiRel = up(2 * W + unit_roundoff + pi_half_err / 0.5235);
    static constexpr double Rel   = std::max(LoRel, HiRel);
    static constexpr double AcosRel =
      up(std::max({LoRel / 2 + unit_roundoff + pi_half_err / 1.0471, W, W / 2 + unit_roundoff + pi_err / 2.0943}));

    [[gnu::always_inline]] static double q(double z) { return horner(z, minimax::asin_fit<N>.C); }
    // 2·asin s for a = |x| > ½, as w (asin s).
    [[gnu::always_inline]] static double w(double a)
    {
      const double u{(1.0 - a) * 0.5};
      return std::sqrt(u) * q(u);
    }
    [[gnu::always_inline]] static double asin(double x, double& bound)
    {
      const double a{x < 0 ? -x : x};
      const double r{a <= 0.5 ? a * q(a * a) : fma(-2.0, w(a), pi_half)};
      bound = Rel * r + tiny;
      return x < 0 ? -r : r;
    }
    [[gnu::always_inline]] static double acos(double x, double& bound)
    {
      const double a{x < 0 ? -x : x};
      double       v;
      if (a <= 0.5)
      {
        const double r{a * q(a * a)};
        v = pi_half - (x < 0 ? -r : r);
      }
      else
        v = x > 0 ? 2.0 * w(a) : fma(-2.0, w(a), pi_double);
      bound = AcosRel * v + tiny;
      return v;
    }
  };

  // Compositions.

  // e^(y), y = ln a / 3 (or e·ln b): ln's relative error Rel_log and the product's roundings move y by
  // |y|·(Rel_log + 2U), and e^y by that much relatively, on top of Rel_exp.
  // T counts the bits of the result; the log's error is multiplied by |y| (below 2^10), so it gets 10 more.
  // Past T = 52 (outputs past 42 bits, where that would not decide at |y| = 16)
  // y comes from the log's Hi + Lo instead: within |y|·(HlRel + 2^-103) (the low parts' roundings),
  // and e^y sees one more rounding (RelLo).
  template <int T, int LogT = (T + 10 < full_bits ? T + 10 : full_bits)>
  struct pow_k
  {
    using L = log_k<LogT>;
    using E = exp_k<T>;
    static constexpr bool   Hl   = T > 52;
    static constexpr double YRel = Hl ? up(L::HlRel + 0x1p-103) : up(L::Rel + 2 * unit_roundoff);
    static constexpr double ERel = Hl ? E::RelLo : E::Rel;

    // ∛x, x != 0, within rel of it, relatively.
    static double cbrt_rel(double x, double& rel)
    {
      const double a{x < 0 ? -x : x};
      double       y, m;
      if constexpr (Hl)
      {
        double       lo;
        const double h{L::value_hl(a, lo)};
        y = rounded_product(h, third);
        m = E::value(y, fma(h, third, -y) + (h * third_lo + lo * third));
      }
      else
      {
        y = L::value(a) * third;
        m = E::value(y);
      }
      rel = ERel + __builtin_fabs(y) * YRel;
      return x < 0 ? -m : m;
    }
    static double cbrt(double x, double& bound)
    {
      if (x == 0.0)
      {
        bound = 0;
        return 0.0;
      }
      double       rel;
      const double v{cbrt_rel(x, rel)};
      bound = __builtin_fabs(v) * rel + tiny;
      return v;
    }

    // b^e for b > 0, |e·ln b| ≤ 745 (else false).
    static bool pow(double b, double e, double& v, double& bound, double& y)
    {
      double ylo{0};
      if constexpr (Hl)
      {
        double       lo;
        const double h{L::value_hl(b, lo)};
        y   = rounded_product(e, h);
        ylo = fma(e, h, -y) + e * lo;
      }
      else
        y = e * L::value(b);
      if (!(__builtin_fabs(y) <= 745))
        return false;
      v     = Hl ? E::value(y, ylo) : E::value(y);
      bound = v * (ERel + __builtin_fabs(y) * YRel) + tiny;
      return true;
    }

    // Base^x with ln Base as a double-double (Hi, Lo within 2^-104 of it relatively):
    // y = x·ln Base as an exact product plus x·Lo, so e^y sees only the low part's extra rounding and 2^-100·|y|.
    static double pow_ln(double x, double lnHi, double lnLo, double& bound, double& y)
    {
      y = x * lnHi;
      const double ylo{fma(x, lnHi, -y) + x * lnLo};
      const double v  {E::value(y, ylo)};
      bound = v * (E::RelLo + __builtin_fabs(y) * 0x1p-100) + tiny;
      return v;
    }
  };

  // √ (correctly rounded) and √(x² + y²): the squares and their sum within 2U, the root halves that and rounds once
  // more. |x|, |y| ≤ 2^500 keep the squares finite;
  // squares below 2^-1022 lose at most 2^-1074, which moves the root by far less than tiny.
  inline double fp_sqrt(double x) { return std::sqrt(x); }
  inline constexpr double sqrt_rel = up(unit_roundoff), hypot_rel = up(2 * unit_roundoff);
  inline double fp_hypot(double x, double y) { return std::sqrt(fma(x, x, y * y)); }

  // The target of the dd tier's cbrt seed (pow_k::cbrt_rel): its Newton step squares the seed's error.
  inline constexpr int seed_bits = 48;

} // namespace q::math::detail::fp

#endif // !LIBQ_MATH_NO_FP

#endif // LIBQ_MATH_DETAIL_FP_HPP
