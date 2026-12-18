// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_MATH_DETAIL_CORES_HPP
#define LIBQ_MATH_DETAIL_CORES_HPP

#include <q/id/detail/config.hpp>

#include <q/math/detail/adaptive.hpp>

#include <algorithm>
#include <cstddef>
#include <limits>
#include <optional>

// The integer path of the math engine: the exact inputs, the exact-value helpers,
// and one core per function (exact square and cube roots, series in wide fixed point),
// which decides every result and is the only tier at compile time and without an FPU.
// The tiers and the entry points are in math/detail/entry.hpp; the decision step and the driver in
// math/detail/adaptive.hpp.
namespace q::math::detail::engine
{
  // Inputs as exact values, in as few limbs as their grid needs.

  // A grid integer as a double (a notch's p or q, which may pass int64).
  constexpr double grid_double(const grid_int& v) { return static_cast<double>(big_rational{v, big_int{1}}); }

  // A value of In is n/d with d dividing the notch's denominator and |n| < 2^magnitude·d: the bits of either
  // (d's alone for a grid of small values, [1e-25..1e-20]), plus a sign. So values of In are 2^-input_bits apart at least.
  // A continuous grid takes its raw's: the 64-bit rational's, or a wide fraction's.
  template <num_like In>
  inline constexpr int input_bits = []
  {
    if constexpr (fraction_storage<In>)
      return decltype(raw_t<In>::Num)::bits;
    else if constexpr (!notched<In>)
      return 130;
    else
      return std::max(grid_magnitude_bits<In>, 0) + grid_bits(grid_denominator(notch_of<In>)) + 2;
  }();

  template <num_like In>
  inline constexpr std::size_t input_limbs = limbs_for_bits(input_bits<In>);

  // The bits of the values' denominators d alone (d < 2^input_den_bits): the notch's, or the raw's.
  template <num_like In>
  inline constexpr int input_den_bits = []
  {
    if constexpr (fraction_storage<In>)
      return decltype(raw_t<In>::Den)::bits;
    else if constexpr (!notched<In>)
      return 130;
    else
      return grid_bits(grid_denominator(notch_of<In>));
  }();

  template <num_like In>
  constexpr wide_rational<input_limbs<In>> exact_input(const In& x)
  {
    using I = wide_sint<input_limbs<In>>;
    if constexpr (wide_valued<In>)
    {
      const auto v{exact_of(x)};
      return {static_cast<I>(v.Num), static_cast<I>(v.Den)};
    }
    else
    {
      const auto v{exact_of<2>(as_rational(x))};
      return {static_cast<I>(v.Num), static_cast<I>(v.Den)};
    }
  }

  // |x| < 2^in_mag for every value of In.
  template <num_like In>
  inline constexpr int in_mag = std::max(grid_magnitude_bits<In>, 1);

  // Bits of an exact input's numerator or denominator.
  template <std::size_t E>
  inline constexpr int fraction_bits = 64 * static_cast<int>(E);

  // Result magnitude bound: values of Out lie below 2^out_kmax.
  template <num_like Out>
  inline constexpr int out_kmax = mag_bits<Out> + 1;

  // The start precision for Out: its notch's bits plus guard bits.
  template <num_like Out>
  inline constexpr int start_bits = std::max(out_bits<Out> + 8, 16);

  // Exact-value helpers at a compile-time scale S.

  // ⌊√f·2^S⌋ for f ≥ 0 (within 1 unit). Bits bounds the numerator's and denominator's bit widths.
  template <int S, std::size_t K, int Bits, std::size_t E>
  constexpr wide_sint<K> sqrt_exact_q(const wide_rational<E>& f) noexcept
  {
    using I = wide_sint<limbs_for_bits(2 * Bits + 2 * S + 2)>;
    const I n{(I{f.Num} * I{f.Den}) << (2 * S)};
    return static_cast<wide_sint<K>>(isqrt(n) / I{f.Den});
  }

  // log x for x > 0 at scale S: x = m·2^e exactly, m in [0.7, 1.42] rounded to scale S, log x = log m + e·ln 2.
  template <int S, std::size_t K, int Bits, std::size_t E>
  constexpr fixed_approx<K> log_exact(const wide_rational<E>& x) noexcept
  {
    using I = wide_sint<K>;
    constexpr std::size_t KI{limbs_for_bits(2 * Bits + S + 2)};
    int                   e {floor_log2(x)};
    I                     m {to_q_at<K, KI>(x, S - e)};
    if (m > static_cast<I>(sqrt2_q<S>))
    {
      ++e;
      m = to_q_at<K, KI>(x, S - e);
    }
    const fixed_approx<K> l  {log_series<S>(m, 1)};
    const I               ln2{static_cast<I>(ln2_q<S>)};
    return {l.Value + I{e} * ln2, l.Error + static_cast<std::uint64_t>(e < 0 ? -e : e) + 1};
  }

  // An approx moved to scale A ≤ its own, rounding (error shrinks, plus ½).
  template <std::size_t K>
  constexpr fixed_approx<K> rescale(const approx<K>& a, int A) noexcept
  {
    const int sh{a.Scale - A};
    if (sh <= 0) // a bound past 64 bits saturates (never wraps small)
      return {a.Value << (-sh),
              -sh < 64 && a.Error <= (~std::uint64_t{0} >> -sh) ? a.Error << (-sh) : ~std::uint64_t{0}};
    return {round_shift(a.Value, sh), shr_bound(a.Error, sh) + 1};
  }

  // asin u for |u| ≤ 1/2 at scale S: atan(u·(1/√(1−u²))) with 1 − u² ≥ 3/4 in fixed point.
  // The quotient is within dt units (|t| ≤ 0.58):
  // 6 for a u within ½ (1 − u² then within 1.5), 7 for one within 1 (within 2).
  template <int S, std::size_t K>
  constexpr fixed_approx<K> asin_q(const wide_sint<K>& u, std::uint64_t dt) noexcept
  {
    return atan_fixed<S>(mul_q(u, rsqrt_q<S>(one_q<K>(S) - mul_q(u, u, S)), S), dt);
  }

  // The cores: one per function.
  // Each holds its exact inputs and computes the result within its error bound at a precision W (run<W>),
  // plus the exact rational results (exact()), which are the only values a rounding boundary can hold.
  // Each core's comment names the theorem that makes its list complete for rational inputs;
  // every other result is irrational, so the driver decides it at some precision (tests/math_exact).
  template <std::size_t E>
  using maybe_exact = std::optional<wide_rational<E>>;

  // deep_extra (adaptive.hpp's deep step): how close the input's grid lets a result come to a rational point without
  // reaching it. With inputs of b bits (input_bits), x ≠ r are at least 2^-b apart, so where f(r) is rational
  // a result stays about 2^-b off if f has a slope there (atan at 0, log at 1), and 2^-2b at an extremum.
  // (An x on the output's own grid needs nothing: atan x − x = −x³/3 is past 2^-3W.)

  // deep_extra bits (saturating at the driver's deep_limit): ⌈2^Mag · milli / 1000⌉
  // for a result that nears a grid point like 2^(−c·|x|), |x| < 2^Mag.
  constexpr int deep_scaled(int mag, int milli) noexcept
  {
    return mag >= 20 ? deep_limit : static_cast<int>(((std::int64_t{1} << mag) * milli + 999) / 1000);
  }

  // exp x. Exact only at 0 (Lindemann–Weierstrass: e^x is transcendental for a rational x ≠ 0).
  template <std::size_t E, int Mag, int KMax>
  struct exp_core
  {
    wide_rational<E> X;
    // e^−|x| near 0 (1.443·|x| bits), e^x = 1 + x + x²/2 near 1 + x.
    static constexpr int deep_extra = std::max(deep_scaled(Mag, 1443), 2 * fraction_bits<E>);
    constexpr maybe_exact<E> exact() const { return is_zero(X) ? maybe_exact<E>{exact_of<E>(1)} : std::nullopt; }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 8 + KMax};
      using I = fixed_t<S + Mag + 2>; // |x|·log2(e) < 2^(S+Mag+1)
      constexpr std::size_t K{limbs_of<I>};
      return exp_fixed<S>(to_q<S, K>(X), 1, KMax);
    }
  };

  // 2^x = 2^k·e^(f·ln 2), x = k + f. Exact at integers, where run() has no error; 2^(p/q) is irrational for q ∤ p.
  template <std::size_t E, int Mag, int KMax>
  struct exp2_core
  {
    wide_rational<E> X;
    // 2^−|x| near 0 (|x| bits), 2^x near 1 for a small x.
    static constexpr int deep_extra = std::max(deep_scaled(Mag, 1000), 2 * fraction_bits<E>);
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 8 + KMax};
      using I = fixed_t<S + 8>;
      using J = wide_sint<E>;
      constexpr std::size_t K{limbs_of<I>};
      const J               k{rounded_div<round_mode::floor>(X.Num, X.Den)};
      if (J{KMax} < k)
        return approx<K>::beyond(false, KMax);
      if (k < J{-(S + 2)})
        return approx<K>::below(S);
      int                    kk{static_cast<int>(static_cast<std::int64_t>(k))};
      const wide_rational<E> f{X.Num - k * X.Den, X.Den}; // in [0, 1)
      if (is_zero(f))
        return approx<K>{I{1}, -kk, 0};
      const I ln2{static_cast<I>(ln2_q<S>)};
      I       r  {mul_q(to_q<S, K>(f), ln2, S)}; // within 2
      if (r > (ln2 >> 1))
      {
        r -= ln2;
        ++kk;
      }
      const fixed_approx<K> e{exp_series<S>(r, 3)};
      return approx<K>{e.Value, S - kk, e.Error};
    }
  };

  // log x, x > 0. Exact at 1 (Lindemann–Weierstrass).
  template <std::size_t E, int Bits = fraction_bits<E>>
  struct log_core
  {
    wide_rational<E>         X;
    static constexpr int     deep_extra = Bits; // log x ~ x − 1 near 1
    constexpr maybe_exact<E> exact() const { return is_one(X) ? maybe_exact<E>{exact_of<E>(0)} : std::nullopt; }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 8 + std::bit_width(static_cast<unsigned>(Bits))};
      using I = fixed_t<S + std::bit_width(static_cast<unsigned>(Bits)) + 8>;
      constexpr std::size_t K{limbs_of<I>};
      const fixed_approx<K> l{log_exact<S, K, Bits>(X)};
      return approx<K>{l.Value, S, l.Error};
    }
  };

  // The integer k with x = B^k (B = 2 or 10), if any, without reducing x:
  // with the factors 2 (and 5) of n and d stripped, n/d = 2^a·5^c·n'/d' is a power of B
  // exactly when n' = d' and a (= c, for 10) is that power.
  template <std::size_t E>
  constexpr std::optional<std::int64_t> exact_log(const wide_rational<E>& x, int B) noexcept
  {
    using I = wide_sint<E>;
    if (x.Num.negative() || x.Num.is_zero())
      return std::nullopt;
    I                  n{x.Num}, d{x.Den};
    const std::int64_t a{strip_factor(n, 2) - strip_factor(d, 2)};
    if (B == 10 && strip_factor(n, 5) - strip_factor(d, 5) != a)
      return std::nullopt;
    if (!(n == d))
      return std::nullopt;
    return a;
  }

  // log2 x and log10 x: log x / ln B.
  // Exact at the integer powers of B: B is not a perfect power, so B^(p/q) is irrational for q ∤ p.
  template <std::size_t E, int B, int Bits = fraction_bits<E>>
  struct logb_core
  {
    wide_rational<E>     X;
    static constexpr int deep_extra = Bits; // near B^k
    constexpr maybe_exact<E> exact() const
    {
      if (const auto k = exact_log(X, B))
        return exact_of<E>(*k);
      return std::nullopt;
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 10 + std::bit_width(static_cast<unsigned>(Bits))};
      using I = fixed_t<S + std::bit_width(static_cast<unsigned>(Bits)) + 8>;
      constexpr std::size_t K{limbs_of<I>};
      const fixed_approx<K> l{log_exact<S, K, Bits>(X)};
      // log x · (1/ln B): within 1.45·error + 2 (the constant is within 1).
      const I inv{B == 2 ? static_cast<I>(log2e_q<S>) : static_cast<I>(log10e_q<S>)};
      return approx<K>{mul_q(l.Value, inv, S), S, 2 * l.Error + 2 + static_cast<std::uint64_t>(Bits)};
    }
  };

  // Residues of squares mod 64, as a bit set: 12 of the 64.
  inline constexpr std::uint64_t square_mod64 = []
  {
    std::uint64_t m{0};
    for (std::uint64_t i = 0; i < 64; ++i)
      m |= std::uint64_t{1} << (i * i % 64);
    return m;
  }();

  // √x, x ≥ 0: ⌊√x·2^P⌋ exactly.
  // Exact when x is a square of a rational (else irrational, by the rational root theorem).
  // Near: the bits of x's grid, fewer than its fraction's for a sum of two squares (hypot_near).
  template <std::size_t E, int Bits = fraction_bits<E>, int Near = Bits>
  struct sqrt_core
  {
    wide_rational<E> X;
    // Every result onto a notch 1/q is decided. With o = out_bits (2q ≤ 2^o), g a boundary and √x ≠ g,
    // |√x − g| = |x − g²|/(√x + g) ≥ 2^-(Near − 1 + 2o). The cap 4o + 32 reaches that for 2o ≥ Near − 33,
    // and below W0 + deep_extra does.
    static constexpr int deep_extra = std::max(3 * Near / 2 - 24, 0);
    // n/d is the square of a rational exactly when n·d is a perfect square, and then √(n/d) = √(n·d)/d.
    // Most non-squares fail the test mod 64.
    constexpr maybe_exact<E> exact() const
    {
      using J = wide_sint<2 * E>;
      const J m{J{X.Num} * J{X.Den}};
      if (!((square_mod64 >> (m.Word[0] & 63)) & 1))
        return std::nullopt;
      const J s{isqrt(m)};
      if (!(s * s == m))
        return std::nullopt;
      return wide_rational<E>{static_cast<wide_sint<E>>(s), X.Den};
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int P{W + 2};
      using I = fixed_t<Bits + P + 4>;
      constexpr std::size_t K{limbs_of<I>};
      return approx<K>{sqrt_exact_q<P, K, Bits>(X), P, 1};
    }
  };

  // Residues of cubes mod 63, as a bit set: 9 of the 63.
  inline constexpr std::uint64_t cube_mod63 = []
  {
    std::uint64_t m{0};
    for (std::uint64_t i = 0; i < 63; ++i)
      m |= std::uint64_t{1} << (i * i * i % 63);
    return m;
  }();

  // ∛x: ⌊∛(n·d²·2^(3P))⌋/d exactly.
  // Exact when x is a cube of a rational (else irrational, by the rational root theorem).
  template <std::size_t E, int Bits = fraction_bits<E>>
  struct cbrt_core
  {
    wide_rational<E> X;
    // As for √: |∛x − g| ≥ 2^-(Bits + 3o), and every result onto a notch 1/q is decided.
    static constexpr int deep_extra = std::max(3 * Bits - 76, 0);
    // |n|/d is the cube of a rational exactly when |n|·d² is a perfect cube, and then ∛(|n|/d) = ∛(|n|·d²)/d.
    // Most non-cubes fail the test mod 63.
    constexpr maybe_exact<E> exact() const
    {
      using J = wide_sint<3 * E>;
      const J m{J{abs(X).Num} * J{X.Den} * J{X.Den}};
      if (!((cube_mod63 >> static_cast<std::uint64_t>(m % J{63})) & 1))
        return std::nullopt;
      const J c{icbrt(m)};
      if (!(c * c * c == m))
        return std::nullopt;
      const wide_sint<E> r{static_cast<wide_sint<E>>(c)};
      return wide_rational<E>{X.Num.negative() ? -r : r, X.Den};
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int P{W + 2};
      using I = fixed_t<Bits + P + 4>;
      constexpr std::size_t K{limbs_of<I>};
      using J = wide_sint<limbs_for_bits(3 * Bits + 3 * P + 4)>;
      const wide_rational<E> a{abs(X)};
      const J                n{(J{a.Num} * J{a.Den} * J{a.Den}) << (3 * P)};
      const I                y{static_cast<I>(icbrt(n) / J{a.Den})};
      return approx<K>{X.Num.negative() ? -y : y, P, 1};
    }
  };

  // tan = s/c from sin and cos at scale S = W + KMax + 14, each within its Error units, below 2^KMax in magnitude:
  // in integers alone, as a bound in doubles would depend on what the compiler fuses.
  // - Past 2^KMax where |s| − δs > (|c| + δc)·2^KMax; unresolved while c's sign is unknown.
  // - Else the quotient is within (δs + |t|·δc)/|c| units, and 1/|c| ≤ (1 + |t|)·(1 + 2^-20) as s² + c² = 1:
  //   within (1 + δ)·(1 + |t|)² + 2, δ the larger error, 1 + |t| rounded up to 1/256.
  // That bound grows as tan²: past 2^62 units (|tan| past 2^29) the result moves to a coarser scale.
  template <int S, int KMax, std::size_t K>
  constexpr approx<K> tan_quotient(const fixed_approx<K>& sn, const fixed_approx<K>& cs) noexcept
  {
    using I = wide_sint<K>;
    const I as{abs(sn.Value)}, ac{abs(cs.Value)}, es{sn.Error}, ec{cs.Error};
    if (!(ec < ac))
      return approx<K>::unresolved(S);
    if (((ac + ec) << KMax) < as - es)
      return approx<K>::beyond(sn.Value.negative() != cs.Value.negative(), KMax);
    const I   t  {div_q(sn.Value, cs.Value, S)};
    const I   a  {(abs(t) >> (S - 8)) + I{257}};
    const I   err{((a * a * I{std::max(sn.Error, cs.Error) + 1}) >> 16) + I{3}};
    const int sh {std::max(bit_width_of(err) - 62, 0)};
    if (sh == 0)
      return {t, S, err.Word[0]};
    return {round_shift(t, sh), S - sh, (err >> sh).Word[0] + 2}; // both shifts round
  }

  // sin, cos and tan: x = k·π/2 + r, |r| ≤ π/4, then the series and the quadrant.
  // Exact at 0 (Lindemann–Weierstrass); the angles in degrees and turns, exact at Niven's values,
  // are units/math.hpp's.
  enum class trig { sin, cos, tan };

  template <std::size_t E, int Mag, trig Fn, int KMax>
  struct trig_core
  {
    wide_rational<E> X;
    // sin x = x − x³/6 near x, cos x = 1 − x²/2 near 1. The zeros of sin and tan and tan's poles lie at multiples of
    // π/2, which a fraction of b bits comes within about 2^-2b of.
    static constexpr int deep_extra = (Fn == trig::cos ? 2 : 3) * fraction_bits<E>;
    constexpr maybe_exact<E> exact() const
    {
      if (!is_zero(X))
        return std::nullopt;
      return exact_of<E>(Fn == trig::cos ? 1 : 0);
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 10 + (Fn == trig::tan ? KMax + 4 : 0)};
      constexpr int T{S + Mag + 4}; // reduce with Mag more bits
      using I = fixed_t<(Fn == trig::tan ? S + KMax + 4 : S + 2)>; // |sin|, |cos| ≤ 1; |tan| ≤ 2^(KMax+3)
      using R = fixed_t<T + Mag + 8>;
      constexpr std::size_t K{limbs_of<I>};
      const R               xq{to_q<T, limbs_of<R>>(X)};
      const R               hp{static_cast<R>(pi_q<T - 1>)};                                    // π/2 within 1
      const R               k {round_shift(mul_q(xq, static_cast<R>(two_over_pi_q<T>), T), T)}; // round(x·2/π)
      const I               r {static_cast<I>(round_shift(xq - k * hp, T - S))}; // |r| ≤ π/4 + a hair, within 2
      const unsigned        q {static_cast<unsigned>(k.Word[0] & 3u)};
      // sin x and cos x by quadrant: (s, c), (c, −s), (−s, −c), (−c, s).
      // cos is sin one quadrant on.
      auto quad = [&](unsigned p)
      {
        const fixed_approx<K> f{p & 1u ? cos_series<S>(r, 2) : sin_series<S>(r, 2)};
        return p & 2u ? fixed_approx<K>{-f.Value, f.Error} : f;
      };
      if constexpr (Fn != trig::tan)
      {
        const fixed_approx<K> v{quad(Fn == trig::sin ? q : q + 1)};
        return approx<K>{v.Value, S, v.Error};
      }
      else
      {
        return tan_quotient<S, KMax>(quad(q), quad(q + 1));
      }
    }
  };

  // atan x, x a fraction: ±atan(p/q) with p/q = |x| ≤ 1, else ±(π/2 − atan(p/q)) with p/q = 1/|x|.
  // c = j/8 nearest p/q, then atan(p/q) = atan c + atan u with u = (p/q − c)/(1 + c·p/q) = (8p − jq)/(8q + jp),
  // |u| ≤ 1/16 plus a hair: the only division. Exact at 0.
  template <int S, std::size_t K, std::size_t E>
  constexpr fixed_approx<K> atan_exact(const wide_rational<E>& x) noexcept
  {
    using I = wide_sint<K>;
    using J = wide_sint<E + 1>; // 16 times |x|'s terms
    const J               n  {abs(x).Num}, d{x.Den};
    const bool            inv{d < n};
    const J               p  {inv ? d : n}, q{inv ? n : d};
    const int             sh {std::max(bit_width_of(q) - 58, 0)}; // j from the top bits
    const std::uint64_t   ph {static_cast<std::uint64_t>(p >> sh)}, qh{static_cast<std::uint64_t>(q >> sh)};
    const std::uint64_t   j  {(16 * ph + qh) / (2 * qh)}; // round(8p/q), 0 … 8
    const J               jj {static_cast<std::int64_t>(j)};
    const I               u  {to_q<S, K>(wide_rational<E + 1>{(p << 3) - jj * q, (q << 3) + jj * p})}; // within ½
    const fixed_approx<K> a  {atan_series<S>(u, 1)};
    I                     v  {static_cast<I>(atan_eighths<S>[j]) + a.Value}; // within a.Error + 1
    if (inv)
      v = static_cast<I>(pi_q<S - 1>) - v;
    return {x.Num.negative() ? -v : v, a.Error + 2};
  }

  template <std::size_t E, int Near = fraction_bits<E>>
  struct atan_core
  {
    wide_rational<E>         X;
    static constexpr int     deep_extra = Near; // atan x ~ x near 0
    constexpr maybe_exact<E> exact() const { return is_zero(X) ? maybe_exact<E>{X} : std::nullopt; }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 10};
      using I = fixed_t<S + 3>; // |atan| < 2, 1 + t·c ≤ 2
      constexpr std::size_t K{limbs_of<I>};
      const fixed_approx<K> a{atan_exact<S, K>(X)};
      return approx<K>{a.Value, S, a.Error};
    }
  };

  // atan2(y, x) in [−π, π]; 0 for y = 0, x ≥ 0 (and the (0, 0) convention).
  // Every other result is irrational (Lindemann–Weierstrass), ±π and ±π/2 too.
  // Near: bits that bound how near 0 y/x comes: y's denominator's and x's magnitude's (|y/x| ≥ 1/(d_y·|x|)).
  template <std::size_t E, int Near = 2 * fraction_bits<E>>
  struct atan2_core
  {
    wide_rational<E>     Y, X;
    static constexpr int deep_extra = Near; // ~ y/x near 0
    constexpr maybe_exact<E> exact() const
    {
      if (is_zero(Y) && !X.Num.negative())
        return exact_of<E>(0);
      return std::nullopt;
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 10};
      using I = fixed_t<S + 8>;
      constexpr std::size_t K{limbs_of<I>};
      using F = wide_rational<2 * E + 1>;
      const F y{Y}, x{X};
      const I pi_fixed{static_cast<I>(pi_q<S>)};
      if (!(abs(x) < abs(y)))
      {
        const fixed_approx<K> a{atan_exact<S, K>(y / x)};
        if (!x.Num.negative())
          return approx<K>{a.Value, S, a.Error};
        return approx<K>{a.Value + (y.Num.negative() ? -pi_fixed : pi_fixed), S, a.Error + 1};
      }
      const fixed_approx<K> a {atan_exact<S, K>(x / y)};
      const I               hp{static_cast<I>(pi_q<S - 1>)};
      return approx<K>{(y.Num.negative() ? -hp : hp) - a.Value, S, a.Error + 1};
    }
  };

  // asin x (Acos false) or acos x (true), |x| ≤ 1.
  // For |x| ≤ 1/2 asin directly, acos = π/2 − asin x.
  // Past 1/2 the half-angle forms, accurate up to ±1, both from a = asin √((1−|x|)/2):
  // asin = ±(π/2 − 2a); acos = 2a above 0, π − 2a below.
  // asin is exact at 0, acos at 1 (Lindemann–Weierstrass).
  template <std::size_t E, int Bits, bool Acos>
  struct arcsin_core
  {
    wide_rational<E>     X;
    static constexpr int deep_extra = Bits; // asin x ~ x near 0, acos x ~ √(2(1 − x)) near 1
    constexpr maybe_exact<E> exact() const
    {
      if constexpr (Acos)
        return is_one(X) ? maybe_exact<E>{exact_of<E>(0)} : std::nullopt;
      else
        return is_zero(X) ? maybe_exact<E>{X} : std::nullopt;
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 12};
      using I = fixed_t<S + 8>;
      constexpr std::size_t  K{limbs_of<I>};
      const I                hp{static_cast<I>(pi_q<S - 1>)}; // π/2
      const wide_rational<E> half{wide_sint<E>{1}, wide_sint<E>{2}};
      if (!(half < abs(X)))
      {
        const fixed_approx<K> a{asin_q<S>(to_q<S, K>(X), 6)};
        if constexpr (Acos)
          return approx<K>{hp - a.Value, S, a.Error + 1};
        else
          return approx<K>{a.Value, S, a.Error};
      }
      using F = wide_rational<E + 1>;
      const F               y  {(exact_of<E + 1>(1) + F{-abs(X)}) * F{half}}; // (1 − |x|)/2
      const fixed_approx<K> a  {asin_q<S>(sqrt_exact_q<S, K, Bits + 3>(y), 7)};
      const bool            neg{X.Num.negative()};
      if constexpr (Acos)
      {
        if (!neg)
          return approx<K>{a.Value << 1, S, 2 * a.Error};
        return approx<K>{static_cast<I>(pi_q<S>) - (a.Value << 1), S, 2 * a.Error + 1};
      }
      else
      {
        const I v{hp - (a.Value << 1)};
        return approx<K>{neg ? -v : v, S, 2 * a.Error + 1};
      }
    }
  };
  template <std::size_t E, int Bits = fraction_bits<E>>
  using asin_core = arcsin_core<E, Bits, false>;
  template <std::size_t E, int Bits = fraction_bits<E>>
  using acos_core = arcsin_core<E, Bits, true>;

  // sinh, cosh and tanh from e^|x| and e^−|x| at absolute scale A.
  // Exact at 0 (sinh, tanh: 0; cosh: 1); e^x is transcendental elsewhere.
  enum class hyp { sinh, cosh, tanh };

  template <std::size_t E, int Mag, hyp Fn, int KMax>
  struct hyp_core
  {
    wide_rational<E> X;
    // tanh |x| = 1 − 2e^−2|x| near 1 (2.886·|x| bits) and x − x³/3 near x;
    // sinh near x by x³/6, cosh near 1 by x²/2.
    static constexpr int deep_extra = Fn == hyp::tanh ? std::max(deep_scaled(Mag, 2886), 3 * fraction_bits<E>)
                                    : Fn == hyp::sinh ? 3 * fraction_bits<E>
                                                      : 2 * fraction_bits<E>;
    constexpr maybe_exact<E> exact() const
    {
      if (!is_zero(X))
        return std::nullopt;
      return Fn == hyp::cosh ? exact_of<E>(1) : X;
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int A {W + 10};
      constexpr int KM{Fn == hyp::tanh ? 1 : KMax + 1};
      constexpr int S {A + KM + 4};
      using I = fixed_t<S + Mag + 3>; // 2|x|·log2(e) < 2^(S+Mag+2)
      constexpr std::size_t K  {limbs_of<I>};
      const bool            neg{X.Num.negative()};
      const I               ax {to_q<S, K>(abs(X))}; // within ½
      if constexpr (Fn == hyp::tanh)
      {
        // tanh |x| = (1 − g)/(1 + g), g = e^(−2|x|) ≤ 1.
        const fixed_approx<K> g  {rescale(exp_fixed<S>(-(ax << 1), 1, KM), A)};
        const I               one{one_q<K>(A)};
        const I               t  {div_q(one - g.Value, one + g.Value, A)};
        return approx<K>{neg ? -t : t, A, 2 * g.Error + 2};
      }
      else
      {
        // One reduction |x| = k·ln 2 + r: e^r = E + O and e^−r = E − O from the even and odd halves of the series.
        const I k{round_shift(mul_q(ax, static_cast<I>(log2e_q<S>), S), S)};
        if (I{KM} < k) // e^|x| past 2^KM: past Out
          return approx<K>::beyond(Fn == hyp::sinh && neg, KMax);
        const int           kk{static_cast<int>(static_cast<std::int64_t>(k))};
        const I             r {ax - k * static_cast<I>(ln2_q<S>)}; // within ½ + k
        const I             z {mul_unit<S>(r, r)};
        const I             ev{horner<series::cosh, S, false>(z)};
        const I             od{mul_unit<S>(horner<series::sinh, S, false>(z), r)};
        const std::uint64_t e {24 + 2 * (static_cast<std::uint64_t>(kk) + 2)};
        const I             P {round_shift(ev + od, S - kk - A)}; // e^|x| at scale A
        const I             M {round_shift(ev - od, S + kk - A)}; // e^−|x| at scale A
        const std::uint64_t ep{shr_bound(e, S - kk - A) + 1}, em{shr_bound(e, S + kk - A) + 1};
        if constexpr (Fn == hyp::cosh)
          return approx<K>{(P + M) >> 1, A, (ep + em) / 2 + 1};
        else
        {
          const I sv{(P - M) >> 1};
          return approx<K>{neg ? -sv : sv, A, (ep + em) / 2 + 1};
        }
      }
    }
  };

  // asinh x = ±log(|x| + √(x²+1)); acosh x = log(x + √((x−1)(x+1))), x ≥ 1;
  // atanh x = ±½·log((1+|x|)/(1−|x|)), |x| < 1.
  // Exact at 0 (acosh: 1): each is a log of an algebraic number ≠ 1 elsewhere (Lindemann–Weierstrass).
  enum class ahyp { asinh, acosh, atanh };

  // Bits: the input's (input_bits); Deep: its denominator's (input_den_bits), which bound how near 0 a result comes.
  template <std::size_t E, int Mag, ahyp Fn, int Bits = fraction_bits<E>, int Deep = Bits>
  struct ahyp_core
  {
    wide_rational<E>     X;
    static constexpr int deep_extra = Deep; // ~ x near 0, acosh x ~ √(2(x − 1)) near 1
    constexpr maybe_exact<E> exact() const
    {
      if (Fn == ahyp::acosh)
        return is_one(X) ? maybe_exact<E>{exact_of<E>(0)} : std::nullopt;
      return is_zero(X) ? maybe_exact<E>{X} : std::nullopt;
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 12 + std::bit_width(static_cast<unsigned>(2 * Bits + Mag))};
      // asinh forms x² + 1 in the word: twice the magnitude bits.
      using I = fixed_t<S + (Fn == ahyp::asinh ? 2 * Mag : Mag) + 8>;
      constexpr std::size_t K{limbs_of<I>};
      using F = wide_rational<2 * E + 1>;
      const bool neg{X.Num.negative()};
      const F    a  {abs(F{X})};
      if constexpr (Fn == ahyp::atanh)
      {
        // (1 + |x|)/(1 − |x|) = (d + |n|)/(d − |n|), d − |n| > 0.
        const F               q{a.Num + a.Den, a.Den - a.Num};
        const fixed_approx<K> l{log_exact<S, K, 2 * Bits + 2>(q)};
        return approx<K>{neg ? -(l.Value >> 1) : (l.Value >> 1), S, l.Error / 2 + 1};
      }
      else if constexpr (Fn == ahyp::asinh)
      {
        // c = x² + 1 = m·4^h, m in [1, 4): √c = √m·2^h with √m = m·(1/√m);
        // log of v/2^h = (|x| + √c)/2^h, plus h·ln 2.
        const I               aq{to_q<S, K>(a)};                  // within ½
        const I               c {mul_q(aq, aq, S) + one_q<K>(S)}; // within |x| + 1
        const int             h {(bit_width_of(c) - 1 - S) / 2};
        const I               m {c >> (2 * h)};                           // within 3
        const I               v {(aq >> h) + mul_q(m, rsqrt_q<S>(m), S)}; // in [1, 3), within 30
        const fixed_approx<K> l {log_fixed<S>(v, 30)};
        const I               lv{l.Value + I{h} * static_cast<I>(ln2_q<S>)};
        return approx<K>{neg ? -lv : lv, S, l.Error + static_cast<std::uint64_t>(h) + 1};
      }
      else
      {
        const F               r{(a.Num - a.Den) * (a.Num + a.Den), a.Den * a.Den}; // x² − 1 = (n − d)(n + d)/d²
        const I               v{to_q<S, K>(a) + sqrt_exact_q<S, K, 2 * Bits + 2>(r)}; // ≥ 1, within 2
        const fixed_approx<K> l{log_fixed<S>(v, 2)};
        return approx<K>{l.Value, S, l.Error};
      }
    }
  };

  // b^e for b > 0: e^(e·log b).
  // Exact for e = 0, b = 1, and e = p/q when b's numerator and denominator are perfect q-th powers
  // (4^0.5 = 2, 2.25^1.5 = 3.375) and the power fits PL limbs:
  // such a result can sit on a rounding boundary, where no approximation decides.
  // PL is sized from Out: a larger exact power lies past Out's range or off its notch,
  // where the policy takes it as any value. At least pow_limbs (2048 bits).
  inline constexpr std::size_t pow_limbs = 32;
  template <num_like Out, int KMax>
  inline constexpr std::size_t pow_exact_limbs =
    std::max(pow_limbs, limbs_for_bits(KMax + 2 * bit_width_of(den_bound(grid_of<Out>)) + 16));

  // The q-th root of n ≥ 0 when n is a perfect q-th power: bit by bit, the largest r with r^q ≤ n, then r^q == n.
  template <class P>
  constexpr std::optional<P> exact_root(const P& n, int q) noexcept
  {
    if (q == 1 || n.is_zero() || n == P{1})
      return n;
    auto at_most = [&](const P& c) // c^q ≤ n, stopping once past n
    {
      P p{1};
      for (int j = 0; j < q; ++j)
        if (n < (p = p * c))
          return false;
      return true;
    };
    P r{0};
    for (int i = (bit_width_of(n) + q - 1) / q; i-- > 0;)
      if (const P c{r + (P{1} << i)}; at_most(c))
        r = c;
    const P p{pow_by_squaring(r, static_cast<unsigned>(q))};
    return p == n ? std::optional<P>{r} : std::nullopt;
  }

  // b^(p/q), q > 0 and p/q reduced, is rational exactly when b's numerator and denominator are perfect q-th powers
  // (the rational root theorem).
  // A part past 1 that is a q-th power has at least q bits, so q is bounded by the parts' widths;
  // the roots run as wide as b, the power in PL limbs.
  template <std::size_t PL, std::size_t EB, std::size_t EE>
  constexpr std::optional<wide_rational<PL>> exact_pow(const wide_rational<EB>& b, const wide_rational<EE>& e) noexcept
  {
    using P = wide_sint<PL>;
    using Q = wide_sint<std::max(PL, EB + 1)>;
    if (is_zero(e) || is_one(b))
      return wide_rational<PL>{P{1}, P{1}};
    const wide_rational<EE> re{reduced(e)}; // p/q, q > 0
    const wide_rational<EB> r {reduced(b)};
    if (bit_width_of(re.Den) > 31
        || std::max(bit_width_of(r.Num), bit_width_of(r.Den)) < static_cast<std::int64_t>(re.Den))
      return std::nullopt;
    const int  q {static_cast<int>(static_cast<std::int64_t>(re.Den))};
    const auto k {re.Num};
    const auto ak{abs(k)};
    // b^(1/q) first: both parts perfect q-th powers, else irrational.
    const auto rn{exact_root(Q{r.Num}, q)}, rd{exact_root(Q{r.Den}, q)};
    if (!rn || !rd)
      return std::nullopt;
    const int bits{bit_width_of(*rn) + bit_width_of(*rd)};
    if (bit_width_of(ak) > 31 || static_cast<std::int64_t>(ak) * bits > 64 * static_cast<std::int64_t>(PL) - 8)
      return std::nullopt;
    const unsigned power{static_cast<unsigned>(static_cast<std::int64_t>(ak))};
    const P        n{pow_by_squaring(static_cast<P>(*rn), power)}, d{pow_by_squaring(static_cast<P>(*rd), power)};
    return k.negative() ? inverse(wide_rational<PL>{n, d}) : wide_rational<PL>{n, d};
  }

  // A pow_base base: a builtin integer (an __int128 too), or a grid integer of any size.
  template <auto Base>
  inline constexpr int base_bits = []
  {
    if constexpr (std::integral<decltype(Base)>)
      return bit_width_of(grid_int{Base});
    else
      return bit_width_of(grid_numerator(Base));
  }();
  template <auto Base>
  inline constexpr std::size_t base_limbs = std::max<std::size_t>(2, limbs_for_bits(base_bits<Base> + 1));
  template <auto Base>
  constexpr wide_rational<base_limbs<Base>> exact_base()
  {
    return exact_of<base_limbs<Base>>(Base);
  }

  // ConstBase, when nonzero, is the base known at compile time (pow_base): its log is then a constant of each
  // precision.
  template <std::size_t EB,
            std::size_t EE,
            int         MagE,
            int         KMax,
            int         BitsB     = fraction_bits<EB>,
            int         BitsE     = fraction_bits<EE>,
            auto        ConstBase = 0,
            std::size_t PL        = pow_limbs>
  struct pow_core
  {
    wide_rational<EB> B;
    wide_rational<EE> Exp;
    // Near an exact power: b^e = 1 + e·ln b near e = 0, and either argument next to one that is exact.
    static constexpr int deep_extra = BitsE + (ConstBase != 0 ? 0 : BitsB);
    constexpr std::optional<wide_rational<PL>> exact() const { return exact_pow<PL>(B, Exp); }
    template <int W>
    constexpr auto run() const
    {
      // log b at MagE more bits, so e·log b (|e| < 2^MagE) is within 2 units at scale S.
      constexpr int S {W + 12 + KMax};
      constexpr int SL{S + MagE + std::bit_width(static_cast<unsigned>(BitsB))};
      using I = fixed_t<SL + MagE + std::bit_width(static_cast<unsigned>(BitsB)) + BitsE + 8>;
      constexpr std::size_t K{limbs_of<I>};
      const fixed_approx<K> l = [&]
      {
        if constexpr (ConstBase != 0)
        {
          constexpr fixed_approx<K> c{log_exact<SL, K, BitsB>(wide_rational<EB>{exact_base<ConstBase>()})};
          return c;
        }
        else
          return log_exact<SL, K, BitsB>(B);
      }();
      const I             prod{mul_q(l.Value, static_cast<I>(Exp.Num), 0)};
      const I             q   {bit_width_of(Exp.Den) <= 64 ? div_small(prod, static_cast<std::uint64_t>(Exp.Den))
                                                           : prod / static_cast<I>(Exp.Den)};
      const I             t   {round_shift(q, SL - S)};
      const std::uint64_t dt  {(l.Error >> (SL - S - MagE)) + 2};
      return exp_fixed<S>(t, dt, KMax);
    }
  };

  // Auto output grids.
  // An endpoint of a deduced output is a core's result at an endpoint of the input,
  // rounded outward to the input's notch: down for a lower end, up for an upper end.
  // The rounding runs on the core's error interval, so the bound always covers the true value;
  // one escalation makes it tight except within 2^-2W of a lattice point.
  template <grid_number Notch>
  inline constexpr std::size_t notch_limbs =
    limbs_for_bits(grid_bits(grid_numerator(Notch)) + grid_bits(grid_denominator(Notch)) + 2);

  // k·Notch as a grid number.
  template <grid_number Notch, std::size_t K>
  constexpr grid_number lattice_point(const wide_sint<K>& k)
  {
    return grid_number{big_int{k}} * Notch;
  }

  // ⌊v/Notch⌋ (Up false) or ⌈v/Notch⌉ (Up true) for v = n/d, d > 0.
  template <grid_number Notch, bool Up, std::size_t K>
  constexpr wide_sint<K + notch_limbs<Notch>> lattice_index(const wide_sint<K>& n, const wide_sint<K>& d)
  {
    using J = wide_sint<K + notch_limbs<Notch>>;
    const J p{static_cast<J>(grid_numerator(Notch))}, q{static_cast<J>(grid_denominator(Notch))};
    return rounded_div<Up ? round_mode::ceil : round_mode::floor>(J{n} * q, J{d} * p);
  }

  template <grid_number Notch, bool Up, int W, int Cap, typename Core>
  constexpr grid_number lattice_bound_from(const Core& core)
  {
    const auto            a{core.template run<W>()};
    constexpr std::size_t K{limbs_of<decltype(a.Value)> + 1};
    using I = wide_sint<K>;
    const I y{a.Value}, e{a.Error};
    // ⌊v/Notch⌋ of v = y/2^Scale through a shift: a tiny value (exp(−58) ≈ 2^−84) has a 2^Scale past I,
    // and a nested floor (ceil) by positive divisors is the floor (ceil) of the whole quotient.
    auto at = [&](const I& v)
    {
      if (a.Scale < 0)
        return lattice_index<Notch, Up>(v << (-a.Scale), I{1});
      const auto j{lattice_index<Notch, Up>(v, I{1})};
      return Up ? -(-j >> a.Scale) : j >> a.Scale;
    };
    const auto lo{at(y - e)}, hi{at(y + e)};
    if constexpr (2 * W <= Cap)
      if (!(lo == hi))
        return lattice_bound_from<Notch, Up, 2 * W, Cap>(core);
    return lattice_point<Notch>(Up ? hi : lo);
  }

  template <grid_number Notch, bool Up, typename Core>
  constexpr grid_number lattice_bound(const Core& core)
  {
    if constexpr (requires { core.exact(); })
      if (const auto v = core.exact())
      {
        return lattice_point<Notch>(lattice_index<Notch, Up>(v->Num, v->Den));
      }
    constexpr int W0{static_cast<int>(64 * notch_limbs<Notch>) + 16};
    return lattice_bound_from<Notch, Up, W0, 2 * W0>(core);
  }

  // An In endpoint as an exact input.
  template <num_like In>
  constexpr wide_rational<input_limbs<In>> grid_input(const grid_number& r)
  {
    return exact_of<input_limbs<In>>(r);
  }

  // ⌈|r|⌉ as an int (deduction bounds), saturated at int64: a grid reaching 2^63 must fail every range gate,
  // not wrap past them.
  consteval std::int64_t ceil_abs(const grid_number& r)
  {
    const grid_int         n{grid_numerator(r)}, d{grid_denominator(r)};
    const grid_int         a{abs(n)};
    const grid_int         c{(a + d - grid_int{1}) / d};
    constexpr std::int64_t M{std::numeric_limits<std::int64_t>::max()};
    return grid_int{M} < c ? M : static_cast<std::int64_t>(c);
  }

  template <num_like In>
  inline constexpr std::int64_t max_abs_int = ceil_abs(abs_bound<In>);

  // Policy of a deduced output: the input's (no cursor), rounding to nearest unless the input names a mode.
  template <num_like In>
  inline constexpr policy_flag result_policy = with_default_rounding(q::detail::value_policy<In>);

  // A deduced output on notch N.
  template <num_like In, grid_number N, grid_number Lo, grid_number Hi>
  using result_grid_t = id<key{grid{{Lo, Hi}, N}, result_policy<In>}>;

  // The bound of Core's result at In's lower or upper end, on notch N.
  template <num_like In, grid_number N, typename Core, bool AtUpper, bool Up>
  inline constexpr grid_number bound_at =
    lattice_bound<N, Up>(Core{grid_input<In>(AtUpper ? upper_of<In> : lower_of<In>)});

  template <num_like In, grid_number N, typename Core>
  using increasing_t = result_grid_t<In, N, bound_at<In, N, Core, false, false>, bound_at<In, N, Core, true, true>>;
  template <num_like In, grid_number N, typename Core>
  using decreasing_t = result_grid_t<In, N, bound_at<In, N, Core, true, false>, bound_at<In, N, Core, false, true>>;

  // Bits of the larger of |b| and 1/|b| over In (b > 0), for pow's growth.
  template <num_like In>
  inline constexpr int log2_span = []
  {
    const std::int64_t m{std::max(ceil_abs(upper_of<In>), ceil_abs(grid_number{1} / lower_of<In>))};
    return std::bit_width(static_cast<std::uint64_t>(m)) + 1;
  }();

  // The inputs over which a deduced output exists (entry.hpp's range_bounded):
  // |x| ≤ 4096 for exp, exp2, sinh and cosh; b > 0 and |e|·log2_span(b) ≤ 2^16 for pow;
  // |x|·bit_width(Base) below 2^31 for pow_base.
  template <num_like In>
  inline constexpr bool exp_bounded = max_abs_int<In> <= 4096;
  template <num_like InB, num_like InE>
  inline constexpr bool pow_bounded = []
  {
    if constexpr (!(lower_of<InB> > 0))
      return false;
    else
      return max_abs_int<InE> * log2_span<InB> <= (1 << 16);
  }();
  template <auto Base, num_like In>
  inline constexpr bool pow_base_bounded = max_abs_int<In> <= (std::numeric_limits<int>::max() - 2) / base_bits<Base>;

  // Growth bounds for the deduction: |result| < 2^kmax over In.
  template <num_like In>
  inline constexpr int exp_kmax = []
  {
    static_assert(exp_bounded<In>,
                  "q::math: the deduced output of exp, exp2, sinh and cosh needs |x| <= 4096 - "
                  "name the output: f<C>(x)");
    return static_cast<int>(max_abs_int<In> * 3 / 2) + 2;
  }();
  template <num_like InB, num_like InE>
  inline constexpr int pow_kmax = []
  {
    static_assert(pow_bounded<InB, InE>,
                  "q::math::pow: the deduced output would pass 2^65536 - name the output: "
                  "pow<C>(b, e)");
    return static_cast<int>(max_abs_int<InE>) * log2_span<InB> + 2;
  }();

  // The magnitude bound of a growing core onto Out: 2^out_kmax,
  // past which the core returns a stand-in that every policy but wrap treats alike.
  // A wrap Out folds the true value back, so the bound must cover the result over the whole input:
  // Grow::bits, read only then (it may not exist for inputs that other outputs take, such as a base reaching 0).
  template <num_like Out, typename Grow>
  inline constexpr int grow_kmax = []
  {
    if constexpr (has_flag(policy_of<Out>, wrap))
      return std::max(Grow::bits, out_kmax<Out>);
    else
      return out_kmax<Out>;
  }();
  template <num_like In>
  struct exp_grow
  {
    static constexpr int bits = exp_kmax<In>;
  };
  template <num_like InB, num_like InE>
  struct pow_grow
  {
    // A base reaching 0 grows only through a negative exponent.
    static_assert(lower_of<InB> > 0 || !(lower_of<InE> < 0),
                  "q::math::pow: a wrap output needs the whole result, which has no bound for a "
                  "base reaching 0 and a negative exponent");
    static constexpr int bits = []
    {
      if constexpr (lower_of<InB> > 0)
        return pow_kmax<InB, InE>;
      else
      {
        constexpr int b{std::bit_width(static_cast<std::uint64_t>(ceil_abs(upper_of<InB>))) + 1};
        static_assert(max_abs_int<InE> * b <= 1 << 16,
                      "q::math::pow: a wrap output needs the whole result, which would pass "
                      "2^65536");
        return static_cast<int>(max_abs_int<InE>) * b + 2;
      }
    }();
  };
  template <num_like In, auto Base>
  struct pow_base_grow
  {
    static_assert(max_abs_int<In> * base_bits<Base> <= 1 << 16,
                  "q::math::pow_base: a wrap output needs the whole result, which would pass "
                  "2^65536");
    static constexpr int bits = static_cast<int>(max_abs_int<In>) * base_bits<Base> + 2;
  };
  template <num_like Out, num_like In>
  inline constexpr int exp_out_kmax = grow_kmax<Out, exp_grow<In>>;
  template <num_like Out, num_like InB, num_like InE>
  inline constexpr int pow_out_kmax = grow_kmax<Out, pow_grow<InB, InE>>;
  template <num_like Out, num_like In, auto Base>
  inline constexpr int pow_base_out_kmax = grow_kmax<Out, pow_base_grow<In, Base>>;

  // Bits of x² + y² as one fraction: each square doubles its input's bits,
  // and the sum over two denominators adds them.
  template <num_like InX, num_like InY>
  inline constexpr int hypot_bits = 2 * (input_bits<InX> + input_bits<InY>) + 2;

  // gcd of two value units (0 when either is continuous), for two-input outputs:
  // the notches, or finer where a lattice does not pass through 0. Every value of both inputs is a multiple of it.
  template <num_like A, num_like B>
  inline constexpr grid_number gcd_notch =
    !notched<A> || !notched<B> ? grid_number{0} : gcd(grid_of<A>.value_unit(), grid_of<B>.value_unit());

  // The bits of the grid that x² + y² lies on: the square of the inputs' common notch, where they have one.
  template <num_like InX, num_like InY>
  inline constexpr int hypot_near = []
  {
    if constexpr (gcd_notch<InX, InY> == 0)
      return hypot_bits<InX, InY>;
    else
      return 2 * (std::max({grid_magnitude_bits<InX>, grid_magnitude_bits<InY>, 0})
                  + grid_bits(grid_denominator(gcd_notch<InX, InY>))) + 3;
  }();
} // namespace q::math::detail::engine

#endif // LIBQ_MATH_DETAIL_CORES_HPP
