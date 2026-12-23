// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_MATH_CONSTANTS_HPP
#define LIBQ_MATH_CONSTANTS_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>
#include <q/id/compare.hpp>
#include <q/math/detail/cores.hpp>

#include <algorithm>
#include <bit>
#include <compare>

// Mathematical constants, computed while compiling to the precision each use needs:
//   Out o = math::pi;           correctly rounded onto Out, by Out's rounding
//   x * math::pi, x + math::e   the constant as its simplest fraction within 2^-32 of x's resolution (x's notch, or
//                               1/MaxDenominator): 64-bit grid numbers for a coarse x, a precise point for a fine one
//   x < math::pi                exact
//   math::pi.within<1e-40_g>    the simplest fraction within 10^-40
// Each value comes from the engine's series (math/detail/adaptive.hpp) at as many bits as asked, within one unit:
// γ by Brent–McMillan, Catalan's G and ζ(3) by binomial series.
namespace q::math
{
  namespace detail
  {
    enum class constant_id : unsigned char
    {
      pi,
      two_pi,
      half_pi,
      inv_pi,
      inv_sqrtpi,
      e,
      log2e,
      log10e,
      ln2,
      ln10,
      sqrt2,
      sqrt3,
      inv_sqrt2,
      inv_sqrt3,
      phi,
      egamma,
      catalan,
      zeta3
    };

    namespace constants
    {
      using namespace ::q::detail;
      using namespace ::q::math::detail::engine;

      // v·q for a small q (a series' recurrence), exact.
      template <std::size_t K>
      constexpr wide_sint<K> mul_small(const wide_sint<K>& v, std::uint64_t q) noexcept
      {
        const bool   neg{v.negative()};
        wide_uint<K> m{neg ? -v : v};
        limb::mul_1(m.Word, m.Word, K, q);
        const wide_sint<K> r{m};
        return neg ? -r : r;
      }

      // ⌊√(a·2^2G)⌋: √a at scale G, within one unit.
      template <int G>
      constexpr fixed_t<G + 8> sqrt_of(std::uint64_t a) noexcept
      {
        using T = fixed_t<2 * G + 8>;
        return static_cast<fixed_t<G + 8>>(isqrt(T{a} << (2 * G)));
      }

      // e = Σ 1/k!: each truncation within one unit.
      template <int G>
      constexpr fixed_t<G + 8> e_series() noexcept
      {
        using I = fixed_t<G + 8>;
        I t{one_q<limbs_of<I>>(G)}, s{0};
        for (std::uint64_t k = 1; !t.is_zero(); ++k)
        {
          s = s + t;
          t = div_small(t, k);
        }
        return s;
      }

      // γ by Brent–McMillan: with n = 2^m, B_k = (n^k/k!)² and A_k = (A_{k−1}·n²/k + B_k)/k from A_0 = −ln n,
      // γ = ΣA/ΣB within π·e^-4n < 2^-(G+8). The terms reach e^2n, so the words carry 3n bits more.
      template <int G>
      constexpr fixed_t<G + 8> egamma_series() noexcept
      {
        constexpr int           m {std::bit_width(static_cast<unsigned>((G + 8) / 5 + 1))};
        constexpr std::uint64_t n2{std::uint64_t{1} << (2 * m)};
        using J = fixed_t<G + 3 * (1 << m) + 24>;
        J b{one_q<limbs_of<J>>(G)};
        J a{-mul_small(static_cast<J>(ln2_q<G>), static_cast<std::uint64_t>(m))};
        J u{a}, v{b};
        for (std::uint64_t k = 1; !(a.is_zero() && b.is_zero()); ++k)
        {
          b = div_small(div_small(mul_small(b, n2), k), k);
          a = div_small(div_small(mul_small(a, n2), k) + b, k);
          u = u + a;
          v = v + b;
        }
        using D = fixed_t<2 * G + 3 * (1 << m) + 40>;
        return static_cast<fixed_t<G + 8>>((D{u} << G) / D{v});
      }

      // 1/C(2j+2, j+1) = 1/C(2j, j) · (j+1)/(2(2j+1)): the binomial series' terms.
      // Catalan's G = π/8·ln(2+√3) + 3/8·Σ 1/((2j+1)²·C(2j, j)),
      // with ln(2+√3) = 2·atanh(1/√3) = (2/√3)·Σ 3^-k/(2k+1).
      template <int G>
      constexpr fixed_t<G + 8> catalan_series() noexcept
      {
        using I = fixed_t<G + 8>;
        const I one{one_q<limbs_of<I>>(G)};
        I       s1{0}, t{one};
        for (std::uint64_t k = 0; !t.is_zero(); ++k, t = div_small(t, 3))
          s1 = s1 + div_small(t, 2 * k + 1);
        const I inv_sqrt3{static_cast<I>(isqrt((fixed_t<2 * G + 8>{1} << (2 * G)) / fixed_t<2 * G + 8>{3}))};
        const I log_term {mul_q(s1 << 1, inv_sqrt3, G)};
        I       s2{0}, w{one};
        for (std::uint64_t j = 0; !w.is_zero(); ++j)
        {
          s2 = s2 + div_small(div_small(w, 2 * j + 1), 2 * j + 1);
          w  = div_small(mul_small(w, j + 1), 2 * (2 * j + 1));
        }
        return (mul_q(static_cast<I>(pi_q<G>), log_term, G) + mul_small(s2, 3)) >> 3;
      }

      // ζ(3) = 5/2·Σ_{k≥1} (−1)^(k−1)/(k³·C(2k, k)).
      template <int G>
      constexpr fixed_t<G + 8> zeta3_series() noexcept
      {
        using I = fixed_t<G + 8>;
        I s{0}, w{one_q<limbs_of<I>>(G)};
        for (std::uint64_t k = 1;; ++k)
        {
          w = div_small(mul_small(w, k), 2 * (2 * k - 1));
          if (w.is_zero())
            break;
          const I t{div_small(div_small(div_small(w, k), k), k)};
          s = k % 2 != 0 ? s + t : s - t;
        }
        return mul_small(s, 5) >> 1;
      }

      // c·2^W within one unit: computed at G = W + 32 within 2^20 units, then rounded to W.
      template <constant_id Id, int W>
      inline constexpr fixed_t<W + 8> constant_q = []
      {
        constexpr int G{W + 32};
        using I = fixed_t<G + 8>;
        using T = fixed_t<2 * G + 8>;
        I v;
        if constexpr (Id == constant_id::pi)
          v = static_cast<I>(pi_q<G>);
        else if constexpr (Id == constant_id::two_pi)
          v = static_cast<I>(pi_q<G>) << 1;
        else if constexpr (Id == constant_id::half_pi)
          v = static_cast<I>(pi_q<G>) >> 1;
        else if constexpr (Id == constant_id::inv_pi)
          v = static_cast<I>(inverse_q<G>(pi_q<G + 16>));
        else if constexpr (Id == constant_id::inv_sqrtpi)
          v = static_cast<I>(isqrt(static_cast<T>(inverse_q<2 * G>(pi_q<2 * G + 16>))));
        else if constexpr (Id == constant_id::e)
          v = e_series<G>();
        else if constexpr (Id == constant_id::log2e)
          v = static_cast<I>(log2e_q<G>);
        else if constexpr (Id == constant_id::log10e)
          v = static_cast<I>(log10e_q<G>);
        else if constexpr (Id == constant_id::ln2)
          v = static_cast<I>(ln2_q<G>);
        else if constexpr (Id == constant_id::ln10)
          v = static_cast<I>(ln10_q<G>);
        else if constexpr (Id == constant_id::sqrt2)
          v = sqrt_of<G>(2);
        else if constexpr (Id == constant_id::sqrt3)
          v = sqrt_of<G>(3);
        else if constexpr (Id == constant_id::inv_sqrt2)
          v = sqrt_of<G>(2) >> 1;
        else if constexpr (Id == constant_id::inv_sqrt3)
          v = static_cast<I>(isqrt((T{1} << (2 * G)) / T{3}));
        else if constexpr (Id == constant_id::phi)
          v = (one_q<limbs_of<I>>(G) + sqrt_of<G>(5)) >> 1;
        else if constexpr (Id == constant_id::egamma)
          v = egamma_series<G>();
        else if constexpr (Id == constant_id::catalan)
          v = catalan_series<G>();
        else
          v = zeta3_series<G>();
        return static_cast<fixed_t<W + 8>>(round_shift(v, G - W));
      }();

      // The constant as an engine core, so that the driver escalates until Out's rounding is decided.
      template <constant_id Id>
      struct constant_core
      {
        template <int W>
        constexpr approx<limbs_of<fixed_t<W + 8>>> run() const noexcept
        {
          return {constant_q<Id, W>, W, 1};
        }
      };

      // The constant correctly rounded onto Out, at compile time.
      template <class Out, constant_id Id>
      inline constexpr Out rounded = []
      {
        static_assert(has_flag(policy_of<Out>, ::q::detail::snap),
                      "q::math: a constant is irrational - store it into a grid with a rounding mode "
                      "(round_half_away, round_floor, ...)");
        return evaluate<Out, start_bits<Out>>(constant_core<Id>{});
      }();

      consteval grid_number pow2(int k)
      {
        return k >= 0 ? grid_number{big_int{1} << k} : grid_number{1} / grid_number{big_int{1} << -k};
      }

      // The continued fraction of Num/Den, one convergent H/Q per step (step() while Den is not zero).
      template <typename W>
      struct continued_fraction
      {
        W Num, Den, H{1}, Hp{0}, Q{0}, Qp{1}; // the convergent H/Q and the one before it, Hp/Qp

        constexpr void step()
        {
          const auto [a, r] = W::divmod(Num, Den);
          const W h{a * H + Hp}, q{a * Q + Qp};
          Num = Den;
          Den = r;
          Hp  = H;
          H   = h;
          Qp  = Q;
          Q   = q;
        }
      };

      // The first convergent p/q of the constant (of its reciprocal when Inverse) within Eps of it. The constant lies
      // within E/2^B of V/2^B, with B twice Eps's bits and 64 more, so V/2^B has a convergent that close.
      template <constant_id Id, grid_number Eps, bool Inverse = false>
      consteval grid_number convergent_within()
      {
        static_assert(Eps > 0);
        constexpr int k {std::max(bit_width_of(grid_denominator(Eps)) - bit_width_of(grid_numerator(Eps)) + 2, 1)};
        constexpr int B {2 * k + 64};
        constexpr int NB{bit_width_of(grid_numerator(Eps)) + bit_width_of(grid_denominator(Eps))};
        using W = fixed_t<3 * B + NB + 72>;
        const W D{W{1} << B};
        W       V{static_cast<W>(constant_q<Id, B>)}, E{1};
        if constexpr (Inverse) // 1/c within 16 units: c ≥ 1/4 for every constant
        {
          V = (W{1} << (2 * B)) / V;
          E = W{16};
        }
        const W               en{static_cast<W>(grid_numerator(Eps))}, ed{static_cast<W>(grid_denominator(Eps))};
        continued_fraction<W> cf{V, D};
        for (;;) // the last convergent is V/D itself
        {
          cf.step();
          W diff{V * cf.Q - cf.H * D}; // |V/D − h/q| + E/D ≤ Eps, times q·D·ed
          if (diff.negative())
            diff = -diff;
          if (!(en * cf.Q * D < ed * (diff + E * cf.Q)))
            return grid_number{big_int{cf.H}, big_int{cf.Q}};
        }
      }

      // The resolution of X's values: its notch, 1/MaxDenominator on a continuous grid, 2^-32 of its value for a point.
      template <num_like X>
      consteval grid_number resolution_of()
      {
        if (lower_of<X> == upper_of<X>)
        {
          const grid_number v{abs(lower_of<X>)};
          return (v == 0 ? grid_number{1} : v) * pow2(-32);
        }
        if (notch_of<X> != 0)
          return notch_of<X>;
        return grid_number{1} / grid_number{den_bound(grid_of<X>)};
      }
      template <num_like X>
      consteval grid_number magnitude_of()
      {
        return abs_bound<X> == 0 ? grid_number{1} : abs_bound<X>;
      }
      // The points for x op c: within 2^-32 of x's resolution, and for a product scaled by |x|'s largest value.
      template <constant_id Id, num_like X>
      inline constexpr grid_number sum_point = convergent_within<Id, resolution_of<X>() * pow2(-32)>();
      template <constant_id Id, num_like X>
      inline constexpr grid_number product_point =
        convergent_within<Id, resolution_of<X>() * pow2(-32) / magnitude_of<X>()>();
      template <constant_id Id, num_like X>
      inline constexpr grid_number quotient_point =
        convergent_within<Id, resolution_of<X>() * pow2(-32) / magnitude_of<X>(), true>();
      // c / x: the constant within 2^-64.
      template <constant_id Id>
      inline constexpr grid_number dividend_point = convergent_within<Id, pow2(-64)>();

      // The least distance from c to a fraction of denominator up to D, from c within 2^-B of r = V/2^B.
      // A convergent h/q of r (q ≤ D) lies at least |r − h/q| − 2^-B away; any other fraction 1/(2D²) (Legendre).
      // 0 when a convergent is too close to tell at B bits.
      template <constant_id Id, grid_int D, int B>
      consteval grid_number continuous_gap()
      {
        using W = fixed_t<5 * B + 2 * bit_width_of(D) + 64>;
        const W V{static_cast<W>(constant_q<Id, B>)}, P{W{1} << B}, Dw{static_cast<W>(D)};
        W                     bn{1}, bd{W{2} * Dw * Dw}; // the bound bn/bd, first 1/(2D²)
        continued_fraction<W> cf{V, P};
        while (!cf.Den.is_zero())
        {
          cf.step();
          if (Dw < cf.Q)
            break;
          W diff{V * cf.Q - cf.H * P}; // |r − h/q| − 2^-B = (|V·q − h·P| − q)/(q·P)
          if (diff.negative())
            diff = -diff;
          const W gn{diff - cf.Q}, gd{cf.Q * P};
          if (!(W{0} < gn))
            return grid_number{0};
          if (gn * bd < bn * gd)
          {
            bn = gn;
            bd = gd;
          }
        }
        return grid_number{big_int{bn}, big_int{bd}};
      }

      // A lower bound on |v − c| over X's values v, from c within 2^(1−B): the distance to the lattice points around c,
      // or to a point, or continuous_gap on a continuous grid. A bracket that does not separate them doubles B.
      template <constant_id Id, num_like X, int B = 128>
      consteval grid_number separation()
      {
        constexpr grid_number V{big_int{constant_q<Id, B>}};
        constexpr grid_number lo{(V - grid_number{1}) * pow2(-B)}, hi{(V + grid_number{1}) * pow2(-B)};
        constexpr bool        point{lower_of<X> == upper_of<X>};
        if constexpr (point)
        {
          constexpr grid_number v{lower_of<X>};
          if constexpr (v < lo)
            return lo - v;
          else if constexpr (hi < v)
            return v - hi;
          else
            return separation<Id, X, 2 * B>();
        }
        else if constexpr (notch_of<X> != 0)
        {
          constexpr grid_number n{notch_of<X>}, L{lower_of<X>};
          constexpr grid_number j{grid_round<round_mode::floor>((lo - L) / n)};
          if constexpr (j != grid_round<round_mode::floor>((hi - L) / n) || L + j * n == lo)
            return separation<Id, X, 2 * B>();
          else
            return std::min(lo - (L + j * n), L + (j + grid_number{1}) * n - hi);
        }
        else
        {
          constexpr grid_int D {grid_numerator(grid_of<X>.MaxDenominator)};
          constexpr int      BD{4 * bit_width_of(D) + 64};
          if constexpr (B < BD)
            return separation<Id, X, BD>();
          else
          {
            constexpr grid_number g{continuous_gap<Id, D, B>()};
            if constexpr (g > 0)
              return g;
            else
              return separation<Id, X, 2 * B>();
          }
        }
      }

      template <constant_id Id, num_like X>
      inline constexpr grid_number separating_point = []
      {
        constexpr grid_number d{separation<Id, X>()};
        static_assert(d > 0, "q::math: the constant cannot be told from a value of the grid");
        return convergent_within<Id, d / grid_number{2}>();
      }();
    } // namespace constants
  } // namespace detail

  // A constant: an exact value at any precision.
  template <detail::constant_id Id>
  struct constant
  {
    // Correctly rounded onto a num type with a rounding mode, while compiling.
    template <key K>
      requires(q::detail::num_key<K>)
    [[nodiscard]] constexpr operator id<K>() const
    {
      return detail::constants::rounded<id<K>, Id>;
    }
    // The simplest fraction within Eps of the constant.
    template <auto Eps>
    static constexpr auto within =
      q::detail::point_v<detail::constants::convergent_within<Id, ::q::grid_number{Eps}>()>;
  };

  // x op c: c as the point that x's resolution needs.
#define LIBQ_CONSTANT_OP(op, point)                                  \
  template <num_like X, detail::constant_id Id>                      \
  [[nodiscard]] constexpr auto operator op(const X& x, constant<Id>) \
  {                                                                  \
    return x op q::detail::point_v<detail::constants::point<Id, X>>; \
  }                                                                  \
  template <num_like X, detail::constant_id Id>                      \
  [[nodiscard]] constexpr auto operator op(constant<Id>, const X& x) \
  {                                                                  \
    return q::detail::point_v<detail::constants::point<Id, X>> op x; \
  }
  LIBQ_CONSTANT_OP(*, product_point)
  LIBQ_CONSTANT_OP(+, sum_point)
  LIBQ_CONSTANT_OP(-, sum_point)
#undef LIBQ_CONSTANT_OP
  template <num_like X, detail::constant_id Id>
  [[nodiscard]] constexpr auto operator/(const X& x, constant<Id>)
  {
    return x * q::detail::point_v<detail::constants::quotient_point<Id, X>>;
  }
  template <num_like X, detail::constant_id Id>
  [[nodiscard]] constexpr auto operator/(constant<Id>, const X& x)
  {
    return q::detail::point_v<detail::constants::dividend_point<Id>> / x;
  }
  // Exact: no value of X equals the constant, and the point is closer to it than any value of X.
  template <num_like X, detail::constant_id Id>
  [[nodiscard]] constexpr std::strong_ordering operator<=>(const X& x, constant<Id>)
  {
    return x <=> q::detail::point_v<detail::constants::separating_point<Id, X>>;
  }
  template <num_like X, detail::constant_id Id>
  [[nodiscard]] constexpr bool operator==(const X&, constant<Id>)
  {
    (void)detail::constants::separating_point<Id, X>; // proves it
    return false;
  }

  inline constexpr constant<detail::constant_id::pi>         pi{};
  inline constexpr constant<detail::constant_id::two_pi>     two_pi{};
  inline constexpr constant<detail::constant_id::half_pi>    half_pi{};
  inline constexpr constant<detail::constant_id::inv_pi>     inv_pi{};
  inline constexpr constant<detail::constant_id::inv_sqrtpi> inv_sqrtpi{};
  inline constexpr constant<detail::constant_id::e>          e{};
  inline constexpr constant<detail::constant_id::log2e>      log2e{};
  inline constexpr constant<detail::constant_id::log10e>     log10e{};
  inline constexpr constant<detail::constant_id::ln2>        ln2{};
  inline constexpr constant<detail::constant_id::ln10>       ln10{};
  inline constexpr constant<detail::constant_id::sqrt2>      sqrt2{};
  inline constexpr constant<detail::constant_id::sqrt3>      sqrt3{};
  inline constexpr constant<detail::constant_id::inv_sqrt2>  inv_sqrt2{};
  inline constexpr constant<detail::constant_id::inv_sqrt3>  inv_sqrt3{};
  inline constexpr constant<detail::constant_id::phi>        phi{};     // golden ratio
  inline constexpr constant<detail::constant_id::egamma>     egamma{};  // Euler–Mascheroni γ
  inline constexpr constant<detail::constant_id::catalan>    catalan{}; // Catalan's G
  inline constexpr constant<detail::constant_id::zeta3>      zeta3{};   // Apéry's ζ(3)
} // namespace q::math

#endif // LIBQ_MATH_CONSTANTS_HPP
