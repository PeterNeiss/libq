// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Opt-in: the math functions on quantities, over the correctly rounded engine (math.hpp).
// Each math::fn takes quantities too, in every call form (math/detail/functions.hpp):
//
//   math::sqrt(q), math::cbrt(q)       the unit's root (m² → m), the number's
//   abs, floor, ceil, round, trunc     on the number, in q's unit
//   sin, cos, tan(q)                   of an angle in radians, or in a unit with a factor of π (°, a turn),
//                                      reduced exactly by quarter turns, exact at Niven's values
//                                      (name the notch then: sin<per<K>>(q))
//   asin, acos, atan(x), atan2(y, x)   an angle in radians (x a dimensionless quantity; atan2 of two that add)
//   hypot(x, y), gcd(x, y), lcm(x, y)  in the common unit (gcd and lcm exact)
//   exp … atanh, pow_base<B>, pow      of numbers: dimensionless quantities (and nums): a number
//   math::exp(x) of a multivector      units/detail/geoalg_exp.hpp; log(x), sqrt(x) in geoalg_log.hpp
//   value_cast<si::radian, Out>(q)     degree → radian (a pi factor): the exact x·π/180, rounded once onto Out
//
// fn<L>(q) names only the result's number L (the unit follows), fn<C>(q) the whole quantity, whose unit must be
// the result's. Every result rounds as the num function does: onto the output grid, under its rounding mode.
#ifndef LIBQ_UNITS_MATH_HPP
#define LIBQ_UNITS_MATH_HPP

#include <q/id/detail/config.hpp>

#include <q/math.hpp>
#include <q/units.hpp>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <type_traits>

namespace q::math::detail::engine
{
  // The π cores' input x·(n/d)·π, with t = ±x·n/d half turns. The factor is 64-bit (KF = 1),
  // or KF limbs for one past 64 bits (ħ = h/2π in J·s).
  template <std::size_t E, std::size_t KF = 1>
  struct pi_angle
  {
    using factor = std::conditional_t<KF == 1, std::uint64_t, q::detail::wide_uint<KF>>;
    wide_rational<E> X;
    factor           N; // the rational factor n/d
    factor           D;
    bool             Negative;

    // ±x·n, t's numerator over x's denominator times d.
    template <class J>
    constexpr J numerator() const
    {
      const J num{J{X.Num} * J{N}};
      return Negative ? -num : num;
    }
    // Mul·t mod Mod in [0, Mod), when Mul·t is an integer.
    template <int Mul, int Mod>
    constexpr std::optional<int> multiple_mod() const
    {
      using J = wide_sint<limbs_for_bits(64 * static_cast<int>(E + KF) + 8)>;
      const J m{numerator<J>() * J{Mul}}, den{J{X.Den} * J{D}};
      if (!(m % den).is_zero())
        return std::nullopt;
      J r{(m / den) % J{Mod}};
      if (r.negative())
        r += J{Mod};
      return static_cast<int>(r.Word[0]);
    }
    // t reduced exactly by k = round(2t) quarter turns: k, and r = π·(2t − k)/2 (|r| ≤ π/4)
    // at scale S within 1 unit, from π at P bits.
    template <class J, class I, int S, int P>
    constexpr std::pair<J, I> reduced() const
    {
      const J two_num{J{2} * numerator<J>()}, den{J{X.Den} * J{D}};
      const J k{nearest_div(two_num, den)};
      return {k, static_cast<I>(nearest_div((two_num - k * den) * static_cast<J>(pi_q<P>), den << (P - S + 1)))};
    }
  };

  // x·(n/d)·π^P for P = ±1: π from pi_q at T = S + B bits, B covering |x·n/d|, so its error adds at most one unit;
  // the division truncates one more. Near: the bits of x·n/d.
  template <std::size_t E, int Bits, int P, std::size_t KF, int Near>
  struct pi_scale_core : pi_angle<E, KF>
  {
    static constexpr int deep_extra = Near; // a small x
    constexpr maybe_exact<E> exact() const { return is_zero(this->X) ? maybe_exact<E>{this->X} : std::nullopt; }

    template <int W>
    constexpr auto run() const
    {
      constexpr int         S {W + 2};
      constexpr int         T {S + Bits + 4};
      constexpr std::size_t KJ{limbs_for_bits(64 * static_cast<int>(E) + 64 * static_cast<int>(KF) + T + 2 * S + 16)};
      using J = wide_sint<KJ>;
      using I = fixed_t<Bits + S + 4>;
      const J pi_fixed{static_cast<J>(pi_q<T>)};
      const J num     {J{this->X.Num} * J{this->N}};
      const J den     {J{this->X.Den} * J{this->D}};
      J       y;
      if constexpr (P > 0)
        y = (num * pi_fixed) / (den << (T - S));
      else
        y = (num << (S + T)) / (den * pi_fixed);
      const I v{static_cast<I>(y)};
      return approx<limbs_of<I>>{this->Negative ? -v : v, S, 2};
    }
  };

  // sin or cos of an angle x·(n/d)·π: t = x·n/d half turns is reduced exactly by k = round(2t) quarter turns,
  // so only r = π·(t − k/2), |r| ≤ π/4, is approximated. Exact where Niven's theorem allows a rational value:
  // 0, ±1/2, ±1. Near: the bits of t.
  template <std::size_t E, bool Cos, std::size_t KF, int Near>
  struct pi_trig_core : pi_angle<E, KF>
  {
    // Near ±1 a result is off by the square of t's distance: 2·Near bits, 16 of which the start has.
    static constexpr int deep_extra = 2 * Near - 16;
    constexpr maybe_exact<E> exact() const
    {
      const auto m{this->template multiple_mod<6, 12>()}; // 6t mod 12: the angle in multiples of 30°
      if (!m)
        return std::nullopt;
      // 2·sin and 2·cos at m·30°; 3 marks an irrational value (√3/2).
      constexpr signed char twice_sin[12] = {0, 1, 3, 2, 3, 1, 0, -1, 3, -2, 3, -1};
      constexpr signed char twice_cos[12] = {2, 3, 1, 0, -1, 3, -2, 3, -1, 0, 1, 3};
      const int             v             = (Cos ? twice_cos : twice_sin)[*m];
      if (v == 3)
        return std::nullopt;
      return wide_rational<E>{wide_sint<E>{v}, wide_sint<E>{2}};
    }

    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 10};
      constexpr int P{S + 4};
      using J = wide_sint<limbs_for_bits(64 * static_cast<int>(E + KF) + P + 16)>;
      using I = fixed_t<S + 2>;
      constexpr std::size_t K{limbs_of<I>};
      const auto [k, r] = this->template reduced<J, I, S, P>(); // k quarter turns and the rest
      const unsigned q{static_cast<unsigned>(k.Word[0] & 3u)};
      auto neg = [](fixed_approx<K> f) { return fixed_approx<K>{-f.Value, f.Error}; };
      const fixed_approx<K> v{Cos ? ((q == 0) ? cos_series<S>(r, 2)
                                   : (q == 1) ? neg(sin_series<S>(r, 2))
                                   : (q == 2) ? neg(cos_series<S>(r, 2))
                                   : sin_series<S>(r, 2))
                            : ((q == 0) ? sin_series<S>(r, 2)
                             : (q == 1) ? cos_series<S>(r, 2)
                             : (q == 2) ? neg(sin_series<S>(r, 2))
                             : neg(cos_series<S>(r, 2)))};
      return approx<K>{v.Value, S, v.Error};
    }
  };

  // asin, acos, atan or atan2 straight into a unit x·(n/d)·π = θ: the value θ·d/(n·π) from the radian
  // core's approximation, times d at T bits and over n·π. The arc's error grows by at most d/(n·π) < 2^Amp;
  // π's and the quotient's add a unit. Exact where Niven's theorem allows a rational multiple of π:
  // asin and acos of 0, ±½, ±1, atan of 0, ±1, atan2 where y or x is 0 or |y| = |x|.
  // A unit of many turns (n > d) makes the value of a small θ as much smaller, d/(n·π) > 2^-(Down + 3):
  // Down more bits keep it as far from 0 as θ is.
  // (The double tier decides such a value by its relative bound, so the integer path has to decide it before its cap.)
  enum class arc_fn : unsigned char { asin, acos, atan, atan2 };
  template <arc_fn Fn, std::size_t E, int Bits, int Amp, int Down, int Near>
  struct pi_arc_core
  {
    static constexpr int deep_extra = Near; // near Niven's values, as the radian cores
    wide_rational<E> Y, X; // atan2(Y, X); the others take X
    std::uint64_t    N, D; // the unit's factor n/d

    constexpr auto radian_core() const
    {
      if constexpr (Fn == arc_fn::asin)
        return asin_core<E, Bits>{X};
      else if constexpr (Fn == arc_fn::acos)
        return acos_core<E, Bits>{X};
      else if constexpr (Fn == arc_fn::atan)
        return atan_core<E>{X};
      else
        return atan2_core<E>{Y, X};
    }

    // θ/π as num/den where it is rational.
    constexpr std::optional<std::pair<int, int>> half_turns() const
    {
      using I     = wide_sint<E>;
      const auto is = [](const wide_rational<E>& a, int n, int d) { return a.Num * I{d} == a.Den * I{n}; };
      if constexpr (Fn == arc_fn::asin || Fn == arc_fn::acos)
      {
        constexpr int v[5][2] = {{-1, 1}, {-1, 2}, {0, 1}, {1, 2}, {1, 1}};
        // asin: -½, -⅙, 0, ⅙, ½ half turns; acos: 1, ⅔, ½, ⅓, 0.
        constexpr int h[2][5][2] = {{{-1, 2}, {-1, 6}, {0, 1}, {1, 6}, {1, 2}},
                                    {{1, 1}, {2, 3}, {1, 2}, {1, 3}, {0, 1}}};
        for (int k = 0; k < 5; ++k)
          if (is(X, v[k][0], v[k][1]))
            return std::pair{h[Fn == arc_fn::acos][k][0], h[Fn == arc_fn::acos][k][1]};
      }
      else if constexpr (Fn == arc_fn::atan)
      {
        if (is_zero(X))
          return std::pair{0, 1};
        if (is(X, 1, 1))
          return std::pair{1, 4};
        if (is(X, -1, 1))
          return std::pair{-1, 4};
      }
      else
      {
        const bool yn{Y.Num.negative()}, xn{X.Num.negative()};
        if (is_zero(Y))
          return xn ? std::pair{1, 1} : std::pair{0, 1};
        if (is_zero(X))
          return yn ? std::pair{-1, 2} : std::pair{1, 2};
        const I yx{Y.Num * X.Den}, xy{X.Num * Y.Den};
        if (yx == xy || yx == -xy)
          return yn ? (xn ? std::pair{-3, 4} : std::pair{-1, 4}) : (xn ? std::pair{3, 4} : std::pair{1, 4});
      }
      return std::nullopt;
    }
    constexpr maybe_exact<3> exact() const
    {
      using R = wide_rational<3>;
      using I = wide_sint<3>;
      const auto h{half_turns()};
      if (!h)
        return std::nullopt;
      return R{I{h->first} * I{D}, I{h->second} * I{N}};
    }

    template <int W>
    constexpr auto run() const
    {
      constexpr int         T {W + 2 * Amp + 64};
      constexpr std::size_t KJ{limbs_for_bits(2 * T + 192)};
      using J = wide_sint<KJ>;
      const auto a{radian_core().template run<W + Amp + Down + 4>()};
      const J    y{(J{a.Value} * J{D} << T) / (J{N} * static_cast<J>(pi_q<T>))}; // at a's scale
      using I = fixed_t<W + 2 * Amp + 40>;
      const double e{static_cast<double>(a.Error) * ::q::detail::ldexp(1.0, Amp) + 3};
      return approx<limbs_of<I>>{static_cast<I>(y), a.Scale,
                                 e < 0x1p62 ? static_cast<std::uint64_t>(e) : ~std::uint64_t{0}};
    }
  };

  // tan of an angle x·(n/d)·π: t = x·n/d half turns reduced exactly by k = round(2t) quarter turns,
  // r = π·(2t − k)/2 with |r| ≤ π/4, then tan = sin r/cos r for an even k and −cos r/sin r
  // for an odd one (sin r is not 0: the input grid holds no pole). The quotient as trig_core's tan.
  // Exact by Niven at tan 0 and ±1 (t ≡ 0, ±¼ mod 1). Near: the bits of t.
  template <std::size_t E, int KMax, int Near>
  struct pi_tan_core : pi_angle<E>
  {
    static constexpr int deep_extra = Near; // near 0 and ±1
    constexpr maybe_exact<E> exact() const
    {
      const auto q{this->template multiple_mod<4, 4>()}; // 4t mod 4
      if (!q || *q == 2) // 2: a pole, which no grid holds
        return std::nullopt;
      return wide_rational<E>{wide_sint<E>{*q == 0 ? 0 : *q == 1 ? 1 : -1}, wide_sint<E>{1}};
    }
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + KMax + 14};
      constexpr int P{S + 4};
      using J = wide_sint<limbs_for_bits(64 * static_cast<int>(E + 1) + P + 16)>;
      using I = fixed_t<S + KMax + 4>;
      constexpr std::size_t K{limbs_of<I>};
      const auto [k, r] = this->template reduced<J, I, S, P>(); // k quarter turns and the rest
      const fixed_approx<K> sn{sin_series<S>(r, 2)}, cs{cos_series<S>(r, 2)};
      if ((k.Word[0] & 1u) != 0)
        return tan_quotient<S, KMax>(fixed_approx<K>{-cs.Value, cs.Error}, sn);
      return tan_quotient<S, KMax>(sn, cs);
    }
  };
} // namespace q::math::detail::engine

namespace q
{
  namespace detail
  {
    // The n-th root of a unit: n must divide every factor's exponent.
    consteval unit_value unit_root(const unit_value& u, int n)
    {
      unit_value r{};
      for (std::int8_t i = 0; i < u.size(); ++i)
      {
        if (u.Atoms[i].Exp % n != 0)
          q::detail::constexpr_error<"units: the root of a unit needs exponents it divides (m², not m)">();
        unit_add(r, {u.Atoms[i].U, u.Atoms[i].Prefix, static_cast<std::int8_t>(u.Atoms[i].Exp / n)});
      }
      if (!u.Scale.is_one())
        q::detail::constexpr_error<"units: the root of a scaled unit - convert it to a named unit first">();
      return r;
    }

    // The root of a reference's spec: its recipe's, when n divides the exponents.
    consteval reference root_reference(const reference& a, int n, const unit_value& u)
    {
      if (is_generic(a))
        return reference::generic(u);
      const recipe f{detail::has(a.kind()) ? recipe_of(a.kind_of() ? kind_root(a.kind()) : a.kind()) : a.derived()};
      recipe       r{};
      for (std::int8_t i = 0; i < f.Size; ++i)
      {
        if (f.F[i].Exp % n != 0)
          return reference::generic(u);
        recipe_add(r, f.F[i].Kind, f.F[i].Exp / n);
      }
      if (r.Size == 1 && r.F[0].Exp == 1)
        return reference{r.F[0].Kind, a.kind_of(), {}, u};
      return reference{&kind_def::none, a.kind_of(), r, u};
    }

    template <reference R, int N>
    consteval reference root_reference()
    {
      const unit_value u{unit_root(R.unit(), N)};
      return root_reference(R, N, u);
    }

    // An angle in radians: a dimensionless quantity of magnitude one.
    template <reference R>
    inline constexpr bool radians_v = dimension_of(R.unit()) == dim_one && magnitude_of(R.unit()).is_one();

    inline constexpr reference radian_reference = reference{si::radian};

    // An angle in a unit with a factor of π (°, a turn).
    template <reference R>
    inline constexpr bool pi_angle_v = dimension_of(R.unit()) == dim_one && magnitude_of(R.unit()).Pi == 1;

    // The double tier for a π-scaled angle x·(n/d)·π: x = j·u with u = unit_of<V>,
    // so x·n/d = j·A/B half turns with A = num(u)·n, B = den(u)·d, all integers. Where 2·|j·A| < 2^62 and B < 2^52,
    // the reduction is exact in int64: k = round(2·j·A/B) quarter turns and rem = 2·j·A − k·B, |rem| ≤ B/2.
    // Then r = rem·fl(π/(2B)), |r| ≤ π/4, is within 3·2^-53·|r| of the true reduced angle
    // (π's rounding, the quotient's and the product's; rem and B are doubles exactly),
    // which moves sin and cos by at most as much (their slope is at most 1); the bound takes 2^-50·|r| for it,
    // and adds the double kernel's proved Rel of the value. fp_decide (math/detail/tiers.hpp)
    // keeps the result only when the whole interval rounds to one slot; anything else takes the exact engine.
    template <q::grid_number F, class V>
    struct pi_scaled
    {
      using grid_int = q::detail::grid_int;
      static constexpr auto     f = F;
      static constexpr grid_int A = []
      {
        if constexpr (num_like<V> && q::detail::notched<V>)
          return q::detail::grid_numerator(q::detail::unit_of<V>) * q::detail::grid_numerator(f);
        else
          return grid_int{0};
      }();
      static constexpr grid_int B = []
      {
        if constexpr (num_like<V> && q::detail::notched<V>)
          return q::detail::grid_denominator(q::detail::unit_of<V>) * q::detail::grid_denominator(f);
        else
          return grid_int{1};
      }();
      // j·A in int64 with room for the doubling, and B a double exactly.
      static constexpr bool ints = []
      {
        namespace bd = q::detail;
        if constexpr (!num_like<V> || !bd::notched<V> || !bd::integer_storage<V> || bd::wide_valued<V>
                      || bd::point_storage<V>)
          return false;
        else
        {
          constexpr grid_number u{bd::unit_of<V>};
          const grid_int        jlo{bd::units_lo<V, u>}, jhi{bd::units_hi<V, u>};
          const grid_int        j{abs(jlo) < abs(jhi) ? abs(jhi) : abs(jlo)};
          return j * abs(A) < (grid_int{1} << 52) && B < (grid_int{1} << 52) && grid_int{0} < B;
        }
      }();
      static constexpr std::int64_t a = ints ? static_cast<std::int64_t>(A) : 0;
      static constexpr std::int64_t b = ints ? static_cast<std::int64_t>(B) : 1;
      template <class X>
      static std::int64_t units(const X& x) noexcept
      {
        return q::detail::value_in_units<std::int64_t, q::detail::unit_of<V>>(x);
      }
      // The exact reduction: k quarter turns, and rem with |rem| ≤ B/2 (the reduced angle is π·rem/(2B)).
      template <class X>
      static std::int64_t reduce(const X& x, std::int64_t& rem) noexcept
      {
        const std::int64_t two{2 * units(x) * a};
        std::int64_t       k{two / b};
        rem = two - k * b;
        if (2 * rem > b)
        {
          ++k;
          rem -= b;
        }
        else if (2 * rem < -b)
        {
          --k;
          rem += b;
        }
        return k;
      }
    };
#ifndef LIBQ_MATH_NO_FP
    // Niven's values, where entry::known_attempt has the radians' 0: sin and cos at a multiple of 30°, tan of 45°, for an
    // angle of x·Ratio half turns.
    enum class pi_fn { sin, cos, tan };
    template <num_like Out, pi_fn Fn, grid_number Ratio, num_like V>
    inline bool pi_known([[maybe_unused]] const V& x, [[maybe_unused]] Out& out) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace entry  = q::math::detail::entry;
      if constexpr (entry::directed_mode<Out> && entry::int64_grid<Out> && entry::int64_grid<V>)
      {
        constexpr int         period{Fn == pi_fn::tan ? 4 : 12};
        constexpr grid_number step  {grid_number{Fn == pi_fn::tan ? 4 : 6} * notch_of<V> * Ratio};
        constexpr q::detail::grid_int a{q::detail::grid_numerator(step)}, b{q::detail::grid_denominator(step)};
        if constexpr (a.bit_width() <= 62 && b.bit_width() <= 62)
        {
          constexpr std::int64_t each{static_cast<std::int64_t>(b)}, turn{static_cast<std::int64_t>(a) % period};
          const std::int64_t     i   {engine::value_index<std::int64_t>(x)};
          if (i % each != 0)
            return false;
          const auto m{static_cast<std::size_t>((i / each % period * turn % period + period) % period)};
          if constexpr (Fn == pi_fn::tan)
            return m != 2 && entry::store_point<Out>(m == 3 ? -1 : static_cast<std::int64_t>(m), 1, out);
          else
          {
            // 2·sin(m·30°), 9 where it is irrational
            constexpr std::array<std::int8_t, 12> twice{0, 1, 9, 2, 9, 1, 0, -1, 9, -2, 9, -1};
            const std::int64_t v{twice[Fn == pi_fn::cos ? (m + 3) % 12 : m]};
            return v != 9 && (v % 2 == 0 ? entry::store_point<Out>(v / 2, 1, out) : entry::store_point<Out>(v, 2, out));
          }
        }
      }
      return false;
    }

    template <num_like Out, bool Cos, reference R, class V>
    inline constexpr bool pi_trig_fp = pi_scaled<magnitude_of(R.unit()).Ratio, V>::ints
                                    && q::math::detail::engine::fp_tier<Out, q::math::detail::engine::fp_sin, V>;
    template <num_like Out, bool Cos, reference R, class V>
    inline bool pi_trig_double(const V& x, Out& out) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace fpk    = q::math::detail::fp;
      using S = pi_scaled<magnitude_of(R.unit()).Ratio, V>;
      using K = fpk::trig_k<engine::fp_target<Out, engine::fp_sin>>;
      constexpr double   c2{fpk::pi_double / (2.0 * static_cast<double>(S::b))};
      std::int64_t       rem;
      const std::int64_t k{S::reduce(x, rem)};
      const double       r{static_cast<double>(rem) * c2};
      const unsigned qd{(static_cast<unsigned>(k) + (Cos ? 1u : 0u)) & 3u};
      const double   p {(qd & 1u) != 0 ? fpk::cos_poly<K::NC>(r) : fpk::sin_poly<K::NS>(r)};
      const double   v {(qd & 2u) != 0 ? -p : p};
      return engine::fp_decide<Out, engine::most_in_range<Out, engine::fp_sin>>(
        v, K::Rel * __builtin_fabs(v) + 0x1p-50 * __builtin_fabs(r) + fpk::tiny, out);
    }

    // The double-double tier: the same exact reduction, and r = rem·(π/(2B)) as a pair, within 2^-100·|r| of
    // the reduced angle, which moves sin and cos by at most as much.
    // The radian kernels take r (dd.hpp's lean and full sets).
    template <num_like Out, reference R, class V>
    inline constexpr bool pi_dd = pi_scaled<magnitude_of(R.unit()).Ratio, V>::ints
                                    && q::math::detail::engine::fp_tier_available
                                    && q::math::detail::engine::dd_output<Out>;
    template <num_like Out, bool Cos, reference R, class V>
    inline bool pi_trig_pair(const V& x, Out& out) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace ddk    = q::math::detail::dd;
      using S = pi_scaled<magnitude_of(R.unit()).Ratio, V>;
      constexpr ddk::dd  c2{ddk::div(ddk::consts<ddk::dd>::Pi, ddk::dd{2.0 * static_cast<double>(S::b), 0})};
      std::int64_t       rem;
      const std::int64_t k{S::reduce(x, rem)};
      const ddk::dd      r{ddk::mul(c2, static_cast<double>(rem))};
      const unsigned     qd{(static_cast<unsigned>(k) + (Cos ? 1u : 0u)) & 3u};
      return engine::dd_attempts<Out, engine::lean_first<Out, engine::fp_sin>,
                                 engine::most_in_range<Out, engine::fp_sin>>(
        [r, qd]<class Set>(double& bound)
        {
          const ddk::dd v{(qd & 1u) != 0 ? engine::fp_cos::template dd_value<Set>(r, bound)
                                         : engine::fp_sin::template dd_value<Set>(r, bound)};
          bound += 0x1p-100 * __builtin_fabs(r.Hi);
          return (qd & 2u) != 0 ? ddk::neg(v) : v;
        },
        out);
    }

    // The double tier for tan of a π-scaled angle: the same exact reduction (k quarter turns, |r| ≤ π/4),
    // then tan = s/c for an even k and −c/s for an odd one from the radian tan's polynomials, whose TanRel
    // bounds both relative errors and the division's. r is within 3·2^-53·|r| of the reduced angle (as above),
    // which moves tan and cot by 2·Δr/|sin 2r| ≤ 4.71·2^-53 of themselves on |r| ≤ π/4: the bound takes 2^-50·|t|.
    template <num_like Out, reference R, class V>
    inline constexpr bool pi_tan_fp = pi_scaled<magnitude_of(R.unit()).Ratio, V>::ints
                                   && q::math::detail::engine::fp_tier<Out, q::math::detail::engine::fp_tan, V>;
    template <num_like Out, reference R, class V>
    inline bool pi_tan_double(const V& x, Out& out) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace fpk    = q::math::detail::fp;
      using S = pi_scaled<magnitude_of(R.unit()).Ratio, V>;
      using K = fpk::trig_k<engine::fp_target<Out, engine::fp_tan>>;
      constexpr double   c2{fpk::pi_double / (2.0 * static_cast<double>(S::b))};
      std::int64_t       rem;
      const std::int64_t k{S::reduce(x, rem)};
      const double       r{static_cast<double>(rem) * c2};
      const double       sr{fpk::sin_poly<K::NS>(r)}, cr{fpk::cos_poly<K::NC>(r)};
      double             t;
      if ((k & 1) != 0)
      {
        if (sr == 0.0) // a pole, which the grid does not hold
          return false;
        t = -cr / sr;
      }
      else
        t = sr / cr;
      return engine::fp_decide<Out>(t, (K::TanRel + 0x1p-50) * __builtin_fabs(t) + fpk::tiny, out);
    }

    // The double-double tier for it: r as for sin and cos, and the quotient of the radian kernels' pairs. cot = c/s has
    // tan's bound, as s and c trade places in it, and r's error moves either by 1 + t² times as much.
    template <num_like Out, reference R, class V>
    inline bool pi_tan_pair(const V& x, Out& out) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace ddk    = q::math::detail::dd;
      using S = pi_scaled<magnitude_of(R.unit()).Ratio, V>;
      constexpr ddk::dd  c2{ddk::div(ddk::consts<ddk::dd>::Pi, ddk::dd{2.0 * static_cast<double>(S::b), 0})};
      std::int64_t       rem;
      const std::int64_t k{S::reduce(x, rem)};
      const bool         odd{(k & 1) != 0};
      if (odd && rem == 0) // a pole, which the grid does not hold
        return false;
      const ddk::dd r{ddk::mul(c2, static_cast<double>(rem))};
      return engine::dd_attempts<Out, engine::lean_first<Out, engine::fp_tan>, false>(
        [r, odd]<class Set>(double& bound)
        {
          const auto    sc{Set::sincos(r)};
          const ddk::dd t {odd ? ddk::div(ddk::neg(sc.Cos), sc.Sin) : ddk::div(sc.Sin, sc.Cos)};
          bound = Set::tan_bound(r.Hi, t.Hi) + 0x1p-100 * __builtin_fabs(r.Hi) * (1 + t.Hi * t.Hi);
          return t;
        },
        out);
    }
#endif

    // A π unit's rational factor Ratio = ±n/d as the π cores take it: its sign,
    // and n and d in one limb when Ratio is a 64-bit rational, else in as many as they need (ħ = h/2π in J·s).
    template <grid_number Ratio>
    struct pi_factor
    {
      using grid_int = q::detail::grid_int;
      static constexpr grid_int    signed_n{q::detail::grid_numerator(Ratio)};
      static constexpr bool        negative{signed_n.negative()};
      static constexpr grid_int    n{negative ? -signed_n : signed_n};
      static constexpr grid_int    d{q::detail::grid_denominator(Ratio)};
      static constexpr std::size_t KF{q::detail::fits_rational(Ratio)
                                        ? 1
                                        : q::detail::limbs_for_bits(std::max(n.bit_width(), d.bit_width()) + 1)};
      static constexpr int         bits{static_cast<int>(n.bit_width() + d.bit_width())};
      // A core of this factor on q's number.
      template <class Core, class QR>
      static constexpr Core core(const QR& q)
      {
        using factor = typename Core::factor;
        return Core{q::math::detail::engine::exact_input(q::detail::value_of(q)), static_cast<factor>(n),
                    static_cast<factor>(d), negative};
      }
    };

    // sin or cos of a π-scaled angle: one rounding onto Out.
    template <num_like Out, bool Cos, quantity_like QR>
    constexpr Out pi_trig_exact(const QR& q)
    {
      namespace engine = q::math::detail::engine;
      using P          = pi_factor<magnitude_of(QR::reference.unit()).Ratio>;
      using V          = typename QR::rep;
      using core       = engine::pi_trig_core<engine::input_limbs<V>, Cos, P::KF, engine::input_bits<V> + P::bits>;
      return q::math::detail::entry::anchoring::evaluate<Out>(P::template core<core>(q));
    }
    template <num_like Out, bool Cos, quantity_like QR>
    constexpr Out pi_trig(const QR& q)
    {
      static constexpr q::reference R{QR::reference}; // (static: the lambdas below name it)
      q::math::detail::entry::require_rounding<Out>();
#ifndef LIBQ_MATH_NO_FP
      using V = typename QR::rep;
      return q::math::detail::entry::tiers<Out, pi_trig_fp<Out, Cos, R, V>, pi_dd<Out, R, V>>(
        [q](auto& r) -> bool
        {
          return pi_known<Out, Cos ? pi_fn::cos : pi_fn::sin, magnitude_of(R.unit()).Ratio>(q::detail::value_of(q), r);
        },
        [q](auto& r) -> bool { return pi_trig_double<Out, Cos, R, V>(q::detail::value_of(q), r); },
        [q](auto& r) -> bool { return pi_trig_pair<Out, Cos, R, V>(q::detail::value_of(q), r); },
        [q] { return pi_trig_exact<Out, Cos>(q); });
#else
      return pi_trig_exact<Out, Cos>(q);
#endif
    }

    // A named output of asin, acos, atan and atan2 in an angle unit with a factor of π.
    template <class C>
    inline constexpr bool pi_angle_output_v = false;
    template <quantity_like C>
    inline constexpr bool pi_angle_output_v<C> =
      pi_angle_v<C::reference> && grid_number{0} < magnitude_of(C::reference.unit()).Ratio
      && q::detail::fits_rational(magnitude_of(C::reference.unit()).Ratio);

#ifndef LIBQ_MATH_NO_FP
    template <q::math::detail::engine::arc_fn Fn>
    using pi_arc_kernel = std::conditional_t<
      Fn == q::math::detail::engine::arc_fn::atan2, q::math::detail::engine::fp_atan2,
      std::conditional_t<Fn == q::math::detail::engine::arc_fn::atan, q::math::detail::engine::fp_atan,
                         std::conditional_t<Fn == q::math::detail::engine::arc_fn::asin,
                                            q::math::detail::engine::fp_asin, q::math::detail::engine::fp_acos>>>;

    // The double tier of pi_arc: the radian kernel's value v within its bound, the input's rounding in it, times
    // c = fl(d/(n·π)) (within 3·2^-53 of its value, the product within 2^-53 more), so v·c is within
    // bound·c + 2^-51·|v·c| of the angle in C's unit.
    template <q::math::detail::engine::arc_fn Fn, num_like Out, class In, class... InX>
    inline bool pi_arc_double(double c, Out& out, const In& a, const InX&... a2) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace fpk    = q::math::detail::fp;
      const double x{engine::input_double(a)};
      double       bound{0}, v{0};
      if constexpr (Fn == engine::arc_fn::atan2)
      {
        v = fpk::atan_k<fpk::full_bits>::atan2(x, engine::input_double(a2...), bound);
        bound += (engine::input_rel<In> + ... + engine::input_rel<InX>);
      }
      else
      {
        using K = pi_arc_kernel<Fn>;
        v = K::template value<fpk::full_bits>(x, bound);
        if constexpr (!engine::fp_exact_input<In>)
          bound += engine::input_rel<In> * __builtin_fabs(x) * K::slope(x, v);
      }
      const double y{v * c};
      return engine::fp_decide<Out>(y, bound * c * (1 + 0x1p-50) + 0x1p-51 * __builtin_fabs(y) + fpk::tiny, out);
    }

    // The double-double tier: the radian kernel's pair within its bound, the input's rounding in it, times c as a pair,
    // so that v·c is within bound·c + 2^-100·|v·c| of the angle. The lean kernel goes first where it does in radians:
    // Mag, the bits of the largest angle, counts C's unit.
    template <class K, int Scale>
    struct pi_arc_bits
    {
      static constexpr int Mag       = K::Mag + Scale;
      static constexpr int LeanLimit = K::LeanLimit;
    };
    template <std::uint64_t N, std::uint64_t D>
    inline constexpr q::math::detail::dd::dd pi_arc_scale{q::math::detail::dd::div(
      q::math::detail::dd::dd{static_cast<double>(D), 0},
      q::math::detail::dd::mul(q::math::detail::dd::consts<q::math::detail::dd::dd>::Pi, static_cast<double>(N)))};
    template <q::math::detail::engine::arc_fn Fn, std::uint64_t N, std::uint64_t D, num_like Out, class In,
              class... InX>
    inline bool pi_arc_pair(Out& out, const In& x, const InX&... x2) noexcept
    {
      namespace engine = q::math::detail::engine;
      namespace ddk    = q::math::detail::dd;
      using K          = pi_arc_kernel<Fn>;
      using unit       = pi_arc_bits<K, std::bit_width(D) - std::bit_width(N)>;
      const ddk::dd a{engine::dd_read(x)};
      ddk::dd       b{};
      if constexpr (Fn == engine::arc_fn::atan2)
        b = engine::dd_read(x2...);
      return engine::dd_attempts<Out, engine::lean_first<Out, unit>, false>(
        [a, b]<class Set>(double& bound)
        {
          ddk::dd v;
          if constexpr (Fn == engine::arc_fn::atan2)
          {
            v = Set::atan2(a, b, bound);
            bound += (engine::dd_input_rel<In> + ... + engine::dd_input_rel<InX>);
          }
          else
          {
            static_cast<void>(b); // (Clang: a capture that is not used)
            v = K::template dd_value<Set>(a, bound);
            if constexpr (engine::dd_input_rel<In> != 0)
              bound += engine::dd_input_rel<In> * __builtin_fabs(a.Hi) * K::slope(a.Hi, v.Hi);
          }
          constexpr ddk::dd c{pi_arc_scale<N, D>};
          const ddk::dd     y{ddk::mul(v, c)};
          bound = bound * c.Hi * (1 + 0x1p-50) + 0x1p-100 * __builtin_fabs(y.Hi);
          return y;
        },
        out);
    }
#endif

    // The core of asin, acos, atan (of x) or atan2 (of x…[0], x…[1]) into C's unit, and its constants.
    template <class F, class C>
    struct pi_arc_facts
    {
      static constexpr grid_number   ratio{magnitude_of(C::reference.unit()).Ratio}; // the unit is ratio·π
      static constexpr std::uint64_t n{static_cast<std::uint64_t>(q::detail::grid_numerator(ratio))};
      static constexpr std::uint64_t d{static_cast<std::uint64_t>(q::detail::grid_denominator(ratio))};
      static constexpr int           amp{std::max(std::bit_width(d) - std::bit_width(n) + 1, 0)};
      static constexpr int           down{std::max(std::bit_width(n) - std::bit_width(d), 0)};
      static constexpr auto          fn{std::same_as<F, q::math::detail::entry::asin_fn>
                                          ? q::math::detail::engine::arc_fn::asin
                                        : std::same_as<F, q::math::detail::entry::acos_fn>
                                          ? q::math::detail::engine::arc_fn::acos
                                        : std::same_as<F, q::math::detail::entry::atan_fn>
                                          ? q::math::detail::engine::arc_fn::atan
                                          : q::math::detail::engine::arc_fn::atan2};
    };
    template <class F, class C, class... In>
    constexpr auto pi_arc_core_of(const In&... x)
    {
      namespace engine = q::math::detail::engine;
      using P          = pi_arc_facts<F, C>;
      constexpr std::size_t E{std::max({engine::input_limbs<In>...})};
      constexpr int         bits{std::max({engine::input_bits<In>...})};
      using W = q::detail::wide_rational<E>;
      engine::pi_arc_core<P::fn, E, bits, P::amp, P::down, (engine::input_bits<In> + ...)> core{};
      core.N = P::n;
      core.D = P::d;
      if constexpr (sizeof...(In) == 2)
      {
        core.Y = W{engine::exact_input(x...[0])};
        core.X = W{engine::exact_input(x...[1])};
      }
      else
        core.X = W{engine::exact_input(x...[0])};
      return core;
    }
    // pi_arc on the exact engine alone: C's number.
    template <class F, class C, class... In>
    constexpr typename C::rep pi_arc_exact(const In&... x)
    {
      namespace engine = q::math::detail::engine;
      using NO         = typename C::rep;
      return q::math::detail::entry::anchoring::evaluate<NO>(pi_arc_core_of<F, C>(x...));
    }

    // asin, acos, atan (of x) or atan2 (of x…[0], x…[1]) straight into C's unit, rounded once onto C's number:
    // C itself where its range holds every angle the function gives (θ/π in [-½, ½], [0, 1] or [-1, 1]),
    // else std::expected<C, error>.
    template <class F, class C, class... In>
    constexpr auto pi_arc(const In&... x)
    {
      namespace engine = q::math::detail::engine;
      namespace entry  = q::math::detail::entry;
      using NO         = typename C::rep;
      using P          = pi_arc_facts<F, C>;
      entry::require_rounding<NO>();
      static_assert(q::math::detail::in_domain<F, In...>(),
                    "units: asin and acos take a number in [-1, 1] - the argument's grid lies outside");
      // The angles in C's unit: θ/π times 1/ratio.
      constexpr grid_number top{grid_number{1} / P::ratio};
      constexpr grid_number lo{P::fn == engine::arc_fn::acos ? grid_number{0}
                               : P::fn == engine::arc_fn::atan2 ? -top
                                                                : -top / grid_number{2}};
      constexpr grid_number hi{P::fn == engine::arc_fn::atan2 || P::fn == engine::arc_fn::acos ? top
                                                                                                : top / grid_number{2}};
      constexpr bool fits{stores_any_value<NO> || (lower_of<NO> <= lo && hi <= upper_of<NO>)};
#ifndef LIBQ_MATH_NO_FP
      // The fast tiers where C holds every angle.
      if constexpr (fits)
      {
        namespace fpk = q::math::detail::fp;
        constexpr double c {static_cast<double>(P::d) / (static_cast<double>(P::n) * fpk::pi_double)};
        constexpr bool   fp{engine::fp_output<NO>
                          && (P::fn == engine::arc_fn::atan2 ? ((engine::in_max<In> <= 0x1p500) && ...)
                                                             : (!q::detail::wide_valued<In> && ...))};
        constexpr bool   dd{engine::dd_tier<NO, In...> && P::n < (std::uint64_t{1} << 53)
                          && P::d < (std::uint64_t{1} << 53)};
        return quantity_access::make<C>(entry::tiers<NO, fp, dd>(
          [](auto&) { return false; },
          [=](auto& r) -> bool { return pi_arc_double<P::fn>(c, r, x...); },
          [=](auto& r) -> bool { return pi_arc_pair<P::fn, P::n, P::d>(r, x...); },
          [=] { return pi_arc_exact<F, C>(x...); }));
      }
#else
      if constexpr (fits)
        return quantity_access::make<C>(pi_arc_exact<F, C>(x...));
#endif
      else
        return q::math::detail::entry::anchoring::evaluate_checked<NO>(pi_arc_core_of<F, C>(x...))
          .transform([](const NO& v) { return quantity_access::make<C>(v); });
    }

    // tan of an angle x·r·π (r = n/d) over V's lattice: the poles lie at x·r ≡ ½ (mod 1).
    // None may be on the lattice, and the lattice point nearest one (δ in x) bounds |tan| by 1/(2·δ·r),
    // as |sin πu| ≥ 2|u| for |u| ≤ ½ (an end of the grid counts with its distance to the poles beyond it).
    template <grid_number Ratio, class V>
    struct pi_tan_facts
    {
      static_assert(notch_of<V> != 0, "units: tan of an angle with a factor of pi - the angle's grid has a notch");
      static_assert(grid_number{0} < Ratio, "units: tan of an angle with a factor of pi - a positive factor");
      static consteval grid_number floor_of(const grid_number& v)
      {
        return q::detail::grid_round<q::detail::round_mode::floor>(v);
      }
      struct scan_result
      {
        bool        Pole;
        grid_number Distance;
      };
      static consteval scan_result scan()
      {
        const grid_number lo{lower_of<V>}, hi{upper_of<V>}, n{notch_of<V>}, half{grid_number{1} / grid_number{2}};
        const grid_number m0{floor_of(lo * Ratio - half) - grid_number{1}};
        const grid_number m1{floor_of(hi * Ratio - half) + grid_number{1}};
        if (grid_number{1000000} < m1 - m0)
          q::detail::constexpr_error<"units: tan of an angle with a factor of pi - the grid spans too many turns">();
        grid_number best{-1};
        for (grid_number m{m0}; m <= m1; m = m + grid_number{1})
        {
          const grid_number p{(half + m) / Ratio};
          grid_number       dist;
          if (p < lo)
            dist = lo - p;
          else if (hi < p)
            dist = p - hi;
          else
          {
            const grid_number off{p - lo};
            const grid_number rem{off - floor_of(off / n) * n};
            if (rem == grid_number{0})
              return {true, grid_number{0}};
            dist = rem < n - rem ? rem : n - rem;
          }
          if (best < grid_number{0} || dist < best)
            best = dist;
        }
        return {false, best};
      }
      static constexpr scan_result s{scan()};
      static constexpr bool        pole{s.Pole};
      static constexpr grid_number bound{pole ? grid_number{0}
                                              : grid_number{1} / (grid_number{2} * s.Distance * Ratio)};
      static constexpr int         kmax{
        pole ? 0
             : q::detail::grid_numerator(q::detail::grid_round<q::detail::round_mode::ceil>(bound)).bit_width()
                 + 2};
      // The deep step's bits: those of x·r, for a result next to 0 or ±1, and at least 128. Onto a coarse notch a large
      // tan is known to 2^-100 of itself on the double-double tier, and the integer path has to resolve it as far.
      static constexpr int near{std::max(
        q::math::detail::engine::input_bits<V> + static_cast<int>(q::detail::grid_numerator(Ratio).bit_width())
          + static_cast<int>(q::detail::grid_denominator(Ratio).bit_width()),
        128)};
    };

    // tan of an angle with a factor of π, rounded once onto Out: Out where its range holds every value tan takes over
    // the angle's grid, else std::expected<Out, error>. pi_tan_exact is the exact engine alone.
    template <num_like Out, quantity_like QR>
    constexpr auto pi_tan_exact(const QR& q)
    {
      using V = typename QR::rep;
      namespace engine = q::math::detail::engine;
      constexpr grid_number f{magnitude_of(QR::reference.unit()).Ratio};
      static_assert(q::detail::fits_rational(f), "units: tan of an angle with a factor of pi - a 64-bit factor");
      using T = pi_tan_facts<f, V>;
      static_assert(!T::pole, "units: tan of an angle whose grid holds a pole (an odd multiple of 90°)");
      constexpr grid_int n{q::detail::grid_numerator(f)}, d{q::detail::grid_denominator(f)};
      const engine::pi_tan_core<engine::input_limbs<V>, T::kmax, T::near> core{
        engine::exact_input(q::detail::value_of(q)), static_cast<std::uint64_t>(n), static_cast<std::uint64_t>(d),
        false};
      if constexpr (stores_any_value<Out> || (lower_of<Out> <= -T::bound && T::bound <= upper_of<Out>))
        return q::math::detail::entry::anchoring::evaluate<Out>(core);
      else
        return q::math::detail::entry::anchoring::evaluate_checked<Out>(core);
    }
    template <num_like Out, quantity_like QR>
    constexpr auto pi_tan(const QR& q)
    {
      q::math::detail::entry::require_rounding<Out>();
#ifndef LIBQ_MATH_NO_FP
      static constexpr q::reference R{QR::reference}; // (static: the lambdas below name it)
      using V = typename QR::rep;
      return q::math::detail::entry::tiers<Out, pi_tan_fp<Out, R, V>, pi_dd<Out, R, V>>(
        [q](auto& r) -> bool
        {
          return pi_known<Out, pi_fn::tan, magnitude_of(R.unit()).Ratio>(q::detail::value_of(q), r);
        },
        [q](auto& r) -> bool { return pi_tan_double<Out, R, V>(q::detail::value_of(q), r); },
        [q](auto& r) -> bool { return pi_tan_pair<Out, R, V>(q::detail::value_of(q), r); },
        [q] { return pi_tan_exact<Out>(q); });
#else
      return pi_tan_exact<Out>(q);
#endif
    }

#ifndef LIBQ_MATH_NO_FP
    // The fast tiers of value_cast across π: x·(n/d)·π^±1 = (j·A)·c with c = π/B or 1/(π·B) (pi_scaled), and j·A a
    // double exactly. In double c is within 3·2^-53 of its value and the product within 2^-53 more, so y is within
    // 2^-50·|y|; with both as pairs it is within 2^-100·|y|.
    template <magnitude F, class V, num_like Out>
    inline bool pi_cast_double(const V& x, Out& out) noexcept
    {
      using S = pi_scaled<F.Ratio, V>;
      constexpr double b {static_cast<double>(S::b)}, pi{q::math::detail::fp::pi_double};
      constexpr double c {F.Pi == 1 ? pi / b : 1.0 / (pi * b)};
      const double     y {static_cast<double>(S::units(x) * S::a) * c};
      return q::math::detail::engine::fp_decide<Out>(y, 0x1p-50 * __builtin_fabs(y), out);
    }
    template <magnitude F, class V, num_like Out>
    inline bool pi_cast_pair(const V& x, Out& out) noexcept
    {
      namespace ddk = q::math::detail::dd;
      using S = pi_scaled<F.Ratio, V>;
      constexpr double  b {static_cast<double>(S::b)};
      constexpr ddk::dd pi{ddk::consts<ddk::dd>::Pi};
      constexpr ddk::dd c {F.Pi == 1 ? ddk::div(pi, ddk::dd{b, 0}) : ddk::div(ddk::dd{1, 0}, ddk::mul(pi, b))};
      const ddk::dd     y {ddk::mul(c, static_cast<double>(S::units(x) * S::a))};
      return q::math::detail::engine::dd_decide<Out>(y, 0x1p-100 * __builtin_fabs(y.Hi), out);
    }
#endif

    // x·(n/d)·π^±1 rounded once onto Out, exactly (the engine).
    template <magnitude F, num_like Out, quantity_like QR>
    constexpr Out pi_cast_exact(const QR& q)
    {
      namespace engine = q::math::detail::engine;
      using V          = typename QR::rep;
      using P          = pi_factor<F.Ratio>;
      using core       = engine::pi_scale_core<engine::input_limbs<V>, engine::in_mag<V> + P::n.bit_width() + 4, F.Pi,
                                               P::KF, engine::input_bits<V> + P::bits>;
      return q::math::detail::entry::anchoring::evaluate<Out>(P::template core<core>(q));
    }
  } // namespace detail

  // value_cast<U, Out>(q) across a pi factor (degree ↔ radian):
  // the exact x·r·π^±1, rounded once onto Out's grid under its rounding mode.
  template <auto U, num_like Out, quantity_like QR>
    requires detail::is_unit_tag_v<decltype(U)>
          && (!detail::exact_factor_v<detail::conversion_factor<QR::reference.unit(), decltype(U)::value>>)
  [[nodiscard]] constexpr auto value_cast(const QR& q)
  {
    constexpr q::reference R{QR::reference};
    constexpr q::unit_value u{decltype(U)::value};
    static constexpr magnitude f{detail::conversion_factor<R.unit(), u>}; // (static: the lambda below names it)
    static_assert(dimension_of(u) == dimension_of(R.unit()), "units: value_cast - the unit has another dimension");
    static_assert(f.Pi == 1 || f.Pi == -1, "units: value_cast - only a factor of pi or 1/pi rounds");
    q::math::detail::entry::require_rounding<Out>();
    constexpr reference to{R.kind(), R.kind_of(), R.derived(), u};
#ifndef LIBQ_MATH_NO_FP
    using V             = typename QR::rep;
    constexpr bool ints = detail::pi_scaled<f.Ratio, V>::ints;
    return detail::quantity_access::make<id<quantity_key<to, Out>>>(
      q::math::detail::entry::tiers<Out, ints && q::math::detail::engine::fp_output<Out>,
                                    ints && q::math::detail::engine::fp_tier_available
                                      && q::math::detail::engine::dd_output<Out>>(
        [q](auto& r) -> bool
        {
          namespace entry = q::math::detail::entry;
          return entry::known_attempt<Out, entry::zero_at_zero>(q::detail::value_of(q), r);
        },
        [q](auto& r) -> bool { return detail::pi_cast_double<f>(q::detail::value_of(q), r); },
        [q](auto& r) -> bool { return detail::pi_cast_pair<f>(q::detail::value_of(q), r); },
        [q] { return detail::pi_cast_exact<f, Out>(q); }));
#else
    return detail::quantity_access::make<id<quantity_key<to, Out>>>(detail::pi_cast_exact<f, Out>(q));
#endif
  }

  // With flags for the rounding or the range: value_cast<si::radian, Out>(q, round_floor).
  template <auto U, num_like Out, quantity_like QR, detail::store_flags Pol>
    requires detail::is_unit_tag_v<decltype(U)>
          && (!detail::exact_factor_v<detail::conversion_factor<QR::reference.unit(), decltype(U)::value>>)
  [[nodiscard]] constexpr auto value_cast(const QR& q, const Pol&)
  {
    using twin = detail::store_twin<Out, policy_of<Pol>>;
    const auto r{value_cast<U, typename twin::type>(q)};
    return detail::store_twin<detail::with_rep_t<std::remove_cvref_t<decltype(r)>, Out>, policy_of<Pol>>::back(r);
  }

  // value_cast<Q>(q) across a pi factor: into the quantity type Q, in its unit, rounded once onto its grid.
  template <class Q, quantity_like QR, class... Pol>
    requires quantity_like<Q> && detail::optional_flags<Pol...>
          && (dimension_of(Q::reference.unit()) == dimension_of(QR::reference.unit()))
          && (detail::kind_converts(QR::reference, Q::reference))
          && (!detail::exact_factor_v<detail::conversion_factor<QR::reference.unit(), Q::reference.unit()>>)
  [[nodiscard]] constexpr Q value_cast(const QR& q, const Pol&... pol)
  {
    constexpr unit_type<Q::reference.unit()> u{};
    return detail::quantity_access::make<Q>(q::detail::value_of(value_cast<u, typename Q::rep>(q, pol...)));
  }

  namespace detail
  {
    template <class X>
    using number_of_t = decltype(number_of(std::declval<const X&>()));

    // The math functions on quantities: each takes its arguments' numbers to the num function, by one of these rules,
    // and puts the result in its unit.
    namespace m = q::math::detail;
    enum class math_rule
    {
      none,
      same,   // abs, floor, ceil, round, trunc: in q's unit
      root2,  // sqrt: the unit's root (m² → m)
      root3,  // cbrt
      trig,   // sin, cos: of an angle in radians or with a factor of π; a number
      tan,    // tan: of an angle in radians; a number
      arc,    // asin, acos, atan: of a number; an angle in radians
      arc2,   // atan2: of two quantities that add; an angle in radians
      common, // hypot, gcd, lcm: of two quantities that add; in their common unit
      number, // exp … atanh, pow_base, pow: of numbers; a number
    };
    template <class F>
    inline constexpr math_rule rule_of = math_rule::none;
#define LIBQ_UNITS_RULE(F, rule)                         \
  template <>                                            \
  inline constexpr math_rule rule_of<F> = math_rule::rule;
    LIBQ_UNITS_RULE(m::abs_fn, same)
    LIBQ_UNITS_RULE(m::floor_fn, same)
    LIBQ_UNITS_RULE(m::ceil_fn, same)
    LIBQ_UNITS_RULE(m::round_fn, same)
    LIBQ_UNITS_RULE(m::trunc_fn, same)
    LIBQ_UNITS_RULE(m::entry::sqrt_fn, root2)
    LIBQ_UNITS_RULE(m::entry::cbrt_fn, root3)
    LIBQ_UNITS_RULE(m::entry::sin_fn, trig)
    LIBQ_UNITS_RULE(m::entry::cos_fn, trig)
    LIBQ_UNITS_RULE(m::entry::tan_fn, tan)
    LIBQ_UNITS_RULE(m::entry::asin_fn, arc)
    LIBQ_UNITS_RULE(m::entry::acos_fn, arc)
    LIBQ_UNITS_RULE(m::entry::atan_fn, arc)
    LIBQ_UNITS_RULE(m::entry::atan2_fn, arc2)
    LIBQ_UNITS_RULE(m::entry::hypot_fn, common)
    LIBQ_UNITS_RULE(m::gcd_fn, common)
    LIBQ_UNITS_RULE(m::lcm_fn, common)
    LIBQ_UNITS_RULE(m::entry::exp_fn, number)
    LIBQ_UNITS_RULE(m::entry::exp2_fn, number)
    LIBQ_UNITS_RULE(m::entry::log_fn, number)
    LIBQ_UNITS_RULE(m::entry::log2_fn, number)
    LIBQ_UNITS_RULE(m::entry::log10_fn, number)
    LIBQ_UNITS_RULE(m::entry::sinh_fn, number)
    LIBQ_UNITS_RULE(m::entry::cosh_fn, number)
    LIBQ_UNITS_RULE(m::entry::tanh_fn, number)
    LIBQ_UNITS_RULE(m::entry::asinh_fn, number)
    LIBQ_UNITS_RULE(m::entry::acosh_fn, number)
    LIBQ_UNITS_RULE(m::entry::atanh_fn, number)
    LIBQ_UNITS_RULE(m::entry::pow_fn, number)
#undef LIBQ_UNITS_RULE
    template <auto B>
    inline constexpr math_rule rule_of<m::entry::pow_base_fn<B>> = math_rule::number;

    // The output for specs S of a result in reference To (a quantity) or of a plain number (Number);
    // its number is the output of the numbers' kind NK.
    template <class O>
    struct rep_of
    {
      using type = typename O::rep;
    };
    template <class NK, bool Number, reference To, bool PiAngles = false>
    struct output_in
    {
      template <class N>
      using with = std::conditional_t<Number, N, id<quantity_key<To, N>>>;
      template <class S>
      struct out
      {
        using type = with<typename NK::template output<S>>;
      };
      template <class C>
      struct out<m::named<C>>
      {
        static consteval auto pick()
        {
          if constexpr (num_like<C>)
            return std::type_identity<with<C>>{};
          else
          {
            static_assert(!Number, "q::math: f<C>(q) - the result is a number: C is a num");
            static_assert(quantity_like<C>, "q::math: f<C>(q) - C is a quantity or its number");
            static_assert((C::reference.unit() == To.unit() && implicit_v<To, C::reference>)
                            || (PiAngles && pi_angle_output_v<C>),
                          "q::math: f<C>(q) - C's unit must be exactly the result's (or name only "
                          "the number); asin, acos, atan and atan2 also give an angle in a unit with a factor of pi");
            return std::type_identity<C>{};
          }
        }
        using type = typename decltype(pick())::type;
      };

      // The output's number: O itself, or its rep.
      template <class O>
      using number_t = typename std::conditional_t<Number, std::type_identity<O>, rep_of<O>>::type;
      template <class O, class V>
      static constexpr auto make(V&& v)
      {
        if constexpr (Number)
          return std::forward<V>(v);
        else
          return lift_to<O>(std::forward<V>(v));
      }
    };

    // Each rule: whether it takes the arguments (takes), the kind of their numbers (NK), whether the result is a plain
    // number or else its reference (number, to), and the specs the numbers' kind sees (number_spec).
    template <math_rule Rule, class F, class... Args>
    struct quantity_rule
    {
      static constexpr bool takes = false;
    };
    struct rule_base
    {
      template <class S>
      using number_spec = S;
    };

    template <math_rule Rule, class F, quantity_like Q>
      requires(Rule == math_rule::same || Rule == math_rule::root2 || Rule == math_rule::root3)
    struct quantity_rule<Rule, F, Q> : rule_base
    {
      static constexpr reference R{Q::reference};
      using NK = m::kind<F, 1, typename Q::rep>;
      static constexpr bool      takes  = NK::takes;
      static constexpr bool      number = false;
      static constexpr reference to     = Rule == math_rule::same  ? R
                                        : Rule == math_rule::root2 ? root_reference<R, 2>()
                                        : root_reference<R, 3>();
    };

    // An angle in radians: the number's function. With a factor of π (sin and cos):
    // reduced exactly by quarter turns, the result on the named notch.
    template <math_rule Rule, class F, quantity_like Q>
      requires(Rule == math_rule::trig || Rule == math_rule::tan)
    struct quantity_rule<Rule, F, Q>
    {
      static constexpr reference R{Q::reference};
      static_assert(radians_v<R> || pi_angle_v<R>,
                    "units: sin, cos and tan take an angle in radians, or in a unit with a factor of pi (°, a turn) - "
                    "value_cast<si::radian, Out>(q) first");
      using NK = m::kind<F, 1, typename Q::rep>;
      static constexpr bool      takes  = NK::takes;
      static constexpr bool      number = true;
      static constexpr reference to     = {};
      template <class S>
      struct spec
      {
        using type = S;
      };
      template <m::out_spec S>
      struct spec<m::specs<S>>
      {
        static_assert(radians_v<R> || Rule == math_rule::trig,
                      "units: tan of an angle with a factor of pi (°, a turn) - name the result: tan<C>(q), C a number "
                      "whose range holds the tangent over the angle's grid (else an expected)");
        static_assert(radians_v<R> || S.HasNotch,
                      "units: sin and cos of an angle with a factor of pi (°, a turn) - name the result's notch: "
                      "sin<per<K>>(q)");
        using type = m::specs<S>;
      };
      template <class S>
      using number_spec = typename spec<S>::type;
    };

    // A number: an angle in radians.
    template <class F, class X>
    struct quantity_rule<math_rule::arc, F, X> : rule_base
    {
      using NK = m::kind<F, 1, number_of_t<X>>;
      static constexpr bool      takes  = NK::takes;
      static constexpr bool      number = false;
      static constexpr reference to     = radian_reference;
    };

    // Two quantities that add, in their common unit: an angle in radians (atan2), or in that unit (hypot).
    // (Two that do not add take nothing, and form no common unit: the deleted overloads below say why.)
    template <class F, class QA, class QB, bool = common_rescalable<QA, QB>>
    struct common_rule
    {
      using NK = m::kind<F, 0>;
      static constexpr reference to = {};
    };
    template <class F, class QA, class QB>
    struct common_rule<F, QA, QB, true>
    {
      using NK = m::kind<F, 1, common_number_t<QA, QB>, common_number_t<QB, QA>>;
      static constexpr reference to = sum_reference<QA::reference, QB::reference>();
    };
    template <math_rule Rule, class F, quantity_like QA, quantity_like QB>
      requires(Rule == math_rule::arc2 || Rule == math_rule::common)
    struct quantity_rule<Rule, F, QA, QB> : rule_base
    {
      using C  = common_rule<F, QA, QB>;
      using NK = typename C::NK;
      static constexpr bool      takes  = NK::takes;
      static constexpr bool      number = false;
      static constexpr reference to     = Rule == math_rule::arc2 ? radian_reference : C::to;
    };

    // Numbers (nums or dimensionless quantities): a number.
    template <class F, class... X>
    struct quantity_rule<math_rule::number, F, X...> : rule_base
    {
      using NK = m::kind<F, 1, number_of_t<X>...>;
      static constexpr bool      takes  = NK::takes;
      static constexpr bool      number = true;
      static constexpr reference to     = {};
    };
  } // namespace detail
} // namespace q

namespace q::math::detail
{
  // A quantity's rank: 2, or 3 when its unit holds a blade (a part of a multivector, which exp takes:
  // units/detail/geoalg_exp.hpp).
  template <class T>
    requires q::quantity_like<T>
  inline constexpr int kind_rank<T> = q::detail::has_blade(dimension_of(T::reference.unit())) ? 3 : 2;

  // Quantities: the rule of F.
  template <class F, class... Args>
  struct kind<F, 2, Args...>
  {
    using rule = q::detail::quantity_rule<q::detail::rule_of<F>, F, Args...>;
    static constexpr bool takes = rule::takes;
    using io = q::detail::output_in<typename rule::NK, rule::number, rule::to,
                                      q::detail::rule_of<F> == q::detail::math_rule::arc
                                        || q::detail::rule_of<F> == q::detail::math_rule::arc2>;

    template <class S>
    using output = typename io::template out<typename rule::template number_spec<S>>::type;

    template <class O>
    [[gnu::always_inline]] static constexpr auto eval(const Args&... x)
    {
      using NO = typename io::template number_t<O>;
      return dispatch<O, false>([](const auto&... n) { return F::template eval<NO>(n...); }, x...);
    }

    // A named output f<C>(q): the numbers' kind decides it
    // (C itself, or an expected where the result can miss C), lifted to the quantity.
    template <class O>
    [[gnu::always_inline]] static constexpr auto eval_named(const Args&... x)
    {
      using NO = typename io::template number_t<O>;
      return dispatch<O, true>(
        [](const auto&... n) { return detail::eval_named<F, NO, std::remove_cvref_t<decltype(n)>...>(n...); }, x...);
    }

  private:
    // The rule's dispatch: call on the quantities' numbers, lifted to O, or a π form of an angle input
    // (sin and cos always, and for a named output tan and the arcs into a π angle).
    template <class O, bool Named, class Call>
    [[gnu::always_inline]] static constexpr auto dispatch(Call call, const Args&... x)
    {
      using NO = typename io::template number_t<O>;
      constexpr auto r{q::detail::rule_of<F>};
      if constexpr (r == q::detail::math_rule::trig || r == q::detail::math_rule::tan)
      {
        constexpr q::reference R{Args...[0]::reference};
        if constexpr (q::detail::radians_v<R>)
          return call(q::detail::value_of(x...[0]));
        else if constexpr (Named && r == q::detail::math_rule::tan) // one rounding, an expected if NO misses
          return q::detail::pi_tan<NO>(x...[0]);
        else // the pi-scaled engine, into NO
          return q::detail::pi_trig<NO, std::same_as<F, entry::cos_fn>>(x...[0]);
      }
      else if constexpr (r == q::detail::math_rule::arc2 || r == q::detail::math_rule::common)
      {
        constexpr q::reference A{Args...[0]::reference}, B{Args...[1]::reference};
        if constexpr (Named && r == q::detail::math_rule::arc2 && q::detail::pi_angle_output_v<O>)
          return q::detail::pi_arc<F, O>(q::detail::in_common_unit<A, B>(x...[0]),
                                           q::detail::in_common_unit<A, B>(x...[1]));
        else
          return io::template make<O>(
            call(q::detail::in_common_unit<A, B>(x...[0]), q::detail::in_common_unit<A, B>(x...[1])));
      }
      else if constexpr (Named && r == q::detail::math_rule::arc && q::detail::pi_angle_output_v<O>)
        return q::detail::pi_arc<F, O>(q::detail::number_of(x...[0]));
      else if constexpr (r == q::detail::math_rule::arc || r == q::detail::math_rule::number)
        return io::template make<O>(call(q::detail::number_of(x)...));
      else
        return io::template make<O>(call(q::detail::value_of(x)...));
    }
  };
} // namespace q::math::detail

namespace q::math
{
  // atan2, hypot, gcd and lcm of two quantities that do not add (another dimension or kind, no common unit).
#define LIBQ_UNITS_COMMON_DELETED(fn)                                                                         \
  template <auto... Spec, q::quantity_like QA, q::quantity_like QB>                                           \
    requires(q::detail::sum_diagnosed<QA::reference, QB::reference>())                                        \
  void fn(const QA&, const QB&) = delete ("units: " #fn " takes two quantities that add - one dimension and " \
                                          "kind, a common unit");
  LIBQ_UNITS_COMMON_DELETED(atan2)
  LIBQ_UNITS_COMMON_DELETED(hypot)
  LIBQ_UNITS_COMMON_DELETED(gcd)
  LIBQ_UNITS_COMMON_DELETED(lcm)
#undef LIBQ_UNITS_COMMON_DELETED
} // namespace q::math

// exp, log and sqrt of multivectors.
#include <q/units/detail/geoalg_exp.hpp>
#include <q/units/detail/geoalg_exp_center.hpp>
#include <q/units/detail/geoalg_log.hpp>
#include <q/units/detail/geoalg_log_center.hpp>

#endif // LIBQ_UNITS_MATH_HPP
