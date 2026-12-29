// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// math::exp(x) where parts of x commute: e₁e₂ + e₃e₄, a rotor of 4-D space, a boost with a rotation, a screw motion.
// Internal: include <q/units/math.hpp>.
//
// Let I be a blade that commutes with every part, and x = a + y, a = a₀ + a₁ I. When y·y = -(z₀ + z₁ I) for every value
// of Domain, the closed form of geoalg_exp.hpp holds with numbers u₀ + u₁ I in place of real ones:
//   exp(x) = e^a · (C(z) + S(z)·y),   C(z) = Σ (-z)ⁿ/(2n)!,   S(z) = Σ (-z)ⁿ/(2n+1)!
// These numbers commute, whether I·I is -1 (complex numbers), +1 or 0 (dual numbers). C and S come from their series at
// z/4ᵐ and m doublings, C(4z) = 2C² - 1 and S(4z) = S·C, which need no root and no case for the sign of z.
// At run time the closed forms come first, in double-double (geoalg_center_num.hpp); the parts whose rounding they leave
// open, and constant evaluation, take the integer path. Each path computes the values once per call for all parts.
#ifndef LIBQ_UNITS_DETAIL_GEOALG_EXP_CENTER_HPP
#define LIBQ_UNITS_DETAIL_GEOALG_EXP_CENTER_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/geoalg_center_num.hpp>
#include <q/units/detail/geoalg_exp.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <optional>
#include <tuple>
#include <utility>
#include <vector>

namespace q::detail::gaexp
{
  // The dimension of the blade A·B, canonical.
  consteval dimension blade_product(const dimension& a, const dimension& b)
  {
    blade x = blade_of(a);
    blade_mul(x, blade_of(b));
    unit_value u{};
    for (const base_dimension_def* v : x)
      unit_add(u, unit_atom{v->Vector, 0, 1});
    return dimension_of(u);
  }
  consteval bool blades_commute(const dimension& a, const dimension& b)
  {
    return blade_sign(a, b) + blade_sign(b, a) != 0;
  }

  // Where part B of the result comes from: B = 1, B = I, or B a blade of y or of I·y, whose coefficients there are
  // x's part Own (if any), and x's part Moved with the sign of I·Bₘ = ±B.
  struct center_part
  {
    enum class kind : unsigned char { zero, scalar, center, blade };
    kind        Kind {kind::zero};
    bool        HasOwn{false}, HasMoved{false};
    std::size_t Own{0}, Moved{0};
    int         Sign{1}; // of I·Bₘ
  };

  template <class Domain>
  struct center_facts
  {
    using D  = domain_facts<Domain>;
    using DP = typename D::DP;
    static constexpr std::size_t ND    = D::ND;
    static constexpr const auto& ddims = D::ddims;
    template <std::size_t P>
    using number = num_t<std::tuple_element_t<P, DP>>;

    // The blade I: the product of two parts that commute, or one of them; the last in blade order that serves,
    // so that it is the same one for a type with fewer blades of the same algebra.
    static constexpr std::optional<dimension> found = []
    {
      std::optional<dimension> best;
      const auto serves = [](const dimension& c)
      {
        if (!has_blade(c))
          return false;
        for (std::size_t i = 0; i < ND; ++i)
        {
          if (!has_blade(ddims[i]) || blade_equal(ddims[i], c))
            continue;
          // (A null vector in both: the product is 0, as I·B then adds nothing.)
          if (blade_sign(c, ddims[i]) != blade_sign(ddims[i], c))
            return false;
          for (std::size_t j = i + 1; j < ND; ++j)
            if (has_blade(ddims[j]) && !blade_equal(ddims[j], c) && blades_commute(ddims[i], ddims[j])
                && !blade_equal(blade_product(ddims[i], ddims[j]), c))
              return false;
        }
        return true;
      };
      const auto offer = [&](const dimension& c)
      {
        if (serves(c) && (!best || blade_less(*best, c)))
          best = c;
      };
      for (std::size_t i = 0; i < ND; ++i)
        for (std::size_t j = i + 1; j < ND; ++j)
          if (has_blade(ddims[i]) && has_blade(ddims[j]) && blades_commute(ddims[i], ddims[j]))
          {
            offer(ddims[i]);
            offer(ddims[j]);
            offer(blade_product(ddims[i], ddims[j]));
          }
      return best;
    }();
    static constexpr bool takes = !D::closed && found.has_value()
                               && std::ranges::all_of(ddims, [](const dimension& d) { return geometric_only(d); });
  };

  // What the type says of x, once I is known.
  template <class Domain>
  struct center_domain : center_facts<Domain>
  {
    using C = center_facts<Domain>;
    using C::ND, C::ddims;
    using typename C::DP;
    static constexpr dimension I     = *C::found;
    static constexpr int       Sigma = blade_square(I);
    static constexpr auto      role  = [] // of x's parts
    {
      std::array<center_part::kind, ND> r{};
      for (std::size_t i = 0; i < ND; ++i)
        r[i] = !has_blade(ddims[i])        ? center_part::kind::scalar
             : blade_equal(ddims[i], I) ? center_part::kind::center
                                        : center_part::kind::blade;
      return r;
    }();
    static constexpr std::optional<std::size_t> index_of(center_part::kind k)
    {
      for (std::size_t i = 0; i < ND; ++i)
        if (role[i] == k)
          return i;
      return std::nullopt;
    }
    static constexpr std::optional<std::size_t> scalar_at = index_of(center_part::kind::scalar);
    static constexpr std::optional<std::size_t> center_at = index_of(center_part::kind::center);

    // The blades of the result, in order: 1, I, y's and those of I·y.
    static consteval auto closure()
    {
      std::vector<dimension> r{dim_one, I};
      for (std::size_t i = 0; i < ND; ++i)
        if (role[i] == center_part::kind::blade)
        {
          r.push_back(ddims[i]);
          if (blade_sign(I, ddims[i]) != 0)
            r.push_back(blade_product(I, ddims[i]));
        }
      std::ranges::sort(r, [](const dimension& a, const dimension& b) { return blade_less(a, b); });
      const auto same =
        std::ranges::unique(r, [](const dimension& a, const dimension& b) { return blade_equal(a, b); });
      r.erase(same.begin(), same.end());
      return r;
    }
    static constexpr std::size_t NR    = closure().size();
    static constexpr auto        rdims = []
    {
      std::array<dimension, NR> r{};
      std::ranges::copy(closure(), r.begin());
      return r;
    }();
    // Where the part of blade b comes from.
    static consteval center_part source(const dimension& b)
    {
      using enum center_part::kind;
      center_part p{};
      if (!has_blade(b))
        p.Kind = scalar;
      else if (blade_equal(b, I))
        p.Kind = center;
      else
        for (std::size_t i = 0; i < ND; ++i)
          if (role[i] == blade)
          {
            if (blade_equal(b, ddims[i]))
            {
              p.Kind   = blade;
              p.HasOwn = true;
              p.Own    = i;
            }
            if (const int s{blade_sign(I, ddims[i])}; s != 0 && blade_equal(b, blade_product(I, ddims[i])))
            {
              p.Kind     = blade;
              p.HasMoved = true;
              p.Moved    = i;
              p.Sign     = s;
            }
          }
      return p;
    }
    // The signs of x's parts against their canonical blades, and the largest magnitude of each.
    static constexpr auto dsign = []<std::size_t... P>(std::index_sequence<P...>)
    {
      return std::array<int, ND>{part_sign<std::tuple_element_t<P, DP>>()...};
    }(std::make_index_sequence<ND>{});
    static constexpr auto most = []<std::size_t... P>(std::index_sequence<P...>)
    {
      return std::array<double, ND>{max_abs<typename C::template number<P>>...};
    }(std::make_index_sequence<ND>{});

    // Bounds. Let every basis vector that squares to ±1 be a unitary matrix. A blade squaring to -1 is then skew,
    // and one squaring to +1 Hermitian, so |e^x| ≤ e^grow, grow = a₀ + Σ |xᵦ| over the blades squaring to +1;
    // a part is at most that. A part with d null vectors is a sum over 1 to d factors with one:
    // at most e^grow·Σ nullᵏ/k!, k = 1 … d, null = Σ |xᵦ| over the null blades.
    static constexpr double lead = [] // the largest a₀, if above 0
    {
      if constexpr (scalar_at)
        return std::max(0.0, static_cast<double>(upper_of<typename C::template number<*scalar_at>>));
      else
        return 0.0;
    }();
    static consteval double sum_of(int square, bool with_center)
    {
      double s{0};
      for (std::size_t i = 0; i < ND; ++i)
        if (role[i] != center_part::kind::scalar && (with_center || role[i] == center_part::kind::blade)
            && blade_square(ddims[i]) == square)
          s += most[i];
      return s * (1 + 0x1p-40);
    }
    static constexpr double grow = lead + sum_of(1, true), null = sum_of(0, true);
    static consteval double bound(const dimension& b)
    {
      int d{0};
      for (const base_dimension_def* v : blade_of(b))
        d += v->Rule.Square == 0;
      double t{1}, s{d == 0 ? 1.0 : 0.0};
      for (int k = 1; k <= d; ++k)
      {
        t *= null / k;
        s += t;
      }
      return (d == 0 ? 1.0 : s * (1 + 0x1p-40)) * (grow == 0 ? 1.0 : exp_upper(grow));
    }

    // x's parts over one denominator: n/Q with |n| < 2^NBits. Unit divides every value of every part;
    // it is 0 where a part has neither a notch nor a single value.
    template <class V>
    static constexpr bool constant = lower_of<V> == upper_of<V>;
    static constexpr grid_number unit = []<std::size_t... P>(std::index_sequence<P...>)
    {
      if constexpr (!((constant<typename C::template number<P>> || notched<typename C::template number<P>>) && ...))
        return grid_number{0};
      else
      {
        grid_number g{0};
        for (const grid_number& n : {(constant<typename C::template number<P>>
                                        ? grid_number{0} : notch_of<typename C::template number<P>>)...,
                                     lower_of<typename C::template number<P>>...})
          if (n != 0)
            g = g == 0 ? n : gcd(g, n);
        return g == 0 ? grid_number{1} : g;
      }
    }(std::make_index_sequence<ND>{});
    static constexpr int QBits = []<std::size_t... P>(std::index_sequence<P...>)
    {
      if constexpr (unit != 0)
        return grid_bits(grid_denominator(unit));
      else
        return (eng::input_den_bits<typename C::template number<P>> + ...);
    }(std::make_index_sequence<ND>{});
    static constexpr int NBits = []<std::size_t... P>(std::index_sequence<P...>)
    {
      return QBits + std::max({eng::in_mag<typename C::template number<P>>...}) + 1;
    }(std::make_index_sequence<ND>{});
    // The limbs of the exact cases' products.
    static constexpr std::size_t E = limbs_for_bits(4 * NBits + 2 * std::bit_width(ND) + 8);
  };

  // The integer path: x's parts exactly, and the result's parts from them.
  template <class F>
  struct center_core
  {
    using facts = F;
    static constexpr std::size_t E = F::E;
    using Z = wide_sint<E>;
    std::array<Z, F::ND> N; // x's parts against their canonical blades, over Q
    Z                    Q;
    Z                    Z0, Z1; // z over Q²

    struct known_denominator
    {
      static consteval grid_int value() { return grid_denominator(F::unit); }
    };
    constexpr auto over_q() const { return center_denominator<known_denominator, 1, F::unit != 0, Z>{Q}; }
    constexpr auto over_q2() const { return center_denominator<known_denominator, 2, F::unit != 0, Z>{Q * Q}; }

    constexpr explicit center_core(const typename F::DP& px)
    {
      if constexpr (F::unit != 0)
      {
        static constexpr Z denominator{eng::exact_of<E>(grid_number{grid_denominator(F::unit)}).Num};
        Q = denominator;
        for_index<F::ND>(
          [&]<std::size_t P>()
          {
            using V = typename F::template number<P>;
            const V& v{number_of_part(std::get<P>(px))};
            if constexpr (notched<V> && !rational_storage<V> && ::q::detail::anchored<V> && eng::index_bits<V> <= 63)
            {
              constexpr Z step{eng::exact_of<E>(notch_of<V> * grid_number{grid_denominator(F::unit)}).Num};
              N[P] = Z{value_index<std::int64_t>(v)} * (F::dsign[P] < 0 ? -step : step);
            }
            else
            {
              const auto r{exact_widened<E>(v, F::dsign[P])};
              N[P] = r.Num * (Q / r.Den);
            }
          });
      }
      else
      {
        std::array<wide_rational<E>, F::ND> r{};
        for_index<F::ND>(
          [&]<std::size_t P>() { r[P] = exact_widened<E>(number_of_part(std::get<P>(px)), F::dsign[P]); });
        Q = Z{1};
        for (std::size_t i = 0; i < F::ND; ++i)
          Q = Q * r[i].Den;
        for (std::size_t i = 0; i < F::ND; ++i)
          N[i] = r[i].Num * (Q / r[i].Den);
      }
      Z0 = Z1 = Z{0};
      for_index<F::ND>(
        [&]<std::size_t A>()
        {
          if constexpr (F::role[A] == center_part::kind::blade)
          {
            constexpr int s{blade_square(F::ddims[A])};
            Z0 = Z0 + Z{-s} * N[A] * N[A];
            for_index<A>(
              [&]<std::size_t B>()
              {
                if constexpr (F::role[B] == center_part::kind::blade && blades_commute(F::ddims[A], F::ddims[B]))
                {
                  constexpr int t{-2 * blade_sign(F::ddims[A], F::ddims[B])};
                  Z1 = Z1 + Z{t} * N[A] * N[B];
                }
              });
          }
        });
    }
    constexpr Z a0() const
    {
      if constexpr (F::scalar_at)
        return N[*F::scalar_at];
      else
        return Z{0};
    }
    constexpr Z a1() const
    {
      if constexpr (F::center_at)
        return N[*F::center_at];
      else
        return Z{0};
    }
    // The coefficients of blade P in y and in I·y.
    template <center_part P>
    constexpr Z own() const
    {
      if constexpr (P.HasOwn)
        return N[P.Own];
      else
        return Z{0};
    }
    template <center_part P>
    constexpr Z moved() const
    {
      if constexpr (P.HasMoved)
        return P.Sign < 0 ? -N[P.Moved] : N[P.Moved];
      else
        return Z{0};
    }

    // Nothing at I in a and z, so the function is the real one, with C₁ = G₁ = 0 exactly.
    constexpr bool real() const { return a1().is_zero() && Z1.is_zero(); }

    // Part P of C + G·y: y's coefficient of its blade with G₀, and that of I·y with G₁.
    template <center_part P, class B>
    constexpr B part_of(const center_values<B>& v) const
    {
      if constexpr (P.Kind == center_part::kind::scalar)
        return v.C0;
      else if constexpr (P.Kind == center_part::kind::center)
        return v.C1;
      else if constexpr (!P.HasMoved)
        return B::of(own<P>(), over_q()) * v.G0;
      else if constexpr (!P.HasOwn)
        return B::of(moved<P>(), over_q()) * v.G1;
      else
        return B::of(own<P>(), over_q()) * v.G0 + B::of(moved<P>(), over_q()) * v.G1;
    }

    // The rational parts; every other one is transcendental. By Lindemann and Weierstrass, exponentials of distinct
    // algebraic numbers are linearly independent over them. A part is a sum of terms with e^(a ± √-z), over the values
    // ±1 or ±i of I, so it is rational only where the terms with an exponent other than 0 cancel. Besides the value 0,
    // and x with no exponent but 0, that leaves the cases where one exponent is 0 and the terms with 2a₀ cancel.
    template <center_part P>
    constexpr std::optional<wide_rational<E>> exact() const
    {
      using result = std::optional<wide_rational<E>>;
      const auto ratio = [](Z n, Z d) { return d < Z{0} ? result{{-n, -d}} : result{{n, d}}; };
      const Z    A0{a0()}, A1{a1()}, zero{0}, two{2};
      const result none{std::nullopt}, nil{ratio(zero, Z{1})};
      if constexpr (P.Kind == center_part::kind::scalar)
        return A0 == zero && Z0 == zero && (F::Sigma == 0 || (A1 == zero && Z1 == zero)) ? ratio(Z{1}, Z{1}) : none;
      else if constexpr (P.Kind == center_part::kind::center)
      {
        if (A1 == zero && Z1 == zero)
          return nil;
        if constexpr (F::Sigma == 0)
        {
          if (Z0 == zero) // e^a₀·(a₁ - z₁/2)
          {
            const Z n{two * A1 * Q - Z1};
            return n == zero ? nil : A0 == zero ? ratio(n, two * Q * Q) : none;
          }
          if (A0 != zero && Z0 == -(A0 * A0) && Z1 == two * A0 * A1)
            return ratio(A1, Q);
        }
        return none;
      }
      else
      {
        const Z w0{own<P>()}, w1{moved<P>()};
        if (w0 == zero && w1 == zero)
          return nil;
        if constexpr (F::Sigma != 0)
        {
          if (A1 == zero && Z1 == zero) // e^a₀·S(z₀)·w₀
            return w0 == zero ? nil : A0 == zero && Z0 == zero ? ratio(w0, Q) : none;
          if constexpr (F::Sigma > 0) // half the sum of the values at I = 1 and I = -1
            for (const Z& e : {Z{1}, Z{-1}})
            {
              const Z u{w0 + e * w1}, v{w0 - e * w1}, a{A0 + e * A1}, b{A0 - e * A1}, z{Z0 + e * Z1}, t{Z0 - e * Z1};
              if (v == zero && a == zero && z == zero)
                return ratio(u, two * Q);
              if (t == zero && a != zero && z == -(a * a) && b == two * a && u * Q == -(two * a * v))
                return ratio(v, two * Q);
            }
          return none;
        }
        else if (Z0 == zero) // e^a₀·(w₀ + w₁·(a₁ - z₁/6))
        {
          const Z six{6}, n{six * w0 * Q * Q + w1 * (six * A1 * Q - Z1)};
          return n == zero ? nil : A0 == zero ? ratio(n, six * Q * Q * Q) : none;
        }
        else // e^a₀·(h·S(z₀) + g·C(z₀)), g = w₁·z₁/(2·z₀), h = w₀ + w₁·a₁ - g
        {
          const Z g{Q * w1 * Z1}, h{two * Z0 * (w0 * Q + w1 * A1) - g}; // over 2·Q²·Z₀
          if (g == zero && h == zero)
            return nil;
          if (A0 != zero && Z0 == -(A0 * A0) && h * Q == -(g * A0))
            return ratio(w1 * Z1, two * Q * Z0);
          return none;
        }
      }
    }

    // Sizes: e^a₀ < 2^KE, |C|, |S| and their products with e^(a₁ I) ≤ 2^H, a part of x < 2^MagX, and the doublings.
    static constexpr int KE  {static_cast<int>(F::lead * 1.4427) + 3};
    static constexpr int MagX{F::NBits - F::QBits};
    static constexpr double sum_y{F::sum_of(1, false) + F::sum_of(0, false) + F::sum_of(-1, false)};
    static constexpr double max_a1 = []
    {
      if constexpr (F::center_at)
        return F::most[*F::center_at];
      else
        return 0.0;
    }();
    static constexpr int  log2_up(double x) // of x ≥ 1
    {
      int n{0};
      for (; x > 1; x *= 0.5)
        ++n;
      return n;
    }
    static constexpr int H{static_cast<int>((F::grow - F::lead) * 1.4427) + 4
                           + (F::Sigma == 0 ? log2_up(1 + sum_y * sum_y) + log2_up(1 + max_a1) : 0)};
    static constexpr int ZBits{log2_up(1 + std::max(sum_y * sum_y, max_a1 * max_a1)) + 1};
    static constexpr int Doublings{ZBits / 2 + 2};
    static constexpr int deep_extra{std::max(eng::deep_scaled(MagX, 1443), 4 * F::NBits)};

    static constexpr double one{::q::detail::ldexp(1.0, -H)}; // a unit of the scale S, in units of 2^H

    // u₀ + u₁ I at scale S within Error, and a bound of its size (the norm below), both in units of 2^H.
    template <std::size_t K>
    struct pair
    {
      wide_sint<K> U0, U1;
      double       Error, Size;
    };
    // The size of a number u₀ + u₁ I, submultiplicative: |u₀ + i u₁| for I² = -1, else |u₀| + |u₁|. Rounded up.
    template <int S, std::size_t K>
    static constexpr double size_of(const wide_sint<K>& a, const wide_sint<K>& b)
    {
      const auto size = [](const wide_sint<K>& v)
      {
        const wide_uint<K> m {eng::magnitude(v)};
        const int          sh{std::max(bit_width_of(m) - 52, 0)};
        return ::q::detail::ldexp(static_cast<double>((m >> sh).Word[0] + 1), sh - S - H);
      };
      const double x{size(a)}, y{size(b)};
      return (F::Sigma < 0 ? std::max(x, y) + 0.4143 * std::min(x, y) : x + y) * (1 + 0x1p-50);
    }
    // (u₀, u₁) times (v₀, v₁), each within 2 of the product.
    template <int S, std::size_t K>
    static constexpr std::array<wide_sint<K>, 2> product(const wide_sint<K>& u0, const wide_sint<K>& u1,
                                                         const wide_sint<K>& v0, const wide_sint<K>& v1)
    {
      using I = wide_sint<K>;
      I u{eng::mul_q(u0, v0, S)};
      if constexpr (F::Sigma != 0)
      {
        const I w{eng::mul_q(u1, v1, S)};
        u = F::Sigma < 0 ? u - w : u + w;
      }
      return {u, eng::mul_q(u0, v1, S) + eng::mul_q(u1, v0, S)};
    }
    template <int S, std::size_t K>
    static constexpr pair<K> times(const pair<K>& a, const pair<K>& b)
    {
      const auto [u, v]{product<S>(a.U0, a.U1, b.U0, b.U1)};
      return {u, v,
              (::q::detail::ldexp(a.Error * b.Size + b.Error * a.Size, H) + ::q::detail::ldexp(a.Error * b.Error, H - S)
               + 4 * one) * (1 + 0x1p-48),
              size_of<S>(u, v)};
    }
    // C(z) and S(z) for z₀ + z₁ I at scale S, z₀ and z₁ within ½.
    template <int S, std::size_t K>
    struct cos_sin
    {
      pair<K> C, S1;
    };
    template <int S, std::size_t K>
    static constexpr cos_sin<S, K> cos_sin_of(wide_sint<K> z0, wide_sint<K> z1)
    {
      using I = wide_sint<K>;
      // z/4ᵐ of size at most ¼: z₀, z₁ < 2^b add to less than 2^(b + 1).
      const int b{std::max(bit_width_of(eng::magnitude(z0)), bit_width_of(eng::magnitude(z1))) - S};
      int       m{b > -3 ? (b + 4) / 2 : 0};
      z0 = eng::round_shift(z0, 2 * m);
      z1 = eng::round_shift(z1, 2 * m);
      // Within 1 each now, and the coefficients within 2: the sums are within 12, as each step takes at most ¼ of the
      // error before it, and adds its product's.
      constexpr int terms = []
      {
        int  n{1};
        for (double bits{0}; bits < S + 2; ++n)
          bits += 2 + std::bit_width(static_cast<unsigned>((2 * n - 1) * (2 * n))) - 1;
        return n;
      }();
      static constexpr auto coefficients = []
      {
        std::array<I, 2 * terms + 2> r{};
        r[0] = eng::one_q<K>(S);
        for (std::size_t n = 1; n < r.size(); ++n)
          r[n] = r[n - 1] / I{static_cast<int>(n)};
        return r;
      }();
      const auto sum = [&](std::size_t odd)
      {
        std::array<I, 2> p{coefficients[2 * terms + odd], I{0}};
        for (std::size_t n = terms; n-- > 0;)
        {
          p    = product<S>(p[0], p[1], z0, z1);
          p[0] = coefficients[2 * n + odd] - p[0];
          p[1] = -p[1];
        }
        return pair<K>{p[0], p[1], 12 * one, size_of<S>(p[0], p[1])};
      };
      cos_sin<S, K> r{sum(0), sum(1)};
      for (; m > 0; --m)
      {
        r.S1 = times<S>(r.S1, r.C);
        pair<K> c{times<S>(r.C, r.C)};
        c.U0 = (c.U0 << 1) - eng::one_q<K>(S);
        c.U1 = c.U1 << 1;
        r.C  = {c.U0, c.U1, 2 * c.Error, size_of<S>(c.U0, c.U1)};
      }
      return r;
    }

#ifndef LIBQ_MATH_NO_FP
    // The fast path's values, from the closed forms: C(z) = cos √z and S(z) = sin √z/√z. For |z| ≤ 1/16, where these
    // lose digits, S and S′ come from their series, and C = S + 2z·S′. The first term left out is below 2^-110.
    static constexpr int  last{10};
    static constexpr auto series = [] // 1/(2n + 1)!, within 32U²·n
    {
      std::array<ddk::dd, last + 1> r{ddk::dd{1, 0}};
      for (int n = 1; n <= last; ++n)
        r[n] = ddk::div(r[n - 1], ddk::dd{2.0 * n * (2 * n + 1), 0});
      return r;
    }();
    template <class N>
    struct near_zero
    {
      N S, D; // at t = -z: Σ tⁿ/(2n + 1)! and its derivative, -S′(z)
    };
    template <class B, class N>
    static near_zero<N> near_zero_of(const N& t)
    {
      const auto term = [](int n, double factor)
      {
        const ddk::dd c{ddk::mul(series[n], factor)};
        return N{B{c, (32 * n + 9) * fpk::unit_roundoff2 * c.Hi + 0x1p-110}};
      };
      N s{term(last, 1)}, d{term(last, last)};
      for (int n = last - 1; n >= 0; --n)
      {
        s = s * t + term(n, 1);
        if (n > 0)
          d = d * t + term(n, n);
      }
      return {s, d};
    }
    template <class B>
    struct real_values
    {
      B C, S, D; // D = S′, where it is asked for
    };
    template <bool Slope, class B>
    static real_values<B> real_formula(const B& z)
    {
      if (z.size() <= 0x1p-4)
      {
        const auto [s, d]{near_zero_of<B>(-z)};
        return {s - (d * z).twice(), s, -d};
      }
      real_values<B> r;
      if (z.negative())
      {
        const B root{sqrt(-z)}, e{exp(root)}, f{B::one() / e};
        r.C = (e + f).half();
        r.S = (e - f).half() / root;
      }
      else
      {
        const B    root{sqrt(z)};
        const auto [c, s]{cos_and_sin(root)};
        r.C = c;
        r.S = s / root;
      }
      if constexpr (Slope)
        r.D = (r.C - r.S) / z.twice();
      return r;
    }
    template <class B>
    static complex_ball<B> complex_exp(const complex_ball<B>& a)
    {
      const B    e{exp(a.Re)};
      const auto [c, s]{cos_and_sin(a.Im)};
      return {e * c, e * s};
    }
    template <class B>
    center_values<B> formula() const
    {
      if (real())
      {
        const B    ea{exp(B::of(a0(), over_q()))};
        const auto r {real_formula<false>(B::of(Z0, over_q2()))};
        return {ea * r.C, {}, ea * r.S, {}};
      }
      if constexpr (F::Sigma > 0) // the values at I = 1 and I = -1
      {
        const auto at = [&](int e) -> std::array<B, 2>
        {
          const B    ea{exp(B::of(a0() + Z{e} * a1(), over_q()))};
          const auto r {real_formula<false>(B::of(Z0 + Z{e} * Z1, over_q2()))};
          return {ea * r.C, ea * r.S};
        };
        const auto p{at(1)}, n{at(-1)};
        return {(p[0] + n[0]).half(), (p[0] - n[0]).half(), (p[1] + n[1]).half(), (p[1] - n[1]).half()};
      }
      else if constexpr (F::Sigma == 0) // the value at I = 0 and its derivative: C′ = -S/2
      {
        const B    ea{exp(B::of(a0(), over_q()))}, a{B::of(a1(), over_q())}, z{B::of(Z1, over_q2())};
        const auto r {real_formula<true>(B::of(Z0, over_q2()))};
        return {ea * r.C, ea * (r.C * a - (r.S * z).half()), ea * r.S, ea * (r.S * a + r.D * z)};
      }
      else // complex numbers: the sum and the difference of e^(a ± √-z)
      {
        using CB = complex_ball<B>;
        const CB a{B::of(a0(), over_q()), B::of(a1(), over_q())}, t{B::of(-Z0, over_q2()), B::of(-Z1, over_q2())};
        CB       c, g;
        if (t.Re.size() + t.Im.size() <= 0x1p-4)
        {
          const auto [s, d]{near_zero_of<B>(t)};
          const CB e{complex_exp(a)};
          c = e * (s + (d * t).twice());
          g = e * s;
        }
        else
        {
          const CB w{sqrt(t)}, p{complex_exp(a + w)}, n{complex_exp(a + -w)};
          c = (p + n).half();
          g = (p + -n) * inverse(w.twice());
        }
        return {c.Re, c.Im, g.Re, g.Im};
      }
    }
#endif

    // exp(x) = P + R·y, at precision W.
    template <int W>
    static constexpr int scale{W + 14 + KE + H + MagX + 2 * Doublings};
    template <int W>
    static constexpr std::size_t limbs{
      eng::limbs_of<eng::fixed_t<scale<W> + std::max(KE + H + MagX + 4, ZBits + 2) + 8>>};
    template <int W>
    struct values
    {
      pair<limbs<W>> P, R; // sizes and errors in units of 2^(KE + H)
    };
    template <int W>
    constexpr values<W> compute() const
    {
      constexpr int         S{scale<W>};
      constexpr std::size_t K{limbs<W>};
      using I = wide_sint<K>;
      const Z    q2{Q * Q};
      const auto fixed = [](const Z& n, const Z& d) { return eng::to_q<S, K>(wide_rational<E>{n, d}); };
      auto [c, s] = cos_sin_of<S, K>(fixed(Z0, q2), fixed(Z1, q2));
      if constexpr (F::center_at) // times e^(a₁ I) = C(w) + S(w)·a₁ I, w = -I²·a₁²
      {
        const Z       A1{a1()};
        const auto    t {cos_sin_of<S, K>(fixed(Z{-F::Sigma} * A1 * A1, q2), I{0})};
        const I       a {fixed(A1, Q)};
        const pair<K> i {I{0}, a, one, size_of<S>(a, I{0})};
        pair<K>       e {times<S>(t.S1, i)};
        e.U0    = e.U0 + t.C.U0;
        e.U1    = e.U1 + t.C.U1;
        e.Error = e.Error + t.C.Error;
        e.Size  = size_of<S>(e.U0, e.U1);
        c = times<S>(c, e);
        s = times<S>(s, e);
      }
      if constexpr (F::scalar_at)
      {
        const eng::approx<K> e {eng::exp_fixed<S>(fixed(a0(), Q), 1, KE)};
        const int            sh{S - e.Scale};
        const I              v {sh >= 0 ? e.Value << sh : eng::round_shift(e.Value, -sh)};
        const double         ee{::q::detail::ldexp(static_cast<double>(e.Error), sh - KE)
                                + ::q::detail::ldexp(1.0, -KE)};
        const auto by = [&](pair<K>& p)
        {
          p.U0    = eng::mul_q(p.U0, v, S);
          p.U1    = eng::mul_q(p.U1, v, S);
          p.Error = 1.01 * (p.Error + ee * p.Size) + ::q::detail::ldexp(2.0, -KE - H);
        };
        by(c);
        by(s);
      }
      else
      {
        c.Error = ::q::detail::ldexp(c.Error, -KE);
        s.Error = ::q::detail::ldexp(s.Error, -KE);
      }
      return {c, s};
    }
    // Part P of the result, Neg for a unit spelled against its blade.
    template <center_part P, bool Neg, int W>
    constexpr auto part(const values<W>& v) const
    {
      constexpr int         S{scale<W>};
      constexpr std::size_t K{limbs<W>};
      using I = wide_sint<K>;
      I      r;
      double error;
      if constexpr (P.Kind == center_part::kind::blade)
      {
        r = I{0};
        double size{0};
        const auto add = [&](const Z& w, const I& u)
        {
          const I f{eng::to_q<S, K>(wide_rational<E>{w, Q})};
          r    = r + eng::mul_q(f, u, S);
          size = size + ::q::detail::ldexp(size_of<S>(f, I{0}), H);
        };
        if constexpr (P.HasOwn)
          add(own<P>(), v.R.U0);
        if constexpr (P.HasMoved)
          add(moved<P>(), v.R.U1);
        error = 1.01 * v.R.Error * size + 3;
      }
      else
      {
        r     = P.Kind == center_part::kind::scalar ? v.P.U0 : v.P.U1;
        error = v.P.Error;
      }
      return eng::approx_within<60>(Neg ? -r : r, S, error, KE + H);
    }
  };

  // One part of a core for the engine's driver: the precisions past the first, and the exact cases.
  template <class core, center_part P, bool Neg>
  struct center_one
  {
    const core&          X;
    static constexpr int deep_extra = core::deep_extra;
    constexpr auto exact() const
    {
      auto r{X.template exact<P>()};
      if (Neg && r)
        r->Num = -r->Num;
      return r;
    }
    template <int W>
    constexpr auto run() const
    {
      return X.template part<P, Neg, W>(X.template compute<W>());
    }
  };
  // The first precision, whose values every part shares.
  template <class core, center_part P, bool Neg, int W0>
  struct center_first
  {
    const core&                              X;
    const typename core::template values<W0>& V;
    template <int W>
    constexpr auto run() const
    {
      return X.template part<P, Neg, W0>(V);
    }
  };

  // The call onto CoDomain; Facts has the bounds of the function's parts.
  template <class Facts, class CoDomain>
  struct center_call
  {
    using F        = Facts;
    using CP       = parts_t<CoDomain>;
    using codomain = CoDomain;
    static constexpr std::size_t NC    = std::tuple_size_v<CP>;
    static constexpr auto        cdims = dims_of<CP>();
    template <std::size_t Q>
    using number = num_t<std::tuple_element_t<Q, CP>>;
    static constexpr auto src = []
    {
      std::array<center_part, NC> r{};
      for (std::size_t q = 0; q < NC; ++q)
        r[q] = F::source(cdims[q]);
      return r;
    }();
    static constexpr bool covers = [] // CoDomain has every blade of the result
    {
      for (const dimension& d : F::rdims)
      {
        bool found{false};
        for (const dimension& c : cdims)
          found = found || blade_equal(c, d);
        if (!found)
          return false;
      }
      return true;
    }();
    // Part Q holds every value it takes.
    template <std::size_t Q>
    static consteval bool fits()
    {
      using O = number<Q>;
      if constexpr (src[Q].Kind == center_part::kind::zero || stores_any_value<O>)
        return true;
      else
      {
        constexpr grid_number m{F::bound(cdims[Q])};
        return m <= upper_of<O> && lower_of<O> <= -m;
      }
    }
    static constexpr bool all_fit = []<std::size_t... Q>(std::index_sequence<Q...>)
    {
      return (fits<Q>() && ...);
    }(std::make_index_sequence<NC>{});
    // C's twin, as twin_grid: wide enough for every value, so that only the store into C can miss.
    template <std::size_t Q>
    static consteval grid wide_grid()
    {
      using O = number<Q>;
      constexpr grid_number n{notch_of<O>};
      static_assert(n != 0, "math::exp, log, sqrt: each CoDomain part's grid has a notch");
      const grid_number lim{grid_round<round_mode::ceil>(grid_number{F::bound(cdims[Q])} / n) * n};
      return grid{interval{lower_of<O> < -lim ? lower_of<O> : -lim, lim < upper_of<O> ? upper_of<O> : lim}, n};
    }
    template <std::size_t Q>
    using wide_part = typename number_traits<std::tuple_element_t<Q, CP>>::template with<
      id<key{wide_grid<Q>(), policy_of<number<Q>>}>>;
    using twin = typename decltype([]<std::size_t... Q>(std::index_sequence<Q...>)
                                   {
                                     return std::type_identity<multivector<wide_part<Q>...>>{};
                                   }(std::make_index_sequence<NC>{}))::type;
  };

  // CoDomain's parts so far, and which of them are decided.
  template <class T>
  struct center_state
  {
    decltype([]<std::size_t... Q>(std::index_sequence<Q...>)
             {
               return std::tuple<typename T::template number<Q>...>{};
             }(std::make_index_sequence<T::NC>{})) Out{};
    std::array<bool, T::NC> Done = [] // the function does not have the parts that are done here
    {
      std::array<bool, T::NC> d{};
      for (std::size_t q = 0; q < T::NC; ++q)
        d[q] = T::src[q].Kind == center_part::kind::zero;
      return d;
    }();
    constexpr bool rest() const { return !std::ranges::all_of(Done, std::identity{}); }
    constexpr auto result() const
    {
      return [&]<std::size_t... Q>(std::index_sequence<Q...>)
      {
        const auto number = [&]<std::size_t R>()
        {
          if constexpr (T::src[R].Kind == center_part::kind::zero)
            return typename T::template number<R>(0_q);
          else
            return std::get<R>(Out);
        };
        return typename T::codomain{
          q::detail::part_of_number<std::tuple_element_t<Q, typename T::CP>>(number.template operator()<Q>())...};
      }(std::make_index_sequence<T::NC>{});
    }
  };

#ifndef LIBQ_MATH_NO_FP
  // The fast path: Core's formula in double-double, and each part it can tell the rounding of. The kernels are
  // the lean ones where they decide most values of every part, else the full ones.
  template <class O>
  consteval bool center_fast_part()
  {
    if constexpr (notched<O> && ::q::detail::anchored<O>)
      return eng::index_bits<O> <= eng::dd_index_bits && eng::dd_notch<O>;
    else
      return false;
  }
  template <class Core, class T>
  inline void center_fast(const Core& core, center_state<T>& st)
  {
    using F = typename Core::facts;
    constexpr bool any = []<std::size_t... Q>(std::index_sequence<Q...>)
    {
      return (center_fast_part<typename T::template number<Q>>() || ...);
    }(std::make_index_sequence<T::NC>{});
    if constexpr (any && eng::fp_tier_available && F::NBits <= 200) // every number is far within a double's range
    {
      constexpr bool lean = []<std::size_t... Q>(std::index_sequence<Q...>)
      {
        return ((!center_fast_part<typename T::template number<Q>>()
                 || part_dd_bits<typename T::template number<Q>> <= ga_lean_limit) && ...);
      }(std::make_index_sequence<T::NC>{});
      using B = dd_ball<std::conditional_t<lean, ddk::lean, ddk::full>>;
      const auto v{core.template formula<B>()};
      for_index<T::NC>(
        [&]<std::size_t Q>()
        {
          using O = typename T::template number<Q>;
          if constexpr (T::src[Q].Kind != center_part::kind::zero && center_fast_part<O>())
          {
            const B r{core.template part_of<T::src[Q]>(v)};
            constexpr bool neg{part_sign<std::tuple_element_t<Q, typename T::CP>>() < 0};
            if constexpr (lower_of<O> <= 0 && upper_of<O> >= 0)
              if (r.zero()) // exactly: decided in every rounding mode
              {
                std::get<Q>(st.Out) = O(0_q);
                st.Done[Q]          = true;
                return;
              }
            st.Done[Q] = eng::dd_decide<O>(neg ? ddk::neg(r.V) : r.V, r.Error, std::get<Q>(st.Out));
          }
        });
    }
  }
#endif

  // The integer path for the parts of CoDomain that are left: the first precision for all of them at once.
  template <int W0, class Core, class T>
  constexpr void center_rest(const Core& core, center_state<T>& st)
  {
    const auto shared{core.template compute<W0>()};
    eng::note<eng::probe::integer_run>();
    for_index<T::NC>(
      [&]<std::size_t Q>()
      {
        using O = typename T::template number<Q>;
        constexpr center_part from{T::src[Q]};
        constexpr bool        neg {part_sign<std::tuple_element_t<Q, typename T::CP>>() < 0};
        if constexpr (from.Kind != center_part::kind::zero)
          if (!st.Done[Q])
          {
            const auto policy{make_policy<policy_of<O>>()};
            std::get<Q>(st.Out) = eng::escalate<O, W0, W0>(
              center_first<Core, from, neg, W0>{core, shared},
              [&](const auto& index) { return eng::store<O>(index, policy); },
              [&](const auto&) { return eng::evaluate<O, 2 * W0>(center_one<Core, from, neg>{core}, policy); });
          }
      });
  }

  // The parts of a function of x, whose values are in Core, onto CoDomain.
  template <class Core, class CoDomain>
  constexpr CoDomain center_store(const Core& core)
  {
    using F  = typename Core::facts;
    using T  = center_call<F, CoDomain>;
    using CP = typename T::CP;
    static_assert(T::covers,
                  "math::exp, log, sqrt: CoDomain must hold the scalar part, every blade of the argument, and those of "
                  "their products with the blade that commutes with all of them");
    []<std::size_t... P>(std::index_sequence<P...>)
    {
      static_assert((plain_part<std::tuple_element_t<P, typename F::DP>>() && ...),
                    "math::exp, log, sqrt: the argument's parts are numbers times blades (rad allowed), with no other "
                    "unit and no factor of pi");
    }(std::make_index_sequence<F::ND>{});
    constexpr int W0 = []<std::size_t... Q>(std::index_sequence<Q...>)
    {
      static_assert((plain_part<std::tuple_element_t<Q, CP>>() && ...),
                    "math::exp, log, sqrt: CoDomain's parts are numbers times blades, with no other unit");
      static_assert((::q::detail::anchored<typename T::template number<Q>> && ...),
                    "math::exp, log, sqrt: each CoDomain part's grid must pass through 0");
      (::q::math::detail::entry::require_rounding<typename T::template number<Q>>(), ...);
      return std::max({eng::start_bits<typename T::template number<Q>>...});
    }(std::make_index_sequence<T::NC>{});

    center_state<T> st{};
#ifndef LIBQ_MATH_NO_FP
    if !consteval
    {
      if (!eng::integer_only())
        center_fast(core, st);
    }
#endif
    if (st.rest())
      center_rest<W0>(core, st);
    return st.result();
  }
  // The same as a std::expected, for a CoDomain that a value may miss: rounded onto CoDomain itself where the fast path
  // can tell, as a value it decides lies within, else onto CoDomain's twin and then stored.
  template <class Core, class CoDomain>
  constexpr std::expected<CoDomain, error> center_store_named(const Core& core)
  {
    using T = center_call<typename Core::facts, CoDomain>;
#ifndef LIBQ_MATH_NO_FP
    if !consteval
    {
      center_state<T> st{};
      if (!eng::integer_only())
        center_fast(core, st);
      if (!st.rest())
        return st.result();
    }
#endif
    return store_named<CoDomain>(center_store<Core, typename T::twin>(core));
  }
  template <class Domain, class CoDomain, bool Named = false> // Named: a std::expected
  constexpr auto center_run(const Domain& x)
  {
    using F = center_domain<Domain>;
    static_assert(F::grow <= 700, "math::exp: e^x of the argument's type passes every double - bound its scalar part "
                                  "and the parts whose blades square to +1");
    const center_core<F> core{parts_view(x)};
    if constexpr (Named)
      return center_store_named<center_core<F>, CoDomain>(core);
    else
      return center_store<center_core<F>, CoDomain>(core);
  }

  // The result's type: 1, I, y's blades and those of I·y, part J on the number N<J>. A blade of x keeps its unit.
  template <class Domain, template <std::size_t> class N>
  struct center_output
  {
    using F = center_domain<Domain>;
    template <std::size_t J>
    static consteval auto part_type()
    {
      constexpr center_part from{F::source(F::rdims[J])};
      if constexpr (from.Kind == center_part::kind::scalar)
        return std::type_identity<N<J>>{};
      else if constexpr (from.HasOwn)
        return std::type_identity<id<quantity_key<std::tuple_element_t<from.Own, typename F::DP>::reference, N<J>>>>{};
      else if constexpr (from.Kind == center_part::kind::center && F::center_at)
        return std::type_identity<
          id<quantity_key<std::tuple_element_t<*F::center_at, typename F::DP>::reference, N<J>>>>{};
      else
        return std::type_identity<id<quantity_key<reference_of(canonical_blade_unit(F::rdims[J])), N<J>>>>{};
    }
    using type = typename decltype([]<std::size_t... J>(std::index_sequence<J...>)
                                   {
                                     return std::type_identity<
                                       multivector<typename decltype(part_type<J>())::type...>>{};
                                   }(std::make_index_sequence<F::NR>{}))::type;
  };
  template <class Domain, ::q::math::detail::out_spec S, class F = center_domain<Domain>>
  struct center_deduced
  {
    static constexpr grid_number notch = S.HasNotch ? S.Notch : parts_notch<Domain>;
    static_assert(notch != 0,
                  "math::exp, log, sqrt: a deduced output takes the argument's notch - its parts need one, or name it: "
                  "exp<per<K>>(x)");
    static constexpr policy_flag flags = ::q::math::detail::spec_flags(
      ::q::detail::with_default_rounding(::q::detail::value_policy<num_t<std::tuple_element_t<0, typename F::DP>>>), S);
    static consteval grid_number limit(std::size_t j)
    {
      return grid_round<round_mode::ceil>(grid_number{F::bound(F::rdims[j])} / notch) * notch;
    }
    template <std::size_t J>
    using number = id<key{grid{{-limit(J), limit(J)}, notch}, flags}>;
    using type   = typename center_output<Domain, number>::type;
  };
  template <class Domain, class C>
  struct center_named
  {
    template <std::size_t>
    using number = C;
    static consteval auto pick()
    {
      if constexpr (is_multivector_v<C> || quantity_like<C>)
        return std::type_identity<C>{};
      else
        return std::type_identity<typename center_output<Domain, number>::type>{};
    }
    using type = typename decltype(pick())::type;
  };
} // namespace q::detail::gaexp

namespace q::math::detail
{
  // A multivector's rank: 3 (a quantity of a blade has it too: units/math.hpp).
  template <class T>
    requires q::detail::is_multivector_v<T>
  inline constexpr int kind_rank<T> = 3;

  // exp of a multivector, or of a quantity of a blade: in real numbers where y·y is one (closed),
  // else with the blade that commutes with every part.
  template <class Domain>
  struct kind<entry::exp_fn, 3, Domain>
  {
    static constexpr bool closed = q::detail::gaexp::domain_closed<Domain>();
    static constexpr bool takes  = closed || q::detail::gaexp::center_facts<Domain>::takes;

    template <class S>
    struct out;
    template <out_spec S>
      requires closed
    struct out<specs<S>>
    {
      using type = typename q::detail::gaexp::deduced<Domain, S>::type;
    };
    template <out_spec S>
      requires(!closed)
    struct out<specs<S>>
    {
      using type = typename q::detail::gaexp::center_deduced<Domain, S>::type;
    };
    template <class C>
      requires closed
    struct out<named<C>>
    {
      using type = typename q::detail::gaexp::named<Domain, C>::type;
    };
    template <class C>
      requires(!closed)
    struct out<named<C>>
    {
      using type = typename q::detail::gaexp::center_named<Domain, C>::type;
    };
    template <class S>
    using output = typename out<S>::type;

    template <class O>
    [[nodiscard]] [[gnu::always_inline]] static constexpr O eval(const Domain& x)
    {
      if constexpr (closed)
        return q::detail::gaexp::run<Domain, O>(x);
      else
        return q::detail::gaexp::center_run<Domain, O>(x);
    }
    // A named output: O itself where each part holds every value it takes, else std::expected<O,
    // error> (the value rounded once onto O's twin, then stored into O: error::overflow when a part misses).
    template <class O>
    [[nodiscard]] [[gnu::always_inline]] static constexpr auto eval_named(const Domain& x)
    {
      namespace ge = q::detail::gaexp;
      if constexpr (!closed)
      {
        using call = ge::center_call<ge::center_domain<Domain>, O>;
        if constexpr (call::all_fit)
          return ge::center_run<Domain, O>(x);
        else
          return ge::center_run<Domain, O, true>(x);
      }
      else if constexpr (ge::named_fits<Domain, O>())
        return ge::run<Domain, O>(x);
      else
        return ge::store_named<O>(ge::run<Domain, ge::twin_t<Domain, O>>(x));
    }
  };
} // namespace q::math::detail

#endif // LIBQ_UNITS_DETAIL_GEOALG_EXP_CENTER_HPP
