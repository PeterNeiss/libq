// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// math::log and math::sqrt of a multivector whose parts commute, over the blade I of geoalg_exp_center.hpp
// that commutes with every part. x = a + y with a = a₀ + a₁ I and y·y = -z, z = z₀ + z₁ I.
// The formulas are the ones of geoalg_log.hpp,
//
//   √x    = w/2 + y/w,  w = √(2(a + m)),  m = √(a² + z)
//   log x = ½·log(a² + z) + y·h,  h = log((a + √-z)/(a - √-z))/(2·√-z), 1/a at z = 0
//
// in numbers u₀ + u₁ I:
//
//   I² = +1   two real problems, for a₀ ± a₁ and z₀ ± z₁: the values of I = ±1
//   I² =  0   the real problem, and its derivative
//   I² = -1   complex numbers: w = √μ₁ + √μ₂, and log(a² + z) = log μ₁ + log μ₂, for the values μ = a ± √-z of x,
//             each root and logarithm the principal one
//
// The root's values lie in the right half plane, and the logarithm's between -π and π. A value on the negative
// real axis has two of each: with I² = -1 it is the one with +I, elsewhere x is outside the domain.
#ifndef LIBQ_UNITS_DETAIL_GEOALG_LOG_CENTER_HPP
#define LIBQ_UNITS_DETAIL_GEOALG_LOG_CENTER_HPP

#include <q/units/detail/geoalg_exp_center.hpp>
#include <q/units/detail/geoalg_log.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <type_traits>
#include <utility>

namespace q::detail::gaexp
{
  // A real number V at scale S, within Error units; Error 0 is exact, and infinity knows nothing.
  template <int S, std::size_t K>
  struct ball
  {
    using I = wide_sint<K>;
    static constexpr double unknown{std::numeric_limits<double>::infinity()};
    static constexpr double up{1 + 0x1p-40};
    I      V{0};
    double Error{0};

    template <std::size_t E>
    static constexpr ball of(const wide_sint<E>& n, const wide_sint<E>& d) // n/d, d > 0
    {
      return {eng::to_q<S, K>(wide_rational<E>{n, d}), n.is_zero() ? 0.0 : 1.0};
    }
    constexpr bool   zero() const { return V.is_zero() && Error == 0; }
    constexpr double size() const { return scaled_double(V.negative() ? -V : V, S) * up; } // of V, rounded up
    constexpr double least() const // of the number's magnitude
    {
      return size() * (1 - 0x1p-38) - ::q::detail::ldexp(Error, -S);
    }
    constexpr bool clear() const { return least() > 0; } // its sign is V's

    friend constexpr ball operator-(const ball& a) { return {-a.V, a.Error}; }
    friend constexpr ball operator+(const ball& a, const ball& b) { return {a.V + b.V, (a.Error + b.Error) * up}; }
    friend constexpr ball operator-(const ball& a, const ball& b) { return a + -b; }
    friend constexpr ball operator*(const ball& a, const ball& b)
    {
      if (a.zero() || b.zero())
        return {};
      return {eng::mul_q(a.V, b.V, S),
              (a.size() * b.Error + b.size() * a.Error + ::q::detail::ldexp(a.Error, -S) * b.Error) * up + 1};
    }
    friend constexpr ball operator/(const ball& a, const ball& b)
    {
      if (a.zero())
        return {};
      const double l{b.least()};
      if (!(l > 0) || !(a.Error < unknown))
        return {I{0}, unknown};
      const I q{eng::div_q(a.V, b.V, S)};
      return {q, (a.Error + scaled_double(q.negative() ? -q : q, S) * up * b.Error) / l * up + 2};
    }
    constexpr ball half() const { return {V >> 1, Error * 0.5 + 1}; }
    constexpr ball twice() const { return {V << 1, Error * 2}; }
    // √a, a ≥ 0: an error of e in a moves the root by e/(√a + √a′) < e/√a.
    friend constexpr ball sqrt(const ball& a)
    {
      if (a.zero())
        return {};
      if (!(a.least() > 0) || a.V.negative())
        return {I{0}, unknown};
      const I r{eng::sqrt_q(a.V, S)};
      return {r, a.Error / (scaled_double(r, S) * (1 - 0x1p-40)) * up + 2};
    }
  };

  template <int S, std::size_t K>
  constexpr ball<S, K> unknown_ball() { return {wide_sint<K>{0}, ball<S, K>::unknown}; }
  template <int S, std::size_t K>
  constexpr ball<S, K> one_ball() { return {eng::one_q<K>(S), 0}; }
  template <int S, std::size_t K>
  constexpr ball<S, K> pi_ball() { return {static_cast<wide_sint<K>>(eng::pi_q<S>), 1}; }

  // log a, a > 0.
  template <int S, std::size_t K>
  constexpr ball<S, K> log(const ball<S, K>& a)
  {
    const double l{a.least()};
    if (!(l > 0) || a.V.negative())
      return unknown_ball<S, K>();
    const auto one{one_ball<S, K>()};
    if (a.V < one.V)
      return -log(one / a);
    const eng::fixed_approx<K> r{eng::log_fixed<S>(a.V, 0)};
    return {r.Value, (static_cast<double>(r.Error) + a.Error / l) * ball<S, K>::up + 1};
  }
  // The angle of (x, y) in (-π, π]; π where y is exactly 0 and x < 0.
  template <int S, std::size_t K>
  constexpr ball<S, K> angle_of(const ball<S, K>& y, const ball<S, K>& x)
  {
    using B = ball<S, K>;
    const auto atan = [](const B& t) -> B
    {
      if (!(t.Error < ::q::detail::ldexp(1.0, S)))
        return unknown_ball<S, K>();
      const eng::fixed_approx<K> r{eng::atan_fixed<S>(t.V, 0)};
      return {r.Value, (static_cast<double>(r.Error) + t.Error) * B::up + 1};
    };
    const bool y_neg{y.V.negative()}, x_neg{x.V.negative()};
    const B    pi{pi_ball<S, K>()};
    if (y.zero())
      return !x.clear() ? unknown_ball<S, K>() : x_neg ? pi : B{};
    if (eng::magnitude(x.V) < eng::magnitude(y.V)) // ±π/2 - atan(x/y)
      return (y_neg ? -pi.half() : pi.half()) - atan(x / y);
    const B t{atan(y / x)};
    if (!x_neg)
      return t;
    return !y.clear() ? unknown_ball<S, K>() : y_neg ? t - pi : t + pi;
  }

  // Complex numbers of balls.
  template <int S, std::size_t K>
  struct complex_ball
  {
    using B = ball<S, K>;
    B Re, Im;
    friend constexpr complex_ball operator-(const complex_ball& a) { return {-a.Re, -a.Im}; }
    friend constexpr complex_ball operator+(const complex_ball& a, const complex_ball& b)
    {
      return {a.Re + b.Re, a.Im + b.Im};
    }
    friend constexpr complex_ball operator*(const complex_ball& a, const complex_ball& b)
    {
      return {a.Re * b.Re - a.Im * b.Im, a.Re * b.Im + a.Im * b.Re};
    }
    constexpr B norm() const { return Re * Re + Im * Im; }
    friend constexpr complex_ball inverse(const complex_ball& a)
    {
      const B n{a.norm()};
      return {a.Re / n, -a.Im / n};
    }
    friend constexpr complex_ball log(const complex_ball& a) { return {log(a.norm()).half(), angle_of(a.Im, a.Re)}; }
    // The principal root; +i√r for a number -r that is exactly on the axis.
    friend constexpr complex_ball sqrt(const complex_ball& a)
    {
      const B r{sqrt(a.norm())};
      if (r.zero())
        return {};
      if (!a.Re.V.negative())
      {
        const B u{sqrt((r + a.Re).half())};
        return {u, a.Im / u.twice()};
      }
      const B v{sqrt((r - a.Re).half())};
      if (a.Im.zero())
        return {B{}, v};
      if (!a.Im.clear())
        return {unknown_ball<S, K>(), unknown_ball<S, K>()};
      return a.Im.V.negative() ? complex_ball{-a.Im / v.twice(), -v} : complex_ball{a.Im / v.twice(), v};
    }
  };

  // What the type says of √x.
  template <class Domain>
  struct center_sqrt_facts : center_domain<Domain>
  {
    using B = center_domain<Domain>;
    using B::ND, B::Sigma, B::QBits, B::NBits, B::role, B::ddims, B::most;
    static constexpr int LogND{std::bit_width(ND)};
    // |a|, |m|, |z| < 2^MagX, 2^MagX, 2^(2·MagX), and 1/|w| ≤ 2^G: w²·(a - m) = -2z, and a z other than 0 is at least
    // 1/Q² (its norm at least 1/Q⁴); at z = 0 it is w² = 4a.
    static constexpr int MagX{std::max(NBits - QBits, 1) + LogND + 2};
    static constexpr int G{2 * QBits + 2 * MagX + 2};
    static constexpr double sum = []
    {
      double s{0};
      for (const double m : most)
        s += m;
      return s * (1 + 0x1p-40);
    }();
    // Every blade of y squares to -1, and I to 1: both real problems have z ≥ 0, and |yⱼ|/w ≤ √m.
    static constexpr bool all_neg = []
    {
      for (std::size_t i = 0; i < ND; ++i)
        if (role[i] == center_part::kind::blade && blade_square(ddims[i]) >= 0)
          return false;
      return Sigma > 0;
    }();
    // The values of x are at most the sum of its parts, so 1's and I's parts of w/2 at most its root.
    static consteval double bound(const dimension& b)
    {
      const double root{__builtin_sqrt(sum) * (1 + 0x1p-40)};
      const bool   blade{B::source(b).Kind == center_part::kind::blade};
      if (Sigma != 0 && (!blade || all_neg))
        return root;
      if (Sigma == 0 && !has_blade(b))
        return root;
      return ::q::detail::ldexp(sum, Sigma == 0 ? 3 * G : G / 2 + 2);
    }
    // a₀ > 0 and more than |a₁| with z ≥ 0; or complex numbers with an a that is never 0.
    static constexpr bool domain_proven = []
    {
      if constexpr (B::scalar_at)
      {
        constexpr double low{static_cast<double>(lower_of<typename B::template number<*B::scalar_at>>)};
        if constexpr (Sigma < 0)
          return low > 0;
        else if constexpr (B::center_at)
          return all_neg && low > most[*B::center_at] * (1 + 0x1p-40);
        else
          return all_neg && low > 0;
      }
      else
        return false;
    }();
  };

  // √x: w/2 and 1/w as numbers over I, from the exact a and z of center_core.
  template <class F>
  struct center_sqrt_core : center_core<F>
  {
    using base = center_core<F>;
    using base::Q, base::Z0, base::Z1, base::N, base::a0, base::a1;
    using facts = F;
    static constexpr std::size_t E = base::E;
    using Z = typename base::Z;
    static constexpr int G{F::G}, QBits{F::QBits};
    using X = wide_sint<E + limbs_for_bits(2 * F::NBits + 8)>; // the products below

    constexpr explicit center_sqrt_core(const typename F::DP& px) : base(px) {}

    // The real problem of I = e (e = ±1; 0: the real part), over Q and Q².
    struct real_problem
    {
      Z    A, Zz;
      bool YZero;
      constexpr Z q() const { return A * A + Zz; } // m²·Q²
      constexpr bool nothing() const { return A.is_zero() && Zz.is_zero() && YZero; }
      constexpr bool ok() const
      {
        return nothing() || (!q().negative() && ((!Zz.negative() && !Zz.is_zero()) || (!A.negative() && !A.is_zero())));
      }
      // 1/w is an algebraic integer over this and Q: w·(m - a)/(2z), or w/(4a) at z = 0.
      constexpr Z den() const
      {
        const Z d{nothing() ? Z{1} : Zz.is_zero() ? Z{4} * A : Z{2} * Zz};
        return d.negative() ? -d : d;
      }
    };
    constexpr real_problem at(int e) const
    {
      bool y_zero{true};
      for_index<F::NR>(
        [&]<std::size_t J>()
        {
          constexpr center_part p{F::source(F::rdims[J])};
          if constexpr (p.Kind == center_part::kind::blade)
            y_zero = y_zero && (this->template own<p>() + Z{e} * this->template moved<p>()).is_zero();
        });
      return {a0() + Z{e} * a1(), Z0 + Z{e} * Z1, y_zero};
    }
    constexpr bool all_zero() const
    {
      return std::ranges::all_of(N, [](const Z& n) { return n.is_zero(); });
    }
    // a² + z = q₀ + q₁ I, over Q².
    constexpr Z q0() const { return a0() * a0() + Z{F::Sigma} * a1() * a1() + Z0; }
    constexpr Z q1() const { return Z{2} * a0() * a1() + Z1; }
    constexpr bool in_domain() const
    {
      if (all_zero())
        return true;
      if constexpr (F::Sigma > 0)
        return at(1).ok() && at(-1).ok();
      else if constexpr (F::Sigma == 0)
      {
        const real_problem r{at(0)};
        return !(r.A.is_zero() && r.Zz.is_zero()) && r.ok() && (!r.q().is_zero() || q1().is_zero());
      }
      else
        return !(a0().is_zero() && a1().is_zero() && Z0.is_zero() && Z1.is_zero());
    }

    template <int W>
    static constexpr int scale{W + 24 + 2 * G};
    template <int W>
    static constexpr std::size_t limbs{eng::limbs_of<eng::fixed_t<scale<W> + 6 * G + 2 * F::MagX + 8>>};
    template <int W>
    struct values
    {
      using B = ball<scale<W>, limbs<W>>;
      B C0, C1, G0, G1; // w/2 and 1/w
    };
    // w of a real problem in its domain, w > 0.
    template <class B>
    constexpr std::array<B, 2> real_root(const real_problem& p) const // m and w
    {
      const Z q2{Q * Q};
      const B s{B::of(p.A, Q)}, m{sqrt(B::of(p.q(), q2))};
      const B t{p.A.negative() ? B::of(p.Zz, q2) / (m - s) : s + m};
      return {m, sqrt(t.twice())};
    }
    // I² = -1: a, √-z and the values a ± √-z of x.
    template <int W>
    struct complex_values
    {
      using CB = complex_ball<scale<W>, limbs<W>>;
      CB                A, Root;
      std::array<CB, 2> Mu;
    };
    template <int W>
    constexpr complex_values<W> eigenvalues() const
    {
      using CB = typename complex_values<W>::CB;
      using B  = typename CB::B;
      const Z           q2{Q * Q};
      const CB          a {B::of(a0(), Q), B::of(a1(), Q)};
      const CB          r {sqrt(CB{B::of(-Z0, q2), B::of(-Z1, q2)})};
      std::array<CB, 2> mu{a + r, a + -r};
      // A value exactly on the real axis: Im √-z = ±a₁. It is the one with the smaller imaginary part.
      const X A1{X{a1()} * X{a1()}}, zi{Z1};
      if (a1().is_zero())
      {
        if (Z1.is_zero() && !(Z0 > Z{0}))
          mu[0].Im = mu[1].Im = B{};
      }
      else if (zi * zi + X{4} * A1 * (X{Z0} - A1) == X{0})
        mu[eng::magnitude(mu[1].Im.V) < eng::magnitude(mu[0].Im.V) ? 1 : 0].Im = B{};
      // A value that is 0: a² + z = 0.
      if (q0().is_zero() && q1().is_zero())
      {
        const auto size = [&](int k) { return mu[k].Re.size() + mu[k].Im.size(); };
        mu[size(1) < size(0) ? 1 : 0] = CB{};
      }
      return {a, r, mu};
    }
    template <int W>
    constexpr values<W> compute() const
    {
      using B = typename values<W>::B;
      const B one{one_ball<scale<W>, limbs<W>>()};
      const Z q2{Q * Q};
      if (all_zero())
        return {};
      if constexpr (F::Sigma > 0)
      {
        std::array<B, 2> w, g;
        for (int k = 0; k < 2; ++k)
          if (const real_problem p{at(1 - 2 * k)}; !p.nothing())
          {
            w[k] = real_root<B>(p)[1];
            g[k] = one / w[k];
          }
        return {(w[0] + w[1]).half().half(), (w[0] - w[1]).half().half(), (g[0] + g[1]).half(), (g[0] - g[1]).half()};
      }
      else if constexpr (F::Sigma == 0)
      {
        const auto [m, w]{real_root<B>(at(0))};
        const B g {one / w};
        const Z qi{q1()};
        const B m1{qi.is_zero() ? B{} : B::of(qi, q2) / m.twice()};
        const B w1{(B::of(a1(), Q) + m1) * g};
        return {w.half(), w1.half(), g, -(w1 * g * g)};
      }
      else
      {
        const auto [a, root, mu]{eigenvalues<W>()};
        const auto w{sqrt(mu[0]) + sqrt(mu[1])}, g{inverse(w)};
        return {w.Re.half(), w.Im.half(), g.Re, g.Im};
      }
    }
    template <center_part P, bool Neg, int W>
    constexpr auto part(const values<W>& v) const
    {
      using B = typename values<W>::B;
      B r;
      if constexpr (P.Kind == center_part::kind::scalar)
        r = v.C0;
      else if constexpr (P.Kind == center_part::kind::center)
        r = v.C1;
      else
      {
        r = B::of(this->template own<P>(), Q) * v.G0;
        // (I·y has the coefficient of 1/w at I.)
        r = r + B::of(this->template moved<P>(), Q) * v.G1;
      }
      return approx_of(Neg ? -r.V : r.V, scale<W>, r.Error);
    }

    // The rational parts. D·v is an algebraic integer for the D below, with at most 16 conjugates (4 for I² = 0):
    // the sums of the values with other signs of the roots, all below 2^Size. Their product is a whole number,
    // so D·v is a whole number k, or at least 2^-(15·Size) away from every one: the value to that precision tells.
    static constexpr int DBits{F::Sigma == 0 ? 2 * QBits + 4 + 4 * (2 * F::NBits + F::LogND + 4)
                                             : QBits + 4 + 2 * (2 * F::NBits + 2 * F::LogND + 4)};
    static constexpr int Size{DBits + (F::Sigma == 0 ? 6 * G : 2 * G)};
    static constexpr int Degree{F::Sigma == 0 ? 4 : 16};
    static constexpr int deep_extra{Degree * Size};
    static constexpr std::size_t DK{eng::limbs_of<eng::fixed_t<DBits + 2>>};
    template <center_part P>
    constexpr wide_sint<DK> denominator() const
    {
      using D = wide_sint<DK>;
      const D two_q{D{2} * D{Q}};
      if constexpr (F::Sigma == 0)
      {
        const real_problem r{at(0)};
        const D            d{r.den()}, t{r.q().is_zero() ? D{1} : D{r.q()}};
        return two_q * two_q * t * d * d * d;
      }
      else if constexpr (P.Kind != center_part::kind::blade)
        return two_q * D{2};
      else if constexpr (F::Sigma > 0)
        return two_q * D{at(1).den()} * D{at(-1).den()};
      else
      {
        const bool z0{Z0.is_zero() && Z1.is_zero()};
        const D    u{z0 ? a0() : Z0}, v{z0 ? a1() : Z1};
        return two_q * D{z0 ? 4 : 2} * (u * u + v * v);
      }
    }
    template <center_part P>
    constexpr std::optional<wide_rational<DK + 1>> exact() const
    {
      using D      = wide_sint<DK + 1>;
      using result = std::optional<wide_rational<DK + 1>>;
      if (all_zero())
        return result{{D{0}, D{1}}};
      if constexpr (P.Kind == center_part::kind::blade)
        if (this->template own<P>().is_zero() && this->template moved<P>().is_zero())
          return result{{D{0}, D{1}}};
      const wide_sint<DK> d{denominator<P>()};
      const auto near = [&]<int L>() -> result // the whole number within 2^-L of D·v
      {
        constexpr int W{L + DBits + 4 * G + 16};
        const auto a{part<P, false, W>(compute<W>())};
        using I = wide_sint<eng::limbs_of<decltype(a.Value)> + DK + 1>;
        const int S{a.Scale};
        if (S < L) // the value is not known well enough
          return std::nullopt;
        const I    v{I{a.Value} * I{d}}, k{eng::round_shift(v, S)};
        const I    off{v - (k << S)}, e{I{a.Error} * I{d}};
        if (!((off.negative() ? -off : off) + e < I{1} << (S - L)))
          return std::nullopt;
        return result{{static_cast<D>(k), D{d}}};
      };
      // Most values are no whole number at a glance.
      if (!near.template operator()<32>())
        return std::nullopt;
      return near.template operator()<(Degree - 1) * Size>();
    }
  };

  // What the type says of log x.
  template <class Domain>
  struct center_log_facts : center_sqrt_facts<Domain>
  {
    using B = center_sqrt_facts<Domain>;
    // The values of a² + z are at least 1/Q², or their product is at least 1/Q⁴; |log| of them, and an angle ≤ π.
    static constexpr double most_log{(2 * B::QBits + 2 * B::MagX + 2) * 0.6931471805599454};
    static consteval double bound(const dimension& b)
    {
      constexpr double pi{3.1415926535897936};
      if (!has_blade(b))
        return most_log;
      const bool blade{B::source(b).Kind == center_part::kind::blade};
      if (B::Sigma == 0)
        return ::q::detail::ldexp(B::sum + 1, 3 * B::G);
      if (!blade)
        return B::Sigma > 0 ? most_log : pi;
      return B::all_neg ? pi : ::q::detail::ldexp(B::sum * (most_log + pi) * 2, B::QBits);
    }
    static constexpr bool domain_proven{B::Sigma >= 0 && B::domain_proven};
  };

  // log x: ½·log(a² + z) and h as numbers over I.
  template <class F>
  struct center_log_core : center_sqrt_core<F>
  {
    using base = center_sqrt_core<F>;
    using facts = F;
    using base::Q, base::Z0, base::Z1, base::a0, base::a1, base::q0, base::q1, base::at, base::G;
    using typename base::Z;
    using typename base::real_problem;
    template <int W>
    using values = typename base::template values<W>;
    static constexpr int deep_extra{4 * F::NBits};

    constexpr explicit center_log_core(const typename F::DP& px) : base(px) {}

    constexpr bool in_domain() const
    {
      const auto ok = [](const real_problem& r) { return r.ok() && !r.nothing() && !r.q().is_zero(); };
      if constexpr (F::Sigma > 0)
        return ok(at(1)) && ok(at(-1));
      else if constexpr (F::Sigma == 0)
        return ok(at(0));
      else
        return !(q0().is_zero() && q1().is_zero());
    }

    template <class B>
    constexpr std::array<B, 2> real_log(const real_problem& p, const B& one) const // ½·log(s² + z) and h
    {
      const Z q2{Q * Q};
      const B s{B::of(p.A, Q)}, q{B::of(p.q(), q2)}, l{log(q).half()};
      if (p.Zz.is_zero())
        return {l, one / s};
      if (!p.Zz.negative())
      {
        const B r{sqrt(B::of(p.Zz, q2))};
        return {l, angle_of(r, s) / r};
      }
      const B r{sqrt(B::of(-p.Zz, q2))}, t{s + r};
      return {l, log(t * t / q) / r.twice()}; // (s + r)/(s - r) = (s + r)²/q
    }
    template <int W>
    constexpr values<W> compute() const
    {
      using B = typename values<W>::B;
      const B one{one_ball<base::template scale<W>, base::template limbs<W>>()};
      const Z q2{Q * Q};
      if constexpr (F::Sigma > 0)
      {
        const auto [l, h]{real_log<B>(at(1), one)};
        const auto [m, g]{real_log<B>(at(-1), one)};
        return {(l + m).half(), (l - m).half(), (h + g).half(), (h - g).half()};
      }
      else if constexpr (F::Sigma == 0) // the derivatives: ∂h/∂a = -1/q, ∂h/∂z = (a/q - h)/(2z)
      {
        const real_problem p{at(0)};
        const auto [l, h]{real_log<B>(p, one)};
        const B s {B::of(p.A, Q)}, q{B::of(p.q(), q2)}, z1{B::of(Z1, q2)};
        const B hz{p.Zz.is_zero() ? -(one / (s * s * s * (one + one + one))) // at z = 0: -1/(3a³)
                                  : (s / q - h) / B::of(p.Zz, q2).twice()};
        return {l, B::of(q1(), q2) / q.twice(), h, hz * z1 - B::of(a1(), Q) / q};
      }
      else
      {
        const auto [a, root, mu]{this->template eigenvalues<W>()};
        const auto l{log(mu[0])}, m{log(mu[1])}, sum{l + m};
        const auto h{Z0.is_zero() && Z1.is_zero()
                       ? inverse(a)
                       : (l + -m) * inverse(std::remove_cvref_t<decltype(root)>{root.Re.twice(), root.Im.twice()})};
        return {sum.Re.half(), sum.Im.half(), h.Re, h.Im};
      }
    }

    // The rational parts. A logarithm of an algebraic number other than 1 is transcendental, and so is a sum of
    // two with algebraic factors unless it is 0 (Baker); it is 0 only if their ratio is rational (Gelfond, Schneider).
    static constexpr std::size_t EX{limbs_for_bits(6 * F::NBits + 6 * F::LogND + 40)};
    template <center_part P>
    constexpr std::optional<wide_rational<EX>> exact() const
    {
      using X      = wide_sint<EX>;
      using result = std::optional<wide_rational<EX>>;
      const auto ratio = [](X n, X d) { return d < X{0} ? result{{-n, -d}} : result{{n, d}}; };
      const auto zero_if = [](bool zero) { return zero ? result{{X{0}, X{1}}} : result{}; };
      const X    qq{X{Q} * X{Q}}, A0{a0()}, A1{a1()}, z0{Z0}, z1{Z1}, one{1}, two{2}, three{3};
      if constexpr (P.Kind == center_part::kind::scalar)
      {
        if constexpr (F::Sigma > 0)
          return zero_if(X{at(1).q()} * X{at(-1).q()} == qq * qq);
        else if constexpr (F::Sigma == 0)
          return zero_if(X{q0()} == qq);
        else
          return zero_if(X{q0()} * X{q0()} + X{q1()} * X{q1()} == qq * qq);
      }
      else if constexpr (P.Kind == center_part::kind::center)
      {
        if constexpr (F::Sigma > 0)
          return zero_if(q1().is_zero());
        else if constexpr (F::Sigma == 0)
          return ratio(X{q1()}, two * X{q0()});
        else // the angles' sum: 0, and not 2π for two values on the negative axis
          return zero_if(q1().is_zero() && !q0().negative()
                         && !(A1.is_zero() && z1.is_zero() && !(X{0} < z0) && A0.negative()));
      }
      else
      {
        const X w{this->template own<P>()}, m{this->template moved<P>()};
        if (w.is_zero() && m.is_zero())
          return zero_if(true);
        if constexpr (F::Sigma == 0)
        {
          if (z0.is_zero())
            return ratio(three * A0 * (w * A0 - m * A1) - m * z1, three * A0 * A0 * A0);
          // h has the factor w - m·z₁/(2z₀), and the rest is rational.
          if (two * z0 * w == m * z1)
            return ratio(m * (A0 * z1 - two * z0 * A1), two * z0 * X{q0()});
          return std::nullopt;
        }
        else if constexpr (F::Sigma > 0)
        {
          const real_problem p{at(1)}, n{at(-1)};
          const X            u{w + m}, v{w - m};
          if ((u.is_zero() || p.Zz.is_zero()) && (v.is_zero() || n.Zz.is_zero()))
          {
            const X s{u.is_zero() ? one : X{p.A}}, t{v.is_zero() ? one : X{n.A}};
            return ratio(u * t + v * s, two * s * t);
          }
          return zero_if(!u.is_zero() && !v.is_zero() && opposite(p, u, n, v) && this->template tiny<P>());
        }
        else
        {
          // Re(L·β), L = log μ₁ - log μ₂ and β = Y/(2ρ), Y = w - m·i, ρ = √-z: 0 only if L/L̄ = -β̄/β is rational,
          // so ±1: L real and β imaginary, or the reverse. (a·ρ̄)² and (Y·ρ̄)² tell, both -|ρ|⁴/z times a square.
          if (z0.is_zero() && z1.is_zero())
            return ratio(w * A0 - m * A1, A0 * A0 + A1 * A1);
          const auto turned = [&](const X& r, const X& i) // (r + i·I)²·z̄
          {
            const X s{r * r - i * i}, t{two * r * i};
            return std::array{s * z0 + t * z1, t * z0 - s * z1};
          };
          const auto [ar, ai]{turned(A0, A1)};
          const auto [yr, yi]{turned(w, -m)};
          if (!ai.is_zero() || !yi.is_zero())
            return std::nullopt;
          const X    aa{A0 * A0 + A1 * A1};
          const bool imaginary{!ar.negative()}, real{ar.negative() && z0 * z0 + z1 * z1 < aa * aa};
          return zero_if((imaginary && yr.negative()) || (real && X{0} < yr));
        }
      }
    }

    // u·h(p) + v·h(n) = 0 up to a multiple of π in the angles. The two angles (or areas) θ of s + √-z stand in
    // the ratio p : k = |v|/√|z'| : |u|/√|z|, which has to be rational. Then both s + √-z are, up to rational factors,
    // powers p and k of one number: Euclid's algorithm on the exponents ends at an angle of 0,
    // and its numbers never grow past twice the bits of the first ones.
    static constexpr std::size_t EL{limbs_for_bits(32 * (F::NBits + F::LogND) + 96)};
    static constexpr bool opposite(const real_problem& a, const wide_sint<EX>& u, const real_problem& b,
                                   const wide_sint<EX>& v)
    {
      using L = wide_sint<EL>;
      if (u.negative() == v.negative() || a.Zz.is_zero() || b.Zz.is_zero() || a.Zz.negative() != b.Zz.negative())
        return false;
      const auto mag = [](const L& x) { return x.negative() ? -x : x; };
      const L    d{a.Zz}, dd{mag(d)}, zz{dd * mag(L{b.Zz})}, r{eng::isqrt(zz)}; // √-z' = r/|d|·√-d
      if (!(r * r == zz))
        return false;
      using pair = std::array<L, 2>; // s + t·√-d
      const auto reduced = [&](const pair& x) -> pair
      {
        const L g{wide_gcd(mag(x[0]), mag(x[1]))};
        return {x[0] / g, x[1] / g};
      };
      const auto bits = [&](const pair& x) { return std::max(bit_width_of(mag(x[0])), bit_width_of(mag(x[1]))); };
      pair       x{reduced({L{a.A}, L{1}})}, y{reduced({L{b.A} * dd, r})};
      const int  limit{2 * (std::max(bits(x), bits(y)) + bit_width_of(dd))};
      const pair ratio{reduced({mag(L{v}) * dd, mag(L{u}) * r})};
      if (!(ratio[0] + ratio[1] < L{2 * limit}))
        return false;
      int p{static_cast<int>(static_cast<std::int64_t>(ratio[0]))};
      int k{static_cast<int>(static_cast<std::int64_t>(ratio[1]))};
      while (p != 0 && k != 0)
      {
        if (p < k)
        {
          std::swap(p, k);
          std::swap(x, y);
        }
        x = reduced({x[0] * y[0] + d * x[1] * y[1], x[1] * y[0] - x[0] * y[1]});
        p -= k;
        if (bits(x) > limit)
          return false;
      }
      return (p == 0 ? x : y)[1].is_zero();
    }
    // Part P is below what a multiple of π would leave: |u|/√z·π/(2k), with k < 2^(LimitBits).
    template <center_part P>
    constexpr bool tiny() const
    {
      constexpr int  L{F::NBits + F::LogND + 8 + std::bit_width(static_cast<unsigned>(16 * (F::NBits + F::LogND)))};
      constexpr int  W{L + 2 * G + 32};
      const auto     a{this->template part<P, false, W>(compute<W>())};
      using I = wide_sint<eng::limbs_of<decltype(a.Value)> + 2>;
      return a.Scale > L && (a.Value.negative() ? -I{a.Value} : I{a.Value}) + I{a.Error} < I{1} << (a.Scale - L);
    }
  };

  // log x or √x onto CoDomain: a std::expected where x may be outside the domain, or a part outside its range (Named).
  template <class Domain, closed_fn Fn>
  using center_closed_facts =
    std::conditional_t<Fn == closed_fn::log, center_log_facts<Domain>, center_sqrt_facts<Domain>>;
  template <class Domain, class CoDomain, bool Named, closed_fn Fn>
  constexpr auto center_closed(const Domain& x)
  {
    using F      = center_closed_facts<Domain, Fn>;
    using core   = std::conditional_t<Fn == closed_fn::log, center_log_core<F>, center_sqrt_core<F>>;
    using call   = center_call<F, CoDomain>;
    constexpr bool fits{!Named || call::all_fit};
    const core     c{parts_view(x)};
    const auto     run = [&]
    {
      if constexpr (fits)
        return center_store<core, CoDomain>(c);
      else
        return store_named<CoDomain>(center_store<core, typename call::twin>(c));
    };
    if constexpr (F::domain_proven)
      return run();
    else
    {
      using result = std::expected<CoDomain, error>;
      if (!c.in_domain())
        return result{std::unexpect, error::domain_error};
      return result{run()};
    }
  }
} // namespace q::detail::gaexp

namespace q::math::detail
{
  template <class Domain, q::detail::gaexp::closed_fn Fn>
  struct center_closed_kind
  {
    template <class S>
    struct out;
    template <out_spec S>
    struct out<specs<S>>
    {
      using type =
        typename q::detail::gaexp::center_deduced<Domain, S, q::detail::gaexp::center_closed_facts<Domain, Fn>>::type;
    };
    template <class C>
    struct out<named<C>>
    {
      using type = typename q::detail::gaexp::center_named<Domain, C>::type;
    };
    template <class S>
    using output = typename out<S>::type;
    template <class O>
    [[nodiscard]] static constexpr auto eval(const Domain& x)
    {
      return q::detail::gaexp::center_closed<Domain, O, false, Fn>(x);
    }
    template <class O>
    [[nodiscard]] static constexpr auto eval_named(const Domain& x)
    {
      return q::detail::gaexp::center_closed<Domain, O, true, Fn>(x);
    }
  };

  template <class Domain, q::detail::gaexp::closed_fn Fn>
  struct log_kind : std::conditional_t<q::detail::gaexp::center_facts<Domain>::takes, center_closed_kind<Domain, Fn>,
                                       closed_kind<Domain, Fn>>
  {
    static constexpr bool takes =
      q::detail::gaexp::domain_closed<Domain>() || q::detail::gaexp::center_facts<Domain>::takes;
  };
  template <class Domain>
  struct kind<entry::log_fn, 3, Domain> : log_kind<Domain, q::detail::gaexp::closed_fn::log>
  {
  };
  template <class Domain>
  struct kind<entry::sqrt_fn, 3, Domain> : log_kind<Domain, q::detail::gaexp::closed_fn::sqrt>
  {
  };
} // namespace q::math::detail

namespace q::math
{
  // exp, log and sqrt (both call forms) of an argument without a closed form.
#define LIBQ_UNITS_NOT_CLOSED(fn)                                              \
  template <auto... Spec, class D>                                             \
    requires(detail::rank_of<D> == 3 && !detail::kind<detail::entry::fn##_fn, 3, D>::takes) \
  void fn(const D&) = delete (LIBQ_WHY_not_closed_##fn);                       \
  template <class C, class D>                                                  \
    requires(detail::rank_of<D> == 3 && !detail::kind<detail::entry::fn##_fn, 3, D>::takes) \
  void fn(const D&) = delete (LIBQ_WHY_not_closed_##fn);
#define LIBQ_WHY_not_closed_exp                                                                                 \
  "math::exp: no closed form - two parts of the argument commute, and no one blade commutes with every part and is " \
  "the product of each such two"
#define LIBQ_WHY_not_closed_log                                                                                 \
  "math::log: no closed form - two parts of the argument commute, and no one blade commutes with every part and is " \
  "the product of each such two"
#define LIBQ_WHY_not_closed_sqrt                                                                                 \
  "math::sqrt: no closed form - two parts of the argument commute, and no one blade commutes with every part and is " \
  "the product of each such two"
  LIBQ_UNITS_NOT_CLOSED(exp)
  LIBQ_UNITS_NOT_CLOSED(log)
  LIBQ_UNITS_NOT_CLOSED(sqrt)
#undef LIBQ_WHY_not_closed_exp
#undef LIBQ_WHY_not_closed_log
#undef LIBQ_WHY_not_closed_sqrt
#undef LIBQ_UNITS_NOT_CLOSED
} // namespace q::math

#endif // LIBQ_UNITS_DETAIL_GEOALG_LOG_CENTER_HPP
