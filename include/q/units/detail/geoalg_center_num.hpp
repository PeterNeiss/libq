// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Numbers with a bound of their error, on which math::exp, log and sqrt of a multivector whose parts commute compute:
// in fixed point at any precision, and in double-double for the fast path.
// Internal: include <q/units/math.hpp>.
#ifndef LIBQ_UNITS_DETAIL_GEOALG_CENTER_NUM_HPP
#define LIBQ_UNITS_DETAIL_GEOALG_CENTER_NUM_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/geoalg_exp.hpp>
#include <q/units/detail/geoalg_log.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>

namespace q::detail::gaexp
{
  // The common denominator Q of x's parts (Power 1), or Q², as a divisor:
  // where the type tells it (Fixed), the fast path multiplies by the inverse.
  template <class Q, int Power, bool Fixed, class Z>
  struct center_denominator
  {
    Z Value;
#ifndef LIBQ_MATH_NO_FP
    static constexpr bool Known{Fixed};
    static consteval ddk::dd inverse()
    {
      const ddk::dd q{eng::dd_of(Q::value())}, r{ddk::div(ddk::dd{1, 0}, q)};
      return Power == 1 ? r : ddk::mul(r, r);
    }
    static consteval bool exact() { return eng::is_pow2(Q::value()); }
#endif
  };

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
    template <std::size_t E, class Q, int Power, bool Fixed>
    static constexpr ball of(const wide_sint<E>& n, const center_denominator<Q, Power, Fixed, wide_sint<E>>& d)
    {
      return of(n, d.Value);
    }
    static constexpr ball one() { return {eng::one_q<K>(S), 0}; }
    static constexpr ball pi() { return {static_cast<I>(eng::pi_q<S>), 1}; }
    static constexpr ball nothing_known() { return {I{0}, unknown}; }
    constexpr bool   zero() const { return V.is_zero() && Error == 0; }
    constexpr bool   negative() const { return V.negative(); }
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

  // log a, a > 0.
  template <int S, std::size_t K>
  constexpr ball<S, K> log(const ball<S, K>& a)
  {
    const double l{a.least()};
    if (!(l > 0) || a.V.negative())
      return ball<S, K>::nothing_known();
    const auto one{ball<S, K>::one()};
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
        return ball<S, K>::nothing_known();
      const eng::fixed_approx<K> r{eng::atan_fixed<S>(t.V, 0)};
      return {r.Value, (static_cast<double>(r.Error) + t.Error) * B::up + 1};
    };
    const bool y_neg{y.V.negative()}, x_neg{x.V.negative()};
    const B    pi{B::pi()};
    if (y.zero())
      return !x.clear() ? ball<S, K>::nothing_known() : x_neg ? pi : B{};
    if (eng::magnitude(x.V) < eng::magnitude(y.V)) // ±π/2 - atan(x/y)
      return (y_neg ? -pi.half() : pi.half()) - atan(x / y);
    const B t{atan(y / x)};
    if (!x_neg)
      return t;
    return !y.clear() ? ball<S, K>::nothing_known() : y_neg ? t - pi : t + pi;
  }

#ifndef LIBQ_MATH_NO_FP
  // The same in double-double: V within Error of the number, absolutely, with the logarithm and the other functions of
  // one of dd.hpp's sets of kernels. Each operation adds its own error (dd.hpp), and `tiny` for what underflows.
  template <class Set>
  struct dd_ball
  {
    static constexpr double unknown{std::numeric_limits<double>::infinity()};
    static constexpr double up{1 + 0x1p-40};
    ddk::dd V{0, 0};
    double  Error{0};

    // An integer: its top 126 bits, within 2^-125 of it, and those within 3U² as a dd.
    template <std::size_t E>
    static dd_ball of(const wide_sint<E>& n)
    {
      if (n.is_zero())
        return {};
      ddk::dd v;
      if constexpr (E == 1)
        v = eng::dd_of(static_cast<std::int64_t>(n));
      else if constexpr (E == 2)
        v = eng::dd_of(n);
      else
      {
        const int sh{std::max(bit_width_of(eng::magnitude(n)) - 126, 0)};
        v = ddk::scale(eng::dd_of(static_cast<wide_sint<2>>(n >> sh)), sh);
      }
      return {v, E == 1 ? 0.0 : 5 * fpk::unit_roundoff2 * __builtin_fabs(v.Hi)};
    }
    template <std::size_t E>
    static dd_ball of(const wide_sint<E>& n, const wide_sint<E>& d) // n/d, d > 0
    {
      return of(n) / of(d);
    }
    template <std::size_t E, class Q, int Power, bool Fixed>
    static dd_ball of(const wide_sint<E>& n, const center_denominator<Q, Power, Fixed, wide_sint<E>>& d)
    {
      using D = center_denominator<Q, Power, Fixed, wide_sint<E>>;
      if constexpr (!Fixed)
        return of(n, d.Value);
      else
      {
        const dd_ball     a{of(n)};
        constexpr ddk::dd i{D::inverse()};
        if constexpr (D::exact())
          return {{a.V.Hi * i.Hi, a.V.Lo * i.Hi}, a.Error * i.Hi};
        else // the inverse within 32U² of itself, its square within 72U²
          return a * dd_ball{i, 80 * fpk::unit_roundoff2 * i.Hi};
      }
    }
    static dd_ball one() { return {{1, 0}, 0}; }
    static dd_ball pi() { return {ddk::consts<ddk::dd>::Pi, 4 * ddk::table_err}; }
    static dd_ball nothing_known() { return {{0, 0}, unknown}; }
    bool   zero() const { return V.Hi == 0 && Error == 0; }
    bool   negative() const { return V.Hi < 0; }
    double size() const { return __builtin_fabs(V.Hi) * up; }
    double least() const { return __builtin_fabs(V.Hi) * (1 - 0x1p-40) - Error; }
    bool   clear() const { return least() > 0; }

    friend dd_ball operator-(const dd_ball& a) { return {ddk::neg(a.V), a.Error}; }
    // Two sums are exact, and the low parts' roundings are at most U² and 2U² of |a| + |b|: also where they cancel.
    friend dd_ball operator+(const dd_ball& a, const dd_ball& b)
    {
      const ddk::dd s{ddk::two_sum(a.V.Hi, b.V.Hi)};
      return {ddk::two_sum(s.Hi, s.Lo + (a.V.Lo + b.V.Lo)),
              (a.Error + b.Error + 4 * fpk::unit_roundoff2 * (a.size() + b.size())) * up};
    }
    friend dd_ball operator-(const dd_ball& a, const dd_ball& b) { return a + -b; }
    friend dd_ball operator*(const dd_ball& a, const dd_ball& b)
    {
      if (a.zero() || b.zero())
        return {};
      const double x{a.size()}, y{b.size()};
      return {ddk::mul(a.V, b.V), (x * b.Error + y * a.Error + a.Error * b.Error + 9 * fpk::unit_roundoff2 * x * y) * up
                                    + fpk::tiny};
    }
    friend dd_ball operator/(const dd_ball& a, const dd_ball& b)
    {
      if (a.zero())
        return {};
      const double l{b.least()};
      if (!(l > 0) || !(a.Error < unknown))
        return nothing_known();
      const ddk::dd q{ddk::div(a.V, b.V)};
      const double  m{__builtin_fabs(q.Hi)};
      return {q, ((a.Error + m * b.Error) / l + 33 * fpk::unit_roundoff2 * m) * up + fpk::tiny};
    }
    dd_ball half() const { return {ddk::scale(V, -1), Error * 0.5 + fpk::tiny}; }
    dd_ball twice() const { return {ddk::scale(V, 1), Error * 2}; }
    friend dd_ball sqrt(const dd_ball& a)
    {
      if (a.zero())
        return {};
      if (!(a.least() > 0) || a.negative())
        return nothing_known();
      const ddk::dd r{ddk::sqrt(a.V)};
      return {r, (a.Error / r.Hi + 8 * fpk::unit_roundoff2 * r.Hi) * up + fpk::tiny};
    }
    friend dd_ball log(const dd_ball& a)
    {
      const double l{a.least()};
      if (!(l > 0) || a.negative())
        return nothing_known();
      const ddk::dd v{Set::log(a.V)};
      return {v, (Set::log_bound(v.Hi) + a.Error / l) * up + fpk::tiny};
    }
    // An error of e in (x, y) turns it by at most asin(e/r), r ≥ |x|, |y|.
    friend dd_ball angle_of(const dd_ball& y, const dd_ball& x)
    {
      if (y.zero())
        return !x.clear() ? nothing_known() : x.negative() ? pi() : dd_ball{};
      const double e{(x.Error + y.Error) / std::max(x.least(), y.least())};
      if (!(e >= 0 && e < 0x1p-10) || !(y.clear() || (x.clear() && !x.negative())))
        return nothing_known();
      return {Set::atan2(y.V, x.V), (Set::atan2_err() + 1.01 * e) * up + fpk::tiny};
    }
    friend dd_ball exp(const dd_ball& a)
    {
      if (a.zero())
        return one();
      if (!(a.size() <= 700 && a.Error < 0x1p-10))
        return nothing_known();
      const ddk::dd v{Set::exp_value(a.V)};
      return {v, (Set::exp_rel(a.V.Hi) + 1.01 * a.Error) * v.Hi * up + fpk::tiny};
    }
    friend std::array<dd_ball, 2> cos_and_sin(const dd_ball& a)
    {
      if (a.zero())
        return {one(), {}};
      if (!(a.size() <= 0x1p20))
        return {nothing_known(), nothing_known()};
      const ddk::sincos_t v{Set::sincos(a.V)};
      const double        e{(Set::trig_bound(a.V.Hi) + a.Error) * up};
      return {dd_ball{v.Cos, e}, dd_ball{v.Sin, e}};
    }
  };
#endif

  // Complex numbers of either.
  template <class B>
  struct complex_ball
  {
    B Re{}, Im{};
    friend constexpr complex_ball operator-(const complex_ball& a) { return {-a.Re, -a.Im}; }
    friend constexpr complex_ball operator+(const complex_ball& a, const complex_ball& b)
    {
      return {a.Re + b.Re, a.Im + b.Im};
    }
    friend constexpr complex_ball operator*(const complex_ball& a, const complex_ball& b)
    {
      return {a.Re * b.Re - a.Im * b.Im, a.Re * b.Im + a.Im * b.Re};
    }
    constexpr complex_ball half() const { return {Re.half(), Im.half()}; }
    constexpr complex_ball twice() const { return {Re.twice(), Im.twice()}; }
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
      if (!a.Re.negative())
      {
        const B u{sqrt((r + a.Re).half())};
        return {u, a.Im / u.twice()};
      }
      const B v{sqrt((r - a.Re).half())};
      if (a.Im.zero())
        return {B{}, v};
      if (!a.Im.clear())
        return {B::nothing_known(), B::nothing_known()};
      return a.Im.negative() ? complex_ball{-a.Im / v.twice(), -v} : complex_ball{a.Im / v.twice(), v};
    }
  };

  // What a function of x has over the central blade I: C + G·y, with C and G each as u₀ + u₁ I.
  template <class B>
  struct center_values
  {
    B C0, C1, G0, G1;
  };
} // namespace q::detail::gaexp

#endif // LIBQ_UNITS_DETAIL_GEOALG_CENTER_NUM_HPP
