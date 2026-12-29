// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Internal: the logarithm and the square root of a multivector (math::log, math::sqrt),
// included by units/math.hpp after exp (units/detail/geoalg_exp.hpp, whose domain facts and output rules they share).
//
// The closed form on exp's domain: x = s + y, every two parts of y anticommute, so y·y = −z is a scalar, and
//   log x = ½·log(s² + z) + y·f,
//   f = atan2(√z, s)/√z     for z > 0 (complex numbers, quaternions, rotors),
//       atanh(√−z/s)/√−z    for z < 0 (boosts, split-complex; √−z < s),
//       1/s                 for z = 0 (dual numbers, light-like y).
// The domain is s² + z > 0, and s > 0 where z ≤ 0, but for the principal value of a negative complex number,
// log(−r) = log r + π i (one blade, squaring to −1). Where the argument's type proves the domain the result is plain,
// else a std::expected with error::domain_error.
//
// The square root: with m = √(s² + z) and w = √(2(s + m)), √x = w/2 + y/w (for z ≥ 0 and z < 0 alike:
// (w/2)² + y·y/w² = s and 2·(w/2)·y/w = y). The domain is s² + z ≥ 0 and s + m > 0, or x = 0;
// the principal value of a negative complex number is √(−r) = √r i.
//
// Every part is correctly rounded onto its own grid by its own mode: in double, else in double-double,
// each part from its error bound (closed_fast), else on the exact engine (closed_exact).
#ifndef LIBQ_UNITS_DETAIL_GEOALG_LOG_HPP
#define LIBQ_UNITS_DETAIL_GEOALG_LOG_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/geoalg_exp.hpp>
#include <q/units/detail/geoalg_exp_center.hpp>

#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <tuple>
#include <utility>

namespace q::detail::gaexp
{
  namespace anchoring = ::q::math::detail::entry::anchoring;

  // v·2^-S as a double, from v's top bits, for any S.
  template <std::size_t K>
  constexpr double scaled_double(const wide_sint<K>& v, int S) noexcept
  {
    const bool         neg{v.negative()};
    const wide_sint<K> a{neg ? -v : v};
    const int          b{bit_width_of(a)}; // the hidden friend (ADL), not big_int's
    const int          sh{b > 62 ? b - 62 : 0};
    const double       r{::q::detail::ldexp(static_cast<double>((a >> sh).Word[0]), sh - S)}; // below 2^62
    return neg ? -r : r;
  }

  // The errors below are doubles, in units 2^-S: a quotient by a small number (a part of 2^-64 and less) multiplies its
  // error by more than 64 bits hold, at every precision. approx_within takes the last one, on a coarser scale.

  // The error of t = div_q(x, y, S), x within ex units and y within ey units:
  // the derivatives 1/y and t/y in real terms, plus the truncation; infinite where y may be 0.
  template <int S, std::size_t K>
  constexpr double quotient_error(const wide_sint<K>& y, double ex, double ey, const wide_sint<K>& t) noexcept
  {
    const double yl{scaled_double(y.negative() ? -y : y, S) - ::q::detail::ldexp(ey, -S)};
    const double tr{scaled_double(t.negative() ? -t : t, S)};
    return yl > 0 ? (ex + tr * ey) / yl * (1 + 0x1p-40) + 2 : std::numeric_limits<double>::infinity();
  }

  // v at scale S within e units.
  template <std::size_t K>
  constexpr eng::approx<K> approx_of(const wide_sint<K>& v, int S, double e) noexcept
  {
    return e < 0x1p1000 ? eng::approx_within<60>(v, S, e) : eng::approx<K>::unresolved(S);
  }

  // Sign·b·f for f at scale Sc within df units, |b| < 2^Mb: an approx.
  template <std::size_t K, std::size_t E>
  constexpr eng::approx<K>
  times_part(const wide_sint<K>& f, double df, int Sc, const wide_rational<E>& b, int sign, int Mb)
  {
    using J = wide_sint<K + E + 1>;
    const wide_sint<K> v {static_cast<wide_sint<K>>(eng::nearest_div(J{f} * J{b.Num}, J{b.Den}))};
    const double       bd{static_cast<double>(b)}, most{::q::detail::ldexp(1.0, Mb)};
    const double       ab{bd < 0 ? -bd : bd};
    const double       e {df * (ab < most ? ab : most) * (1 + 0x1p-40) + 2};
    return approx_of(sign < 0 ? -v : v, Sc, e);
  }

  // √q for a rational square q ≥ 0 (n·d a perfect square: √(n/d) = √(n·d)/d), else nothing.
  template <std::size_t EB>
  constexpr std::optional<wide_rational<EB>> exact_sqrt(const wide_rational<EB>& q)
  {
    using W = wide_sint<2 * EB>;
    const W p{W{q.Num} * W{q.Den}};
    if (p.negative())
      return std::nullopt;
    const W r{eng::isqrt(p)};
    if (!(r * r == p))
      return std::nullopt;
    return wide_rational<EB>{static_cast<wide_sint<EB>>(r), q.Den};
  }

  // One part of log x on the integer path: the scalar part (Scalar), or y's part Part, with Sign the sign
  // of CoDomain's part against its blade. A is s, Y[j] y's part j with its own blade's sign, exactly.
  // G guard bits cover the quotients, by |s| and √|z| where they are not 0 (at least 2^-Rs and 2^-Rz/2 on the grids)
  // and by s − √−z (at least (s² + z)/2s), and the factor |bⱼ| < 2^Mb.
  template <std::size_t E, std::size_t N, std::array<signed char, N> Sq, int G, int Mb, bool Principal>
  struct ga_log_core
  {
    static constexpr std::size_t EZ = 2 * N * E + 1;
    static constexpr std::size_t EQ = EZ + 2 * E + 1;
    static constexpr std::size_t EX = 2 * E + 1;
    wide_rational<E>                A;
    std::array<wide_rational<E>, N> Y;
    bool                            Scalar;
    std::size_t                     Part;
    int                             Sign;

    // z = Σ -sqⱼ·yⱼ², and s² + z, exactly.
    constexpr wide_rational<EZ> z_exact() const noexcept { return z_of<EZ>(Y, Sq); }
    constexpr wide_rational<EQ> q_exact() const noexcept
    {
      using QI = wide_sint<EQ>;
      const wide_rational<EZ> z{z_exact()};
      const QI                an{A.Num}, ad{A.Den};
      return {an * an * QI{z.Den} + QI{z.Num} * ad * ad, ad * ad * QI{z.Den}};
    }

    // The rational results: the scalar part at s² + z = 1 (0), a blade part whose coefficient is 0,
    // and y/s where y·y = 0. Elsewhere log is transcendental (Lindemann–Weierstrass), π included.
    constexpr eng::maybe_exact<EX> exact() const
    {
      using R  = wide_rational<EX>;
      using RI = wide_sint<EX>;
      if (Scalar)
        return eng::is_one(q_exact()) ? eng::maybe_exact<EX>{R{RI{0}, RI{1}}} : std::nullopt;
      const wide_rational<E>& b{Y[Part]};
      const bool              z0{eng::is_zero(z_exact())};
      if (z0 && A.Num.negative()) // the principal value π of a negative complex number
        return std::nullopt;
      if (eng::is_zero(b))
        return R{RI{0}, RI{1}};
      if (z0)
      {
        const RI n{RI{b.Num} * RI{A.Den}};
        return R{Sign < 0 ? -n : n, RI{b.Den} * RI{A.Num}};
      }
      return std::nullopt;
    }

    template <int W>
    constexpr auto run() const
    {
      constexpr int T{W + 12 + G};
      using I = eng::fixed_t<T + 2 * G + 16>;
      constexpr std::size_t K{eng::limbs_of<I>};
      using eng::approx;
      if (Scalar) // ½·log(s² + z): log at scale T is the half at scale T + 1
      {
        const eng::fixed_approx<K> l{eng::log_exact<T, K, eng::fraction_bits<EQ>>(q_exact())};
        return approx<K>{l.Value, T + 1, l.Error};
      }
      const wide_rational<EZ> z{z_exact()};
      if (eng::is_zero(z)) // the principal value: log(−r) = log r + π·i
      {
        const I p{static_cast<I>(eng::pi_q<T>)};
        return approx<K>{Sign < 0 ? -p : p, T, 1};
      }
      const auto times_b = [&](const I& f, double df, int Sc)
      {
        return times_part(f, df, Sc, Y[Part], Sign, Mb);
      };
      const I s{eng::to_q<T, K>(A)}; // within ½ unit
      if (!z.Num.negative())         // z > 0: f = atan2(√z, s)/√z
      {
        const I r {static_cast<I>(eng::sqrt_exact_q<T, K, eng::fraction_bits<EZ>>(z))}; // within 1 unit
        const I as{s.negative() ? -s : s};
        I      th; // θ = atan2(√z, s) in (0, π], within et: atan's own error and, its slope at most 1, its argument's
        double et;
        if (!(as < r)) // |s| ≥ √z: atan(√z/|s|), or π − it for s < 0
        {
          const I                    t{eng::div_q(r, as, T)};
          const eng::fixed_approx<K> a{eng::atan_fixed<T>(t, 0)};
          th = s.negative() ? static_cast<I>(eng::pi_q<T>) - a.Value : a.Value;
          et = static_cast<double>(a.Error) + 1 + quotient_error<T>(as, 1.0, 1.0, t);
        }
        else // π/2 − atan(s/√z)
        {
          const I                    t{eng::div_q(s, r, T)};
          const eng::fixed_approx<K> a{eng::atan_fixed<T>(t, 0)};
          th = static_cast<I>(eng::pi_q<T - 1>) - a.Value;
          et = static_cast<double>(a.Error) + 1 + quotient_error<T>(r, 1.0, 1.0, t);
        }
        const I f{eng::div_q(th, r, T)};
        return times_b(f, quotient_error<T>(r, et, 1.0, f), T);
      }
      // z < 0: f = atanh(λ/s)/λ = log((s + λ)/(s − λ))/(2λ), λ = √−z < s.
      const wide_rational<EZ> mz{-z.Num, z.Den};
      const I                 l  {static_cast<I>(eng::sqrt_exact_q<T, K, eng::fraction_bits<EZ>>(mz))};
      const I                 den{s - l};
      if (!(den > I{2}))
        return approx<K>::unresolved(T);
      const I                    a {eng::div_q(s + l, den, T)}; // ≥ 1
      const eng::fixed_approx<K> lg{eng::log_fixed<T>(a, 0)};
      // log's slope at a is 1/a: a's error moves it by that over the least a of the interval.
      const double ea{quotient_error<T>(den, 2.0, 2.0, a)};
      const double al{scaled_double(a, T) - ::q::detail::ldexp(ea, -T)};
      if (!(al > 0))
        return approx<K>::unresolved(T);
      const double el{static_cast<double>(lg.Error) + ea / al * (1 + 0x1p-40)};
      const I      f2{eng::div_q(lg.Value, l, T)}; // 2f at scale T, f at scale T + 1
      return times_b(f2, quotient_error<T>(l, el, 1.0, f2), T + 1);
    }
  };

  // One part of √x on the integer path, with the log core's inputs.
  template <std::size_t E, std::size_t N, std::array<signed char, N> Sq, int G, int Mb, bool Principal>
  struct ga_sqrt_core : ga_log_core<E, N, Sq, G, Mb, Principal>
  {
    using base = ga_log_core<E, N, Sq, G, Mb, Principal>;
    using base::A, base::Y, base::Scalar, base::Part, base::Sign;
    static constexpr std::size_t EQ = base::EQ;
    static constexpr std::size_t EB = 2 * EQ + 2 * E + 4;

    constexpr bool all_zero() const noexcept
    {
      bool z{eng::is_zero(A)};
      for (const auto& y : Y)
        z = z && eng::is_zero(y);
      return z;
    }
    constexpr bool principal_case() const noexcept
    {
      return Principal && eng::is_zero(this->z_exact()) && A.Num.negative();
    }

    // The rational results: √x = 0 at x = 0, a zero coefficient, √(−r) of a square r, and m and (s + m)/2 both squares
    // (√(3 + 4i) = 2 + i). Else m or w is irrational, and so is every part with a coefficient.
    constexpr eng::maybe_exact<EB> exact() const
    {
      using R  = wide_rational<EB>;
      using RI = wide_sint<EB>;
      const auto widen = [](const auto& x) { return R{RI{x.Num}, RI{x.Den}}; };
      const R    zero{RI{0}, RI{1}};
      if (all_zero())
        return zero;
      if (principal_case())
      {
        if (Scalar)
          return zero;
        const auto r{exact_sqrt(R{RI{-A.Num}, RI{A.Den}})};
        if (!r)
          return std::nullopt;
        return Sign < 0 ? R{-r->Num, r->Den} : *r;
      }
      if (!Scalar && eng::is_zero(Y[Part]))
        return zero;
      const auto m{exact_sqrt(widen(this->q_exact()))};
      if (!m)
        return std::nullopt;
      const auto rt{exact_sqrt((widen(A) + *m) * R{RI{1}, RI{2}})};
      if (!rt || eng::is_zero(*rt))
        return std::nullopt;
      if (Scalar)
        return *rt;
      R b{widen(Y[Part])};
      if (Sign < 0)
        b.Num = -b.Num;
      return b / (*rt * R{RI{2}, RI{1}});
    }

    template <int W>
    constexpr auto run() const
    {
      constexpr int T{W + 12 + G};
      using I = eng::fixed_t<T + 2 * G + 16>;
      constexpr std::size_t K{eng::limbs_of<I>};
      using eng::approx;
      if (principal_case()) // √(−r) = √r i: the blade part (the scalar part is exactly 0)
      {
        const I r{static_cast<I>(eng::sqrt_exact_q<T, K, eng::fraction_bits<E>>(wide_rational<E>{-A.Num, A.Den}))};
        return approx<K>{Sign < 0 ? -r : r, T, 2};
      }
      const I s {eng::to_q<T, K>(A)};                                                              // within ½ unit
      const I m {static_cast<I>(eng::sqrt_exact_q<T, K, eng::fraction_bits<EQ>>(this->q_exact()))}; // within 1 unit
      const I t2{(s + m) << 1};                                                                    // within 3 units
      if (!(t2 > I{16}))
        return approx<K>::unresolved(T);
      const I      w {eng::sqrt_q(t2, T)};
      const double wr{scaled_double(w, T)};
      // w = √t2: a t2 within 4 units of at least 17 moves w by 4/(w + w′) ≤ 4/(1.8w)
      // units (w in real terms), and the floor by 1.
      const double ew{4.0 / (1.8 * wr) * (1 + 0x1p-30) + 2};
      if (Scalar) // w/2: w at scale T + 1
        return approx_of(w, T + 1, ew);
      const I g{eng::div_q(eng::one_q<K>(T), w, T)}; // 1/w
      return times_part(g, quotient_error<T>(w, 0.0, ew, g), T, Y[Part], Sign, Mb);
    }
  };

  // What the types tell about log over Domain: the guard bits, the domain proof, and bounds on each output part.
  template <class Domain>
  struct log_facts : domain_facts<Domain>
  {
    using B = domain_facts<Domain>;
    using B::N, B::sq, B::has_scalar, B::scalar_index, B::yidx, B::has_neg, B::has_pos, B::all_neg;
    using typename B::DP;
    template <std::size_t J>
    using ypart = typename B::template ypart<J>;

    template <class V>
    static consteval int recip_bits() // a nonzero |v| on V's grid is at least 2^-recip_bits
    {
      static_assert(notch_of<V> != 0 && ::q::detail::anchored<V>,
                    "math::log: the argument's parts are on notched grids through 0");
      return ::q::detail::grid_denominator(notch_of<V>).bit_width();
    }
    static constexpr int Rs = []
    {
      if constexpr (has_scalar)
        return recip_bits<num_t<std::tuple_element_t<scalar_index, DP>>>();
      else
        return 0;
    }();
    // A nonzero z = Σ ±(kⱼ·nⱼ)² is at least 1 over the product of the notches' squared denominators.
    static constexpr int Rz = []<std::size_t... J>(std::index_sequence<J...>)
    {
      return (0 + ... + (2 * recip_bits<num_t<ypart<J>>>()));
    }(std::make_index_sequence<N>{});
    static constexpr int Ms = []
    {
      if constexpr (has_scalar)
        return eng::in_mag<num_t<std::tuple_element_t<scalar_index, DP>>>;
      else
        return 1;
    }();
    static constexpr int Mb = []<std::size_t... J>(std::index_sequence<J...>)
    {
      return std::max({1, eng::in_mag<num_t<ypart<J>>>...});
    }(std::make_index_sequence<N>{});
    static constexpr int Rq = 2 * Rs + Rz;
    static constexpr int G{Mb + Rs + Rz + Rq + 2 * Ms + 24};

    // log(−r) = log r + π i: one blade, squaring to −1.
    static constexpr bool principal = N == 1 && sq[0] < 0;
    // z = 0 with y ≠ 0 is possible: a null part, or squares of both signs.
    static constexpr bool zero_square = !has_neg || has_pos || std::ranges::find(sq, 0) != sq.end();

    template <class V>
    static consteval bool never_zero()
    {
      return grid_number{0} < lower_of<V> || upper_of<V> < grid_number{0};
    }
    static constexpr bool y_never_zero = []<std::size_t... J>(std::index_sequence<J...>)
    {
      return (false || ... || never_zero<num_t<ypart<J>>>());
    }(std::make_index_sequence<N>{});
    // Σ max|yⱼ|² over the parts that square to +1: −z is at most it.
    static constexpr grid_number pos_squares = []<std::size_t... J>(std::index_sequence<J...>)
    {
      grid_number pos{0};
      ((sq[J] > 0 ? (pos = pos + abs_bound<num_t<ypart<J>>> * abs_bound<num_t<ypart<J>>>, 0) : 0), ...);
      return pos;
    }(std::make_index_sequence<N>{});
    // s² + Σ yⱼ² is at most max_q.
    static constexpr double max_q = []<std::size_t... J>(std::index_sequence<J...>)
    {
      double q{0};
      if constexpr (has_scalar)
      {
        constexpr double s{max_abs<num_t<std::tuple_element_t<scalar_index, DP>>>};
        q = s * s;
      }
      ((q += max_abs<num_t<ypart<J>>> * max_abs<num_t<ypart<J>>>), ...);
      return q;
    }(std::make_index_sequence<N>{});

    // The domain from the types: s > 0 and s² above every positive part of y·y (then s² + z > 0 and s > √−z);
    // or every square −1 and a part of y never 0 (z > 0); or one blade squaring to −1 and either part never 0.
    static constexpr bool domain_proven = []
    {
      if constexpr (has_scalar)
      {
        using S = num_t<std::tuple_element_t<scalar_index, DP>>;
        if (grid_number{0} < lower_of<S> && pos_squares < lower_of<S> * lower_of<S>)
          return true;
      }
      if (all_neg && y_never_zero)
        return true;
      if constexpr (principal && has_scalar)
        return never_zero<num_t<std::tuple_element_t<scalar_index, DP>>>();
      return false;
    }();
    // Upper bounds on the result's parts: |½ log q| for q in [2^-Rq, s² + Σ yⱼ²];
    // a blade part at most π (z > 0: |yⱼ|·θ/√z ≤ θ ≤ π), ½·log((s + λ)²/q) (z < 0), and |yⱼ|/|s| (z = 0).
    static constexpr double scalar_bound = []
    {
      // q is at least 2^-Rq; at least s² where no square is positive (z ≥ 0) and s is never 0.
      double lo{Rq * 0.6931471805599453};
      if constexpr (has_scalar && !has_pos)
      {
        using Sn = num_t<std::tuple_element_t<scalar_index, DP>>;
        if constexpr (never_zero<Sn>())
        {
          const double m{grid_number{0} < lower_of<Sn> ? static_cast<double>(lower_of<Sn>)
                                                        : -static_cast<double>(upper_of<Sn>)};
          lo = m >= 1 ? 0.0 : -2 * __builtin_log(m) * (1 + 0x1p-30);
        }
      }
      const double hi{max_q > 1 ? __builtin_log(max_q) : 0.0};
      return 0.5 * (hi > lo ? hi : lo) * (1 + 0x1p-20) + 0x1p-20;
    }();
    static constexpr double part_bound = []
    {
      double m{principal || has_neg ? 3.1415926535897932 * (1 + 0x1p-20) : 0.0};
      if (has_pos)
        m = std::max(m, 0.5 * (2 * Ms + 2 + Rq) * 0.6931471805599453 * (1 + 0x1p-20) + 0x1p-20);
      if (zero_square)
        m = std::max(m, ::q::detail::ldexp(1.0, Mb + Rs));
      return m;
    }();

    // √x: the scalar part w/2 ≤ √max(m, s) ≤ (s² + Σ yⱼ²)^¼; a blade part |yⱼ|/w ≤ √m too (z > 0: yⱼ²/w² ≤ (m − s)/2;
    // z < 0: ≤ √λ ≤ √s), √r for the principal value, and |yⱼ|/(2√s) ≤ 2^Mb·2^(Rs/2) where z = 0 with y ≠ 0.
    static constexpr double sqrt_scalar_bound = __builtin_sqrt(__builtin_sqrt(max_q)) * (1 + 0x1p-20) + 0x1p-20;
    static constexpr double sqrt_part_bound =
      zero_square ? std::max(sqrt_scalar_bound, ::q::detail::ldexp(1.0, Mb + Rs / 2 + 1)) : sqrt_scalar_bound;
    // √x's domain from the types: every square −1, and one blade (the principal value), s ≥ 0, or y never 0;
    // or s > 0 with s² at least every positive part of y·y.
    static constexpr bool sqrt_domain_proven = []
    {
      if constexpr (has_scalar)
      {
        using S = num_t<std::tuple_element_t<scalar_index, DP>>;
        if (all_neg && grid_number{0} <= lower_of<S>)
          return true;
        if (grid_number{0} < lower_of<S> && pos_squares <= lower_of<S> * lower_of<S>)
          return true;
      }
      return all_neg && (principal || y_never_zero);
    }();
  };

  // The two functions of the closed form here.
  enum class closed_fn : unsigned char { log, sqrt };
  template <closed_fn Fn, class L>
  inline constexpr double scalar_bound_of = Fn == closed_fn::log ? L::scalar_bound : L::sqrt_scalar_bound;
  template <closed_fn Fn, class L>
  inline constexpr double part_bound_of_fn = Fn == closed_fn::log ? L::part_bound : L::sqrt_part_bound;
  template <closed_fn Fn, class L>
  inline constexpr bool domain_proven_of = Fn == closed_fn::log ? L::domain_proven : L::sqrt_domain_proven;

  // The output of log or √ over Domain: deduced as exp's, on [-L, L] with L the part's bound rounded up onto the notch.
  template <class Domain, closed_fn Fn>
  constexpr double closed_bound(std::size_t j)
  {
    using D = log_facts<Domain>;
    return j == D::N ? scalar_bound_of<Fn, D> : part_bound_of_fn<Fn, D>;
  }
  template <class Domain, ::q::math::detail::out_spec S, closed_fn Fn>
  struct closed_deduced : deduced_on<Domain, S, closed_bound<Domain, Fn>>
  {
    static_assert(closed_deduced::notch != 0,
                  "math::log, math::sqrt: a deduced output takes the argument's notch - its parts need one, or name "
                  "it: log<per<K>>(x)");
  };

  // Whether part Q of a named output C holds every value (as part_fits does for exp).
  template <class Domain, class CoDomain, std::size_t Q, closed_fn Fn>
  consteval bool closed_part_fits()
  {
    using F = facts<Domain, CoDomain>;
    using L = log_facts<Domain>;
    constexpr double m{F::src[Q].Kind == part_source::scalar ? scalar_bound_of<Fn, L> : part_bound_of_fn<Fn, L>};
    return part_holds<F, Q, m>();
  }

#ifndef LIBQ_MATH_NO_FP
  // The fast tiers: every part in double (parts of up to ga_fp_limit bits), else in double-double,
  // each decided onto its own grid from its error bound; where one part stays undecided, or the domain is not clear,
  // the exact engine does the whole call.
  //
  // A tier's arithmetic: its real numbers; Op, at least every operation's relative error (a sum's is of |a| + |b|);
  // log, atan2 and atanh with their absolute bounds; and Widen, the margin on a part's bound.
  template <int T>
  struct double_arithmetic
  {
    using real = double;
    static constexpr real   one{1};
    static constexpr double Op = fpk::unit_roundoff, Widen = 1 + 0x1p-16;
    template <class In>
    static constexpr double input_rel = eng::input_rel<In>;
    template <class In>
    static double read(const In& x)
    {
      return eng::input_double(x);
    }
    static double hi(double x) { return x; }
    static double neg(double x) { return -x; }
    static double add(double x, double y) { return x + y; }
    static double mul(double x, double y) { return x * y; }
    static double div(double x, double y) { return x / y; }
    static double sqrt(double x) { return fpk::fp_sqrt(x); }
    static double half(double x) { return 0.5 * x; }
    static double log(double x, double& bound) { return fpk::log_k<T>::log(x, bound); }
    static double atan2(double y, double x, double& bound) { return fpk::atan_k<T>::atan2(y, x, bound); }
    static double atanh(double x, double& bound) { return fpk::log_k<T>::atanh(x, bound); }
    template <class O>
    static bool decide(double v, double bound, O& out)
    {
      return eng::fp_decide<O>(v, bound, out);
    }
  };
  // Over a set of dd.hpp's kernels. The quotient is the least exact operation here.
  template <class Set>
  struct dd_arithmetic
  {
    using real = ddk::dd;
    static constexpr real   one{1, 0};
    static constexpr double Op = ddk::div_err, Widen = 2;
    template <class In>
    static constexpr double input_rel = eng::dd_input_rel<In>;
    template <class In>
    static real read(const In& x)
    {
      return eng::dd_read(x);
    }
    static double hi(real x) { return x.Hi; }
    static real   neg(real x) { return ddk::neg(x); }
    static real   add(real x, real y) { return ddk::add(x, y); }
    static real   mul(real x, real y) { return ddk::mul(x, y); }
    static real   div(real x, real y) { return ddk::div(x, y); }
    static real   sqrt(real x) { return ddk::sqrt(x); }
    static real   half(real x) { return ddk::scale(x, -1); }
    static real   log(real x, double& bound) { return Set::log(x, bound); }
    static real   atan2(real y, real x, double& bound) { return Set::atan2(y, x, bound); }
    static real   atanh(real x, double& bound) { return Set::atanh(x, bound); }
    template <class O>
    static bool decide(real v, double bound, O& out)
    {
      return eng::dd_decide<O>(v, bound, out);
    }
  };

  // The quick pass: log and √ of s + y where every blade squares to -1 and every input is a double, for notches past
  // the double tier's. It works on pairs as exp's (geoalg_exp.hpp), with one rounding decision per part.
  //
  // log: v = ½·ln q, q = s² + z as a pair, whose low part joins the kernel's as q.Lo/q.Hi.
  // θ = atan2(λ, s) = atan t + (π for s < 0), t = λ/s rounded: what t leaves, r = λ − t·s, moves atan t by
  // (r/s)/(1 + t²) = r·s/q. A part is θ·yⱼ/λ. With one blade λ is y itself, and π takes its sign.
  struct quick_logs
  {
    ddk::quick_parts V, Th;
    ddk::dd          IL; // 1/λ, for two blades or more
    bool             Ok; // t is in the kernel's reach: not for s = 0
  };
  // The bounds. Scalar: half the kernel's, which is its roundings. Blade: the kernel's 3.2·10^-22, and what rounds at
  // the size of its rest. gaLogScalar_near and gaLogAngle_near (proofs/Libq/GaLogQuick.lean) prove them.
  struct quick_log_bounds
  {
    static constexpr double Scalar = ddk::up(0.6 * ddk::quick_log::Abs), Blade = ddk::up(1.3e-21);
  };
  template <std::size_t N, ddk::dd_type D>
  [[gnu::always_inline]] inline quick_logs quick_logs_of(double                       s,
                                                         const std::array<double, N>& y,
                                                         ddk::dd                      z,
                                                         ddk::dd                      q) noexcept
  {
    root_and_inverse ri{{y[0], 0}, {1, 0}};
    if constexpr (N > 1)
      ri = sqrt_inv(z);
    const double     iq{1 / q.Hi};
    const double     t {ri.L.Hi / s};
    const double     r {__builtin_fma(-t, s, ri.L.Hi) + ri.L.Lo};
    ddk::quick_parts l {ddk::quick_log_of<D>(q.Hi, q.Lo * iq)};
    ddk::quick_parts a {ddk::quick_atan_value<D>(t, 1)};
    const double     ph{s < 0 ? (ri.L.Hi < 0 ? -fpk::pi_double : fpk::pi_double) : 0.0};
    constexpr double pi_low{2 * fpk::half_pi_lo}; // π − pi_double
    const double     pl{s < 0 ? (ri.L.Hi < 0 ? -pi_low : pi_low) : 0.0};
    const ddk::dd    p {fpk::fast_two_sum(ph, a.P)};
    a.P    = p.Hi;
    a.Rest = __builtin_fma(r, s * iq, a.Rest + (p.Lo + pl));
    return {{0.5 * l.P, 0.5 * l.A, l.E, 0.5 * l.Rest}, a, ri.IL, __builtin_fabs(t) <= 0x1p45};
  }

  // √x: with w = √((√q + |s|)/2), the scalar part w and the blades yⱼ/2w for s ≥ 0, else λ/2w and w·yⱼ/λ.
  // Pairs all through, whose errors are a few U²: those of q and z, 5(N + 1)²·U² at most (quickSquares_rel), go in by
  // a quarter and a half; the roots' 7U², an inverse's 24U², and the sum's and the products' 3 to 8U² each.
  // gaRoots_near and gaSqrt_near (proofs/Libq/GaLogQuick.lean) prove the sum.
  template <std::size_t N>
  inline constexpr double quick_sqrt_rel = (4.0 * (N + 1) * (N + 1) + 64) * fpk::unit_roundoff2;
  struct quick_roots
  {
    ddk::dd W, IW2; // w and 1/2w
  };
  [[gnu::always_inline]] inline quick_roots quick_roots_of(double s, ddk::dd q) noexcept
  {
    const ddk::dd          m {sqrt_inv(q).L};
    const ddk::dd          t {fpk::two_sum(m.Hi, __builtin_fabs(s))};
    const ddk::dd          h {fpk::fast_two_sum(t.Hi, t.Lo + m.Lo)};
    const root_and_inverse ri{sqrt_inv({0.5 * h.Hi, 0.5 * h.Lo})};
    return {ri.L, {0.5 * ri.IL.Hi, 0.5 * ri.IL.Lo}};
  }

  // Whether the quick pass goes first, by the same rule as exp's: a notch holds 8 of each part's bound.
  template <class F, closed_fn Fn, class L>
  struct quick_closed
  {
    static constexpr double scalar_bound =
      Fn == closed_fn::log ? quick_log_bounds::Scalar : quick_sqrt_rel<F::N> * L::sqrt_scalar_bound;
    static constexpr double blade_bound =
      Fn == closed_fn::log ? quick_log_bounds::Blade : quick_sqrt_rel<F::N> * L::sqrt_part_bound;
    static constexpr bool domain = []
    {
      if constexpr (!(eng::fp_tier_available && F::has_scalar && F::all_neg && F::N <= 12 && tier_facts<F>::exact_in))
        return false;
      else
        return []<std::size_t... I>(std::index_sequence<I...>)
        {
          return ((eng::notch_q<num_t<std::tuple_element_t<I, typename F::DP>>> <= 0x1p100) && ...)
              && L::max_q <= 0x1p200;
        }(std::make_index_sequence<F::ND>{});
    }();
    template <std::size_t P>
    static constexpr bool takes = []
    {
      using O = num_t<std::tuple_element_t<P, typename F::CP>>;
      if constexpr (F::src[P].Kind == part_source::zero)
        return true;
      else if constexpr (!(eng::decides_parts<O> && ::q::detail::anchored<O>) && !part_dd<O>)
        return false;
      else
        return (F::src[P].Kind == part_source::scalar ? scalar_bound : blade_bound)
            <= 0.125 * (eng::notch_p<O> / eng::notch_q<O>);
    }();
    static constexpr bool ok = domain && []<std::size_t... P>(std::index_sequence<P...>)
    {
      return (takes<P> && ...);
    }(std::make_index_sequence<F::NC>{});
    // Whether part P's range holds every value, so its decision skips the range check (a clamp alone does not do that).
    template <std::size_t P>
    static constexpr bool holds_all = []
    {
      using O = num_t<std::tuple_element_t<P, typename F::CP>>;
      const grid_number m{F::src[P].Kind == part_source::scalar ? scalar_bound_of<Fn, L> : part_bound_of_fn<Fn, L>};
      return m <= upper_of<O> && lower_of<O> <= -m;
    }();
  };

  template <class Domain, class CoDomain, closed_fn Fn, class Parts, ddk::dd_type D = ddk::dd>
  [[gnu::always_inline]] inline bool closed_quick(const typename facts<Domain, CoDomain>::DP& px, Parts& out)
  {
    using F = facts<Domain, CoDomain>;
    using L = log_facts<Domain>;
    using C = quick_closed<F, Fn, L>;
    constexpr std::size_t     N{F::N};
    std::array<double, N>     y{};
    std::array<double, N + 1> all{};
    for_index<N>(
      [&]<std::size_t J>()
      {
        const double r{eng::input_double(ynum<F, J>(px))};
        y[J] = all[J] = F::dsign[J] < 0 ? -r : r;
      });
    const double s{all[N] = eng::input_double(anum<F>(px))};
    const ddk::dd q{quick_squares(all)};
    ddk::dd       z{0, 0};
    if constexpr (N > 1)
      z = quick_squares(y);
    if (!(q.Hi > 0))
      return false;
    bool       done{true};
    const auto each = [&](const auto& scalar, const auto& blade) // a part's value, from its yⱼ
    {
      for_index<F::NC>(
        [&]<std::size_t Q>()
        {
          using O = num_t<std::tuple_element_t<Q, typename F::CP>>;
          if constexpr (F::src[Q].Kind == part_source::zero)
            std::get<Q>(out) = O(0_q);
          else if constexpr (F::src[Q].Kind == part_source::scalar)
            done = scalar.template operator()<O, C::template holds_all<Q>>(std::get<Q>(out)) && done;
          else
            done = blade.template operator()<O, C::template holds_all<Q>, F::osign[Q] < 0>(
                     y[F::src[Q].Blade], std::get<Q>(out)) && done;
        });
    };
    if constexpr (Fn == closed_fn::log)
    {
      const quick_logs v{quick_logs_of<N, D>(s, y, z, q)};
      if (!v.Ok)
        return false;
      const ddk::dd th{v.Th.value()};
      each([&]<class O, bool Inside>(O& o) { return quick_decide<O, Inside>(v.V, C::scalar_bound, o); },
           [&]<class O, bool Inside, bool Neg>(double yj, O& o)
           {
             ddk::quick_parts w{v.Th};
             if constexpr (N > 1)
               w = quick_blade(yj, v.IL, th);
             return quick_decide<O, Inside>(Neg ? negated(w) : w, C::blade_bound, o);
           });
    }
    else
    {
      const quick_roots v     {quick_roots_of(s, q)};
      const auto        decide = [&]<class O, bool Inside>(ddk::dd w, O& o)
      {
        return eng::dd_decide<O, Inside, true>(w, quick_sqrt_rel<N> * __builtin_fabs(w.Hi) + fpk::tiny, o);
      };
      ddk::dd scalar{v.W}, factor{v.IW2}, one{0, 0};
      if constexpr (N == 1)
      {
        const ddk::dd o{quick_ratio(y[0], v.IW2)};
        const bool    neg{y[0] < 0}, left{s < 0};
        scalar = left ? (neg ? ddk::neg(o) : o) : v.W;
        one    = left ? (neg ? ddk::neg(v.W) : v.W) : o;
      }
      else if (s < 0)
      {
        const root_and_inverse ri{sqrt_inv(z)};
        scalar = ddk::mul(ri.L, v.IW2);
        factor = ddk::mul(ri.IL, v.W);
      }
      each([&]<class O, bool Inside>(O& o) { return decide.template operator()<O, Inside>(scalar, o); },
           [&]<class O, bool Inside, bool Neg>(double yj, O& o)
           {
             const ddk::dd w{N == 1 ? one : quick_ratio(yj, factor)};
             return decide.template operator()<O, Inside>(Neg ? ddk::neg(w) : w, o);
           });
    }
    return done;
  }

  // Whether a call onto CoDomain has a tier: every part that takes a value within it, and the inputs.
  // log takes the dd tier's lean kernels, its full ones, or the one after the other; √ has no kernels to choose.
  template <class F, closed_fn Fn>
  struct closed_tiers
  {
    template <template <class> class Takes>
    static constexpr bool all_parts = []<std::size_t... P>(std::index_sequence<P...>)
    {
      return ((F::src[P].Kind == part_source::zero
               || (Takes<num_t<std::tuple_element_t<P, typename F::CP>>>::value
                   && ::q::detail::anchored<num_t<std::tuple_element_t<P, typename F::CP>>>))
              && ...);
    }(std::make_index_sequence<F::NC>{});
    template <class O>
    using takes_fp = std::bool_constant<part_fp<O>>;
    template <class O>
    using takes_dd = std::bool_constant<part_dd<O>>;
    template <class O>
    using takes_lean = std::bool_constant<part_lean<O>>;
    template <class O>
    using takes_lean_alone = std::bool_constant<part_lean<O> && !part_full<O>>;
    static constexpr bool fp_ok = eng::fp_tier_available && all_parts<takes_fp> && tier_facts<F>::inputs_fp;
    static constexpr bool dd_ok = eng::fp_tier_available && all_parts<takes_dd> && tier_facts<F>::inputs_dd;
    static constexpr bool lean_ok = dd_ok && Fn == closed_fn::log && all_parts<takes_lean>;
    static constexpr bool full_ok = dd_ok && !(lean_ok && all_parts<takes_lean_alone>);
    // The double kernels' target, as exp's.
    static constexpr int T = []<std::size_t... P>(std::index_sequence<P...>)
    {
      const int b{std::max({0, part_fp_bits<num_t<std::tuple_element_t<P, typename F::CP>>>...})};
      return std::min(std::max(b + 10, 24), fpk::full_bits);
    }(std::make_index_sequence<F::NC>{});
  };

  // Every part of log x or √x in A's arithmetic: true with the parts in out, or false.
  //
  // With e = A::Op, and r a value's relative error bound:
  // - z = Σ -sqⱼ·yⱼ² is N products and N − 1 sums, each within e·Σ yⱼ², and yⱼ's own 2rⱼ·yⱼ² (bz);
  // q = s² + z adds (e + 2rₛ)·s² and the sum (bq). Their signs count only past 2^20 bounds, so every relative error
  // below stays under 2^-19 and Widen covers the second-order terms (and the bounds' own roundings).
  // - log q moves by bq/q; λ = √|z| is within rλ = ½·bz/|z| + e.
  // - θ = atan2(λ, s) moves by |sin 2θ|/2 ≤ ½ of its arguments' relative errors (|∂θ/∂ln λ| = λ|s|/q).
  // - atanh t, t = λ/s, moves by t/(1 − t²) = t·s²/q of t's.
  // - m = √q within rm = ½·bq/q + e, so m + |s| (no cancellation) within rm + rₛ + e,
  // and v = √((m + |s|)/2) within half that and e more. For s ≥ 0, √x = v + y/2v;
  // for s < 0 (z > 0), where s + m cancels, (s + m)/2 is z/(2(m + |s|)) = (λ/2v)², so √x = λ/2v + y·v/λ.
  // With one blade (N = 1) λ = |y|, and its part needs no λ: atan2(y, s), atanh(y/s), y/s; y/2v, ±v.
  template <class A, class Domain, class CoDomain, closed_fn Fn, class Parts>
  [[gnu::always_inline]] inline bool closed_fast(const typename facts<Domain, CoDomain>::DP& px, Parts& out)
  {
    using F    = facts<Domain, CoDomain>;
    using L    = log_facts<Domain>;
    using real = typename A::real;
    constexpr std::size_t N{F::N};
    constexpr double      e{A::Op}, sure{0x1p-20};
    real                  s {};
    double                rs{0};
    if constexpr (F::has_scalar)
    {
      s  = A::read(anum<F>(px));
      rs = A::template input_rel<std::remove_cvref_t<decltype(anum<F>(px))>>;
    }
    std::array<real, N>   y{};
    std::array<double, N> ry{};
    real                  z{};
    double                yy{0}, yr{0}; // Σ yⱼ², Σ rⱼ·yⱼ² over z's terms
    for_index<N>(
      [&]<std::size_t J>()
      {
        const real r{A::read(ynum<F, J>(px))};
        y[J]  = F::dsign[J] < 0 ? A::neg(r) : r;
        ry[J] = A::template input_rel<std::remove_cvref_t<decltype(ynum<F, J>(px))>>;
        if constexpr (F::sq[J] != 0)
        {
          const real y2{A::mul(r, r)};
          z = A::add(z, F::sq[J] < 0 ? y2 : A::neg(y2));
          yy += A::hi(y2);
          yr += ry[J] * A::hi(y2);
        }
      });
    const real   s2{A::mul(s, s)};
    const real   q {A::add(s2, z)};
    const double sh{A::hi(s)}, s2h{A::hi(s2)}, zh{A::hi(z)}, qh{A::hi(q)};
    const double bz{static_cast<double>(N) * e * yy + 2 * yr + fpk::tiny};
    const double bq{bz + (e + 2 * rs) * s2h + e * (s2h + yy)};
    // The domain, clearly: q > 0, and s > 0 or z > 0 or the principal value.
    if (!(bq <= sure * qh))
      return false;
    const bool z_pos{F::has_neg && bz <= sure * zh}, z_neg{F::has_pos && bz <= -sure * zh};
    if (!(L::principal || sh > 0 || z_pos))
      return false;

    real   v, p{}, f{}; // the scalar part; the one blade part (N = 1), or the factor of every yⱼ
    double bv, bp{0}, bf{0};
    if constexpr (Fn == closed_fn::log)
    {
      double bl;
      v  = A::half(A::log(q, bl));
      bv = 0.5 * (bl + bq / qh);
      // θ's bound from atanh's, for t = λ/s.
      const auto atanh_of = [&](real l, double rl, double& b)
      {
        const real t{A::div(l, s)};
        const real r{A::atanh(t, b)};
        b += __builtin_fabs(A::hi(t)) * (rl + rs + e) * (s2h / qh);
        return r;
      };
      if constexpr (N == 1)
      {
        if constexpr (F::sq[0] < 0)
        {
          p = A::atan2(y[0], s, bp);
          bp += 0.5 * (ry[0] + rs);
        }
        else if constexpr (F::sq[0] > 0)
          p = atanh_of(y[0], ry[0], bp);
        else
        {
          p  = A::div(y[0], s);
          bp = __builtin_fabs(A::hi(p)) * (ry[0] + rs + e);
        }
      }
      else
      {
        if (!(z_pos || z_neg)) // also every blade null: the exact engine
          return false;
        const real   l {A::sqrt(z_pos ? z : A::neg(z))};
        const double rl{0.5 * bz / __builtin_fabs(zh) + e};
        real         th;
        double       bt;
        if (z_pos)
        {
          th = A::atan2(l, s, bt);
          bt += 0.5 * (rl + rs);
        }
        else
          th = atanh_of(l, rl, bt);
        f  = A::div(th, l);
        bf = bt / A::hi(l) + A::hi(f) * (rl + e);
      }
    }
    else
    {
      const double rt{0.5 * bq / qh + 2 * e + rs};
      const real   w {A::sqrt(A::half(A::add(A::sqrt(q), sh < 0 ? A::neg(s) : s)))}; // v above
      const real   w2{A::add(w, w)};
      const double rw{0.5 * rt + e};
      if constexpr (N == 1 && F::sq[0] < 0)
      {
        const real   o {A::div(y[0], w2)};
        const double ro{ry[0] + rw + e};
        const bool   neg_y{A::hi(y[0]) < 0};
        if (sh < 0)
        {
          v  = neg_y ? A::neg(o) : o;
          bv = A::hi(v) * ro;
          p  = neg_y ? A::neg(w) : w;
          bp = A::hi(w) * rw;
        }
        else
        {
          v  = w;
          bv = A::hi(w) * rw;
          p  = o;
          bp = __builtin_fabs(A::hi(o)) * ro;
        }
      }
      else if (sh < 0)
      {
        const real   l {A::sqrt(z)}; // z > 0: the domain
        const double rf{0.5 * bz / zh + rw + 2 * e};
        v  = A::div(l, w2);
        bv = A::hi(v) * rf;
        f  = A::div(w, l);
        bf = A::hi(f) * rf;
      }
      else
      {
        v  = w;
        bv = A::hi(w) * rw;
        f  = A::div(A::one, w2);
        bf = A::hi(f) * (rw + e);
      }
    }

    bool done{true};
    for_index<F::NC>(
      [&]<std::size_t Q>()
      {
        using O = num_t<std::tuple_element_t<Q, typename F::CP>>;
        if constexpr (F::src[Q].Kind == part_source::zero)
          std::get<Q>(out) = O(0_q);
        else
        {
          real   val{v};
          double b  {bv};
          if constexpr (F::src[Q].Kind == part_source::blade)
          {
            constexpr std::size_t j{F::src[Q].Blade};
            constexpr bool        direct{N == 1 && (Fn == closed_fn::log || F::sq[0] < 0)};
            if constexpr (direct)
            {
              val = p;
              b   = bp;
            }
            else
            {
              val = A::mul(f, y[j]);
              b   = __builtin_fabs(A::hi(y[j])) * bf + __builtin_fabs(A::hi(val)) * (ry[j] + e);
            }
            if constexpr (F::osign[Q] < 0)
              val = A::neg(val);
          }
          done = done && A::template decide<O>(val, b * A::Widen + fpk::tiny, std::get<Q>(out));
        }
      });
    return done;
  }
#endif

  // log or √ onto CoDomain, on the exact engine: CoDomain itself where the domain is proven and (Named)
  // every part holds every value, else std::expected<CoDomain, error>.
  template <class Domain, class CoDomain, bool Named, closed_fn Fn>
  constexpr auto closed_exact(const Domain& x)
  {
    using F  = facts<Domain, CoDomain>;
    using L  = log_facts<Domain>;
    using DP = typename F::DP;
    using CP = typename F::CP;
    constexpr std::size_t N{F::N};
    static_assert(F::covers,
                  "math::log, math::sqrt: CoDomain must hold the scalar part and every blade of the argument");
    []<std::size_t... I>(std::index_sequence<I...>)
    {
      static_assert((plain_part<std::tuple_element_t<I, DP>>() && ...),
                    "math::log, math::sqrt: the argument's parts are numbers times blades, with no other unit and "
                    "no factor of pi");
      static_assert((geometric_only(part_dim<std::tuple_element_t<I, DP>>()) && ...),
                    "math::log, math::sqrt: the argument's basis vectors are geometric ones");
    }(std::make_index_sequence<F::ND>{});
    constexpr bool fits = []<std::size_t... Q>(std::index_sequence<Q...>)
    {
      return !Named || (closed_part_fits<Domain, CoDomain, Q, Fn>() && ...);
    }(std::make_index_sequence<F::NC>{});
    constexpr bool        plain{domain_proven_of<Fn, L> && fits};
    constexpr std::size_t E = []<std::size_t... I>(std::index_sequence<I...>)
    {
      return std::max({std::size_t{1}, eng::input_limbs<num_t<std::tuple_element_t<I, DP>>>...});
    }(std::make_index_sequence<F::ND>{});
    using core = std::conditional_t<Fn == closed_fn::log, ga_log_core<E, N, F::sq, L::G, L::Mb, L::principal>,
                                    ga_sqrt_core<E, N, F::sq, L::G, L::Mb, L::principal>>;

    const DP& px = parts_view(x);
    core      c{};
    fill_inputs<F, E>(c, px);

    using result = std::conditional_t<plain, CoDomain, std::expected<CoDomain, error>>;
    if constexpr (!domain_proven_of<Fn, L>)
    {
      const auto q{c.q_exact()};
      const auto z{c.z_exact()};
      const bool z_pos{!z.Num.negative() && !eng::is_zero(z)};
      bool       y_zero{true};
      for (const auto& yj : c.Y)
        y_zero = y_zero && eng::is_zero(yj);
      const bool principal{L::principal && y_zero && c.A.Num.negative()};
      bool       ok;
      if constexpr (Fn == closed_fn::log) // s² + z > 0; s > 0 where z ≤ 0, or the principal value
        ok = !q.Num.negative() && !eng::is_zero(q) && (z_pos || !c.A.Num.negative() || principal);
      else // s² + z ≥ 0 and s + m > 0 (z > 0 or s > 0), or x = 0, or the principal value
        ok = !q.Num.negative()
          && (z_pos || (!c.A.Num.negative() && !eng::is_zero(c.A)) || (y_zero && eng::is_zero(c.A)) || principal);
      if (!ok)
        return result{std::unexpect, error::domain_error};
    }
    // Each part from its own core: plain where it holds every value, else checked.
    auto parts = [&]<std::size_t... Q>(std::index_sequence<Q...>)
    {
      return std::tuple{[&]
                        {
                          using O = num_t<std::tuple_element_t<Q, CP>>;
                          core cq{c};
                          cq.Scalar = F::src[Q].Kind == part_source::scalar;
                          cq.Part   = F::src[Q].Blade;
                          cq.Sign   = F::osign[Q];
                          if constexpr (F::src[Q].Kind == part_source::zero)
                            return std::expected<O, error>{O(0_q)};
                          else if constexpr (!Named || closed_part_fits<Domain, CoDomain, Q, Fn>())
                            return std::expected<O, error>{anchoring::evaluate<O>(cq)};
                          else
                            return anchoring::evaluate_checked<O>(cq);
                        }()...};
    }(std::make_index_sequence<F::NC>{});
    return [&]<std::size_t... Q>(std::index_sequence<Q...>) -> result
    {
      if constexpr (plain)
        return CoDomain{part_of_number<std::tuple_element_t<Q, CP>>(*std::get<Q>(parts))...};
      else
      {
        if (const error e{first_error(parts)}; e != error{})
          return std::unexpected(e);
        return CoDomain{part_of_number<std::tuple_element_t<Q, CP>>(*std::get<Q>(parts))...};
      }
    }(std::make_index_sequence<F::NC>{});
  }

  // log or √ onto CoDomain: the first fast tier inline, what it leaves out of line (the dd tier after the double one,
  // its full kernels after its lean ones, then the exact engine); constant evaluation takes the exact engine.
#ifndef LIBQ_MATH_NO_FP
  template <class A, class Result, class Domain, class CoDomain, closed_fn Fn>
  [[gnu::always_inline]] inline bool closed_try(const Domain& x, std::optional<Result>& r)
  {
    using CP = typename facts<Domain, CoDomain>::CP;
    return [&]<std::size_t... Q>(std::index_sequence<Q...>)
    {
      std::tuple<num_t<std::tuple_element_t<Q, CP>>...> out{};
      if (!closed_fast<A, Domain, CoDomain, Fn>(parts_view(x), out))
        return false;
      r.emplace(CoDomain{part_of_number<std::tuple_element_t<Q, CP>>(std::get<Q>(out))...});
      return true;
    }(std::make_index_sequence<std::tuple_size_v<CP>>{});
  }
#endif
  template <class Result, class Domain, class CoDomain, closed_fn Fn>
  [[gnu::always_inline]] inline bool closed_try_quick(const Domain& x, std::optional<Result>& r)
  {
    using CP = typename facts<Domain, CoDomain>::CP;
    return [&]<std::size_t... Q>(std::index_sequence<Q...>)
    {
      std::tuple<num_t<std::tuple_element_t<Q, CP>>...> out{};
      if (!closed_quick<Domain, CoDomain, Fn>(parts_view(x), out))
        return false;
      r.emplace(CoDomain{part_of_number<std::tuple_element_t<Q, CP>>(std::get<Q>(out))...});
      return true;
    }(std::make_index_sequence<std::tuple_size_v<CP>>{});
  }
  template <class Domain, class CoDomain, bool Named, closed_fn Fn>
  constexpr auto closed_run(const Domain& x)
  {
#ifndef LIBQ_MATH_NO_FP
    using tiers = closed_tiers<facts<Domain, CoDomain>, Fn>;
    using lean  = dd_arithmetic<ddk::lean>;
    using full  = dd_arithmetic<ddk::full>;
    constexpr bool quick{!tiers::fp_ok && quick_closed<facts<Domain, CoDomain>, Fn, log_facts<Domain>>::ok};
    if constexpr (quick || tiers::fp_ok || tiers::dd_ok)
      if !consteval
      {
        if (!eng::integer_only())
        {
          using result = decltype(closed_exact<Domain, CoDomain, Named, Fn>(x));
          using first  = std::conditional_t<quick, void, // the quick pass
                                           std::conditional_t<tiers::fp_ok, double_arithmetic<tiers::T>,
                                                              std::conditional_t<tiers::lean_ok, lean, full>>>;
          std::optional<result> r;
          bool                  done;
          if constexpr (quick)
            done = closed_try_quick<result, Domain, CoDomain, Fn>(x, r);
          else
            done = closed_try<first, result, Domain, CoDomain, Fn>(x, r);
          if (done) [[likely]]
            return *r;
          return eng::cold_call(
            [&x]() -> result
            {
              if constexpr (tiers::lean_ok && !std::same_as<first, lean>)
                if (std::optional<result> r; closed_try<lean, result, Domain, CoDomain, Fn>(x, r))
                  return *r;
              if constexpr (tiers::full_ok && !std::same_as<first, full>)
                if (std::optional<result> r; closed_try<full, result, Domain, CoDomain, Fn>(x, r))
                  return *r;
              return closed_exact<Domain, CoDomain, Named, Fn>(x);
            });
        }
      }
#endif
    return closed_exact<Domain, CoDomain, Named, Fn>(x);
  }
} // namespace q::detail::gaexp

namespace q::math::detail
{
  // log and √ of a multivector, or of a quantity of a blade.
  template <class Domain, q::detail::gaexp::closed_fn Fn>
  struct closed_kind
  {
    static constexpr bool takes = q::detail::gaexp::domain_closed<Domain>();

    template <class S>
    struct out;
    template <out_spec S>
    struct out<specs<S>>
    {
      using type = typename q::detail::gaexp::closed_deduced<Domain, S, Fn>::type;
    };
    template <class C>
    struct out<named<C>>
    {
      using type = typename q::detail::gaexp::named<Domain, C>::type;
    };
    template <class S>
    using output = typename out<S>::type;

    template <class O>
    [[nodiscard]] static constexpr auto eval(const Domain& x)
    {
      return q::detail::gaexp::closed_run<Domain, O, false, Fn>(x);
    }
    template <class O>
    [[nodiscard]] static constexpr auto eval_named(const Domain& x)
    {
      return q::detail::gaexp::closed_run<Domain, O, true, Fn>(x);
    }
  };
  template <class Domain>
  struct kind<entry::log_fn, 3, Domain> : closed_kind<Domain, q::detail::gaexp::closed_fn::log>
  {
  };
  template <class Domain>
  struct kind<entry::sqrt_fn, 3, Domain> : closed_kind<Domain, q::detail::gaexp::closed_fn::sqrt>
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
  "math::log: no closed form - two parts of the argument commute (e12 and e34 in 4-D), so its square is no scalar"
#define LIBQ_WHY_not_closed_sqrt                                                                                 \
  "math::sqrt: no closed form - two parts of the argument commute (e12 and e34 in 4-D), so its square is no scalar"
  LIBQ_UNITS_NOT_CLOSED(exp)
  LIBQ_UNITS_NOT_CLOSED(log)
  LIBQ_UNITS_NOT_CLOSED(sqrt)
#undef LIBQ_WHY_not_closed_exp
#undef LIBQ_WHY_not_closed_log
#undef LIBQ_WHY_not_closed_sqrt
#undef LIBQ_UNITS_NOT_CLOSED
} // namespace q::math

#endif // LIBQ_UNITS_DETAIL_GEOALG_LOG_HPP
