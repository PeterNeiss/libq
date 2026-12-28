// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_RATIONAL_HPP
#define LIBQ_ID_DETAIL_RATIONAL_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/numbers.hpp>    // overflow arithmetic, rational fwd
#include <q/id/detail/float_bits.hpp> // abs_fraction, is_double_value
#include <q/id/detail/error.hpp>      // error, detail::raise, detail::constexpr_error
#include <q/id/detail/wide_int.hpp>   // limb kernels for exact 128-bit cross products
#include <q/id/detail/rounding.hpp>   // round_mode, rounds_away

#include <bit>
#include <expected> // std::expected, std::unexpected

#include <numeric>
#include <compare>
#include <limits>
#include <type_traits>
#include <utility>

namespace q::detail
{
  // |d| of a signed denominator (INT64_MIN too).
  [[nodiscard]] constexpr std::uint64_t abs_den(std::int64_t d) noexcept { return safe_abs(d); }

  // Both parts divided by their gcd (the denominator signed).
  inline constexpr void cancel_gcd(std::uint64_t& numerator, std::int64_t& denominator)
  {
    std::uint64_t ad{abs_den(denominator)};
    if (ad <= 1)
      return;
    if (std::has_single_bit(ad))
    {
      // A power-of-two denominator: gcd(n, 2^k) = 2^ctz(n | 2^k), no loop.
      const int s{std::countr_zero(numerator | ad)};
      numerator >>= s;
      ad >>= s;
      denominator = (denominator < 0) ? -static_cast<std::int64_t>(ad) : static_cast<std::int64_t>(ad);
      return;
    }
    const std::uint64_t g{limb::gcd(numerator, ad)};
    if (g <= 1)
      return;
    numerator /= g;
    ad /= g;
    denominator = with_sign(denominator < 0, ad);
  }

  inline constexpr void cancel_gcd(std::uint64_t& a, std::uint64_t& b)
  {
    if (a <= 1 || b <= 1)
      return;
    if (std::has_single_bit(a) || std::has_single_bit(b))
    {
      // A power of two on either side (every dyadic denominator): the gcd is 2^ctz(a | b), no division.
      const int s{std::countr_zero(a | b)};
      a >>= s;
      b >>= s;
      return;
    }
    const std::uint64_t g{limb::gcd(a, b)};
    if (g <= 1)
      return;
    a /= g;
    b /= g;
  }

  [[nodiscard]] consteval rational operator+(rational, rational);
  [[nodiscard]] consteval rational operator/(rational, rational);
  [[nodiscard]] consteval rational operator-(rational, rational);

  [[nodiscard]] consteval rational operator*(rational, rational);
  [[nodiscard]] constexpr auto operator<=>(rational, rational) -> std::strong_ordering;

  // An exact 64-bit fraction, a structural type. The sign is in the denominator, so the unsigned numerator holds all
  // of uint64. Every constructor stores the reduced form. Writing Num and Den directly is unchecked,
  // and == still compares values (but as a template argument a hand-built unreduced value is another one).
  struct rational
  {
    std::uint64_t Num{0};
    std::int64_t  Den{1};

    constexpr rational() = default;
    // Exact for every double of magnitude 2^-10 or more; one finer than 2^-62 keeps its bits down to 2^-62.
    // |value| ≥ 2^64 and non-finite values raise.
    constexpr rational(std::floating_point auto);
    // num/den of any two integers, |num| within 64 bits and den within int64, else overflow.
    template <std::integral N, std::integral D = std::int64_t>
    constexpr rational(N num, D den = 1) : Num{magnitude(num)}, Den{signed_den(num, den)}
    {
      check_fits(num);
      canonicalize(Num, Den);
    }

    // The values, not the members: equal members answer at once, anything else compares the fractions.
    [[nodiscard]] constexpr bool operator==(rational rhs) const
    {
      return (Num == rhs.Num && Den == rhs.Den) || (*this <=> rhs) == 0;
    }
    // Exact against a double too: defined after compare_double.
    template <plain_number T>
    [[nodiscard]] constexpr bool operator==(T value) const;

    [[nodiscard]] constexpr rational operator-() const;

    template <std::unsigned_integral T>
    constexpr std::expected<T, error> to() const;

    template <std::unsigned_integral T>
    explicit constexpr operator T() const
    {
      if (Den < 0)
        raise(error::domain_error, "cannot convert negative rational to unsigned");
      return static_cast<T>(Num / abs_den(Den));
    }

    template <std::signed_integral T>
    explicit constexpr operator T() const
    {
      const std::uint64_t q{Num / abs_den(Den)};
      if constexpr (wide_builtin<T>) // negate in T: std::uint64_t{0} − q would read as positive
        return Den < 0 ? -static_cast<T>(q) : static_cast<T>(q);
      else
        return static_cast<T>((Den < 0) ? std::uint64_t{0} - q : q);
    }

    template <std::floating_point T>
    explicit constexpr operator T() const
    {
      T q{static_cast<T>(Num) / static_cast<T>(abs_den(Den))};
      return (Den < 0) ? -q : q;
    }

    [[nodiscard]] constexpr rational operator+() const { return *this; }

    // Compile time only: an overflow or a zero divisor is a compile error.
    consteval rational& operator+=(rational rhs);
    consteval rational& operator-=(rational rhs);
    consteval rational& operator*=(rational rhs);
    consteval rational& operator/=(rational rhs);

  private:
    // A builtin integer past 64 bits (__int128) has no 64-bit rational.
    static constexpr void check_fits(std::integral auto num)
    {
      if (!fits_uint64_magnitude(num))
        raise(error::overflow, "rational: an integer past 64 bits");
    }

    // The two invalid denominators: 0, and int64_min, which cannot be negated.
    static constexpr void check_den(std::int64_t den)
    {
      if (den == 0)
        raise(error::division_by_zero, "rational: zero denominator");
      if (den == std::numeric_limits<std::int64_t>::min())
        raise(error::overflow, "rational: denominator int64_min (cannot be negated)");
    }

    // The domain check, a canonical zero and the reduction, for the integral constructors.
    static constexpr void canonicalize(std::uint64_t& num, std::int64_t& den)
    {
      check_den(den);
      if (num == 0)
        den = 1;
      cancel_gcd(num, den);
    }

    static constexpr std::uint64_t magnitude(std::integral auto num)
    {
      if constexpr (std::signed_integral<decltype(num)>)
        return safe_abs(num);
      else
        return static_cast<std::uint64_t>(num);
    }

    // The signed denominator, checked before the negation, so -d is never UB.
    template <std::integral N, std::integral D>
    static constexpr std::int64_t signed_den(N num, D den)
    {
      if constexpr (!std::same_as<D, std::int64_t>)
        if (!std::in_range<std::int64_t>(den))
          raise(error::overflow, "rational: denominator past int64");
      const std::int64_t d{static_cast<std::int64_t>(den)};
      check_den(d);
      if constexpr (std::signed_integral<N>)
        return num < 0 ? -d : d;
      else
        return d;
    }
  };

  [[nodiscard]] constexpr std::expected<rational, error> gcd(rational, rational);
  [[nodiscard]] constexpr rational abs(rational);

  [[nodiscard]] constexpr bool divides_evenly(rational, rational);

  // The named, lossy reductions to an integer: trunc toward 0, floor toward −∞,
  // ceil toward +∞, round half away from zero.

  // -1, 0 or +1: the one source of the sign convention (the sign lives in Den; zero is {0, 1}).
  [[nodiscard]] constexpr int sign(rational v) noexcept
  {
    if (v.Num == 0)
      return 0;
    return (v.Den < 0) ? -1 : 1;
  }

  // From canonical parts: no gcd, no checks.
  [[nodiscard]] constexpr rational rational_from_parts(std::uint64_t num, std::int64_t den) noexcept
  {
    rational r;
    r.Num = num;
    r.Den = den;
    return r;
  }
  // The same parts divided by their gcd.
  [[nodiscard]] constexpr rational reduced_parts(std::uint64_t num, std::int64_t den) noexcept
  {
    cancel_gcd(num, den);
    return rational_from_parts(num, den);
  }

  // A failed checked op: in constant evaluation a compile error that names the cause, at run time an error value.
  // Loud == false gives the error value in constant evaluation too, for code that asks whether an op fits.
  template <fixed_string Msg, bool Loud = true>
  constexpr std::unexpected<error> fail(error code)
  {
    if constexpr (Loud)
      if consteval
      {
        constexpr_error<Msg>();
      }
    return std::unexpected{code};
  }

  // The numerator with the value's sign, as I, which the caller ensures holds it.
  // A builtin I negates in uint64, so −2^63 comes out as INT64_MIN.
  template <class I = std::int64_t>
  [[nodiscard]] constexpr I signed_numerator(rational v) noexcept
  {
    if constexpr (std::integral<I>)
      return static_cast<I>((v.Den < 0) ? std::uint64_t{0} - v.Num : v.Num);
    else
      return v.Den < 0 ? -I{v.Num} : I{v.Num};
  }

  // v rounded to an integer by m, as a sign and a magnitude. q + 1 cannot overflow:
  // a nonzero remainder needs a denominator ≥ 2.
  struct rounded_integer
  {
    std::uint64_t Magnitude;
    bool          Negative;
  };
  [[nodiscard]] constexpr rounded_integer round_magnitude(rational v, round_mode m)
  {
    const std::uint64_t ad{abs_den(v.Den)};
    const std::uint64_t q{v.Num / ad};
    const bool          neg{v.Den < 0};
    return {q + rounds_away(m, neg, classify_remainder(m, v.Num % ad, ad), (q & 1) != 0), neg};
  }

  // As an int64; past it raises overflow (the library's callers stay within it).
  [[nodiscard]] constexpr std::int64_t round_to_int(rational v, round_mode m)
  {
    const auto [mag, neg] = round_magnitude(v, m);
    if (mag > (neg ? std::uint64_t{1} << 63 : (std::uint64_t{1} << 63) - 1))
      raise(error::overflow, "rational: the rounded integer is past int64");
    return with_sign(neg, mag);
  }

  // As a rational, for indices that may pass int64.
  [[nodiscard]] constexpr rational round_to_integral(rational v, round_mode m)
  {
    const auto [mag, neg] = round_magnitude(v, m);
    return rational_from_parts(mag, (neg && mag != 0) ? std::int64_t{-1} : std::int64_t{1});
  }

  [[nodiscard]] constexpr std::int64_t trunc(rational v) { return round_to_int(v, round_mode::trunc); }
  [[nodiscard]] constexpr std::int64_t floor(rational v) { return round_to_int(v, round_mode::floor); }
  [[nodiscard]] constexpr std::int64_t ceil(rational v) { return round_to_int(v, round_mode::ceil); }
  [[nodiscard]] constexpr std::int64_t round(rational v) { return round_to_int(v, round_mode::nearest); }

  [[nodiscard]] constexpr rational abs(rational v)
  {
    if (v.Den < 0)
      v.Den = -v.Den;
    return v;
  }

  // error::overflow when the combined denominator (a/gcd)·b passes int64.
  [[nodiscard]] constexpr std::expected<rational, error> gcd(rational lhs, rational rhs)
  {
    std::uint64_t a{abs_den(lhs.Den)};
    std::uint64_t b{abs_den(rhs.Den)};
    std::uint64_t g{std::gcd(a, b)};

    std::uint64_t denominator;
    if (mul_overflow(a / g, b, &denominator))
      return std::unexpected{error::overflow};
    if (!std::in_range<std::int64_t>(denominator))
      return std::unexpected{error::overflow};

    auto numerator{std::gcd(lhs.Num, rhs.Num)};
    return rational{numerator, denominator};
  }

  // Floating points wider than double, exactly: the sum of the doubles they split into,
  // each the rounding error of the last.

  // |v|·2^wide_float_shift for a finite 2^-64 ≤ |v| < 2^64, truncated to an integer,
  // and the sign of what the truncation dropped (0: exact, as for every long double of at most 116 significant bits).
  inline constexpr int wide_float_shift = 180;
  struct scaled_float
  {
    wide_uint<4> Magnitude;
    int          Tail;
  };
  template <std::floating_point T>
  [[nodiscard]] constexpr scaled_float scaled_magnitude(T v) noexcept
  {
    using W = wide_sint<5>;
    W   acc{0};
    int tail{0};
    const T rem{for_each_double_part(v < 0 ? -v : v,
                                     [&](double d)
                                     {
                                       const auto [mant, e] = double_parts(d);
                                       const int s{e + wide_float_shift};
                                       if (s < 0) // below 2^-180: the parts after it are smaller still
                                       {
                                         tail = d < 0 ? -1 : 1;
                                         return false;
                                       }
                                       acc += d < 0 ? -(W{mant} << s) : W{mant} << s;
                                       return true;
                                     })};
    if (tail == 0 && rem != 0)
      tail = rem < 0 ? -1 : 1;
    return {static_cast<wide_uint<4>>(acc), tail};
  }

  // rational{v} for a finite v wider than a double, with a double's rule for bits finer than 2^-62.
  template <std::floating_point T>
  constexpr rational rational_of_wide_float(T v, bool& exact)
  {
    const T a{v < 0 ? -v : v};
    exact = true;
    if (!(a < static_cast<T>(0x1p64)))
      raise(error::overflow, "rational: |long double| >= 2^64");
    if (a < static_cast<T>(0x1p-62))
    {
      exact = a == 0;
      return rational_from_parts(0, 1);
    }
    const auto [m, tail] = scaled_magnitude(a);
    constexpr int drop{wide_float_shift - 62}; // keep the bits down to 2^-62
    exact = tail == 0 && (m << (wide_uint<4>::bits - drop)).is_zero();
    const auto q{m >> drop}; // ≥ 1 here
    const int  tz{std::countr_zero(static_cast<std::uint64_t>(q)) < 62
                    ? std::countr_zero(static_cast<std::uint64_t>(q))
                    : 62};
    const auto num{q >> tz};
    if (bit_width_of(num) > 64)
      raise(error::overflow, "rational: long double past the 64-bit rational");
    const std::int64_t den{std::int64_t{1} << (62 - tz)};
    return rational_from_parts(static_cast<std::uint64_t>(num), v < 0 ? -den : den);
  }

  // rational{value}, and whether it is exact: a value finer than 2^-62 loses its low bits.
  constexpr rational rational_of_double(double value, bool& exact)
  {
    exact = true;
    if (value == 0.0)
      return rational_from_parts(0, 1);
    const auto [num, den] = abs_fraction(value, exact);
    return rational_from_parts(num, with_sign(value < 0, den));
  }

  constexpr rational::rational(std::floating_point auto value)
  {
    if (!is_finite(value))
      raise(error::not_finite, "non-finite double");
    bool exact;
    if constexpr (wide_float<decltype(value)>)
      if (!is_double_value(value))
      {
        *this = rational_of_wide_float(value, exact);
        return;
      }
    *this = rational_of_double(static_cast<double>(value), exact);
  }

  template <std::unsigned_integral T>
  constexpr std::expected<T, error> rational::to() const
  {
    if (Den < 0)
      return std::unexpected{error::domain_error};
    const std::uint64_t q{Num / abs_den(Den)};
    if (!std::in_range<T>(q))
      return std::unexpected{error::overflow};
    return static_cast<T>(q);
  }

  // a + b exactly, once a 64-bit step overflowed: the sum in 3 limbs, reduced, then checked to fit.
  // (It can reduce back into range: (2^63+1)/2 + 1/6 = (3·2^62+2)/3.)
  template <bool Loud>
  [[gnu::cold]] [[gnu::noinline]] constexpr std::expected<rational, error> add_wide(rational a, rational b)
  {
    using W = wide_sint<3>;
    const std::uint64_t ad{abs_den(a.Den)}, bd{abs_den(b.Den)}, g{limb::gcd(ad, bd)};
    W                   num{signed_numerator<W>(a) * W{bd / g} + signed_numerator<W>(b) * W{ad / g}};
    W                   den{W{ad} * W{bd / g}};
    // (num is nonzero: a + b == 0 has equal denominators, a 64-bit step.)
    const W x{wide_gcd(abs(num), den)};
    num = num / x;
    den = den / x;
    const bool neg{num.negative()};
    const W    mag{neg ? -num : num};
    if (W{std::numeric_limits<std::uint64_t>::max()} < mag || W{std::numeric_limits<std::int64_t>::max()} < den)
      return fail<"rational +: result out of the 64-bit range", Loud>(error::overflow);
    const std::int64_t d{static_cast<std::int64_t>(static_cast<std::uint64_t>(den))};
    return rational_from_parts(static_cast<std::uint64_t>(mag), neg ? -d : d);
  }

  // Reduces n/d, the sum of two reduced fractions over the lcm d of their denominators, whose gcd is g:
  // gcd(n, d) = gcd(n, g) (Henrici).
  constexpr void reduce_sum(std::uint64_t& n, std::uint64_t& d, std::uint64_t g) noexcept
  {
    if (g == 1)
      return;
    // A power-of-two g: the gcd is the lowest set bit of n | g.
    const std::uint64_t h{std::has_single_bit(g) ? (n | g) & (std::uint64_t{0} - (n | g)) : limb::gcd(n, g)};
    n /= h;
    d /= h;
  }

  // The arithmetic bodies. Checked returns an expected with overflow or division_by_zero (Loud:
  // a compile error in constant evaluation). Unchecked overflows silently, and a grid bound proves that it cannot.
  template <bool Checked, bool Loud = true>
  inline constexpr auto rational_add(rational a, rational b)
  {
    using ret_t = std::conditional_t<Checked, std::expected<rational, error>, rational>;

    // (a == −b needs no test: it gives num == 0 below.)
    if (a.Num == 0)
      return ret_t{b};
    if (b.Num == 0)
      return ret_t{a};

    bool          a_neg{a.Den < 0};
    bool          b_neg{b.Den < 0};
    std::uint64_t a_ad{abs_den(a.Den)};
    std::uint64_t b_ad{abs_den(b.Den)};

    if (a_ad == b_ad)
    {
      if (a_neg == b_neg)
      {
        std::uint64_t numerator;
        if constexpr (Checked)
        {
          if (add_overflow(a.Num, b.Num, &numerator))
          {
            return ret_t{fail<"rational +: numerator overflow (same denominator)", Loud>(error::overflow)};
          }
        }
        else
          numerator = a.Num + b.Num;
        return ret_t{reduced_parts(numerator, a.Den)};
      }

      std::uint64_t num{(a.Num > b.Num) ? (a.Num - b.Num) : (b.Num - a.Num)};
      bool          r_neg{a_neg ? (a.Num > b.Num) : (b.Num > a.Num)};
      if (num == 0)
        return ret_t{rational{0}};
      return ret_t{reduced_parts(num, with_sign(r_neg, a_ad))};
    }

    // The common denominator is a_ad·(b_ad/g), which overflows far less often than a_ad·b_ad.
    std::uint64_t g{limb::gcd(a_ad, b_ad)};
    std::uint64_t a_ad_r{a_ad / g}; // a_ad / gcd, coprime with b_ad_r
    std::uint64_t b_ad_r{b_ad / g};

    std::uint64_t denominator;
    std::uint64_t A;
    std::uint64_t B;

    if constexpr (Checked)
    {
      if (mul_overflow(a_ad, b_ad_r, &denominator) // lcm(a_ad, b_ad)
          || !std::in_range<std::int64_t>(denominator))
      {
        return ret_t{fail<"rational +: denominator overflow", Loud>(error::overflow)};
      }
      if (mul_overflow(a.Num, b_ad_r, &A) || mul_overflow(b.Num, a_ad_r, &B))
      {
        // Mixed signs: |A − B| can fit uint64 even when a cross product does not (1024 − m/2^54),
        // so the difference is retried in 128 bits.
        if (a_neg != b_neg)
        {
          const limb::pair<std::uint64_t> A2{limb::mul(a.Num, b_ad_r)};
          const limb::pair<std::uint64_t> B2{limb::mul(b.Num, a_ad_r)};
          const bool                      a_bigger{A2.Hi != B2.Hi ? A2.Hi > B2.Hi : A2.Lo > B2.Lo};
          const limb::pair<std::uint64_t> big{a_bigger ? A2 : B2}, small{a_bigger ? B2 : A2};
          if (big.Hi - small.Hi - (big.Lo < small.Lo ? 1u : 0u) == 0)
            return ret_t{reduced_parts(big.Lo - small.Lo, with_sign(a_neg ? a_bigger : !a_bigger, denominator))};
        }
        return ret_t{fail<"rational +: cross-multiplication overflow", Loud>(error::overflow)};
      }
    }
    else
    {
      denominator = a_ad * b_ad_r;
      A           = a.Num * b_ad_r;
      B           = b.Num * a_ad_r;
    }

    if (a_neg == b_neg)
    {
      std::uint64_t numerator;
      if constexpr (Checked)
      {
        if (add_overflow(A, B, &numerator))
        {
          return ret_t{fail<"rational +: numerator sum overflow", Loud>(error::overflow)};
        }
      }
      else
        numerator = A + B;

      // Both are > 0 here: assemble and reduce, without the constructor's checks.
      reduce_sum(numerator, denominator, g);
      return ret_t{rational_from_parts(numerator, with_sign(a_neg, denominator))};
    }

    // (Exact cancellation needs a == −b, which took the branch above.)
    std::uint64_t numerator{(A > B) ? (A - B) : (B - A)};
    const bool    r_neg{a_neg ? (A > B) : (B > A)};
    reduce_sum(numerator, denominator, g);
    return ret_t{rational_from_parts(numerator, with_sign(r_neg, denominator))};
  }

  template <bool Checked, bool Loud = true>
  inline constexpr auto rational_mul(rational a, rational b)
  {
    using ret_t = std::conditional_t<Checked, std::expected<rational, error>, rational>;
    if (a.Num == 0 || b.Num == 0)
      return ret_t{rational{0}};

    bool          r_neg{(a.Den < 0) != (b.Den < 0)};
    std::uint64_t a_ad{abs_den(a.Den)};
    std::uint64_t b_ad{abs_den(b.Den)};

    if (a_ad == 1 && b_ad == 1)
    {
      std::uint64_t numerator;
      if constexpr (Checked)
      {
        if (mul_overflow(a.Num, b.Num, &numerator))
        {
          return ret_t{fail<"rational *: numerator overflow", Loud>(error::overflow)};
        }
      }
      else
        numerator = a.Num * b.Num;

      return ret_t{rational_from_parts(numerator, with_sign(r_neg, 1))};
    }

    cancel_gcd(a.Num, b_ad);
    cancel_gcd(b.Num, a_ad);

    std::uint64_t numerator;
    std::uint64_t denominator;
    if constexpr (Checked)
    {
      if (mul_overflow(a.Num, b.Num, &numerator) || mul_overflow(a_ad, b_ad, &denominator)
          || !std::in_range<std::int64_t>(denominator))
      {
        return ret_t{fail<"rational *: numerator or denominator overflow", Loud>(error::overflow)};
      }
    }
    else
    {
      numerator   = a.Num * b.Num;
      denominator = a_ad * b_ad;
    }

    // The cross-cancellations leave the parts coprime.
    return ret_t{rational_from_parts(numerator, with_sign(r_neg, denominator))};
  }

  // 1 / a. The parts are coprime, so the swapped ones are too, and the sign moves with the denominator. Pre:
  // a != 0, and its numerator fits int64.
  inline constexpr rational rational_inv(rational a)
  {
    return rational_from_parts(abs_den(a.Den), signed_numerator(a));
  }

  // div(a, b): checked, cross-reduced; unchecked, a * inv(b) (the caller's contract).
  template <bool Checked, bool Loud = true>
  inline constexpr auto rational_div(rational a, rational b)
  {
    using ret_t = std::conditional_t<Checked, std::expected<rational, error>, rational>;

    if constexpr (Checked)
    {
      // Cross-reduced first: b.Num need not fit the denominator alone (x/x with x > 2^63 is 1).
      if (b.Num == 0)
        return ret_t{fail<"rational /: division by zero", Loud>(error::division_by_zero)};
      if (a.Num == 0)
        return ret_t{rational{0}};
      const std::uint64_t g1{limb::gcd(a.Num, b.Num)};
      const std::uint64_t g2{limb::gcd(abs_den(a.Den), abs_den(b.Den))};
      std::uint64_t       num, den;
      if (mul_overflow(a.Num / g1, abs_den(b.Den) / g2, &num)
          || mul_overflow(abs_den(a.Den) / g2, b.Num / g1, &den) || !std::in_range<std::int64_t>(den))
        return ret_t{fail<"rational /: numerator or denominator overflow", Loud>(error::overflow)};
      const bool neg{(a.Den < 0) != (b.Den < 0)};
      return ret_t{rational_from_parts(num, with_sign(neg, den))};
    }
    else
      return rational_mul<false>(a, rational_inv(b));
  }

  // The caller guarantees that no product overflows, no zero divisor, and a denominator within int64.
  inline constexpr rational add_unchecked(rational a, rational b) { return rational_add<false>(a, b); }

  inline constexpr rational mul_unchecked(rational a, rational b) { return rational_mul<false>(a, b); }

  inline constexpr rational div_unchecked(rational a, rational b) { return rational_div<false>(a, b); }

  [[nodiscard]] inline constexpr rational rational::operator-() const
  {
    if (Num == 0)
      return *this;

    return rational_from_parts(Num, -Den);
  }

  [[nodiscard]] inline constexpr auto operator<=>(rational lhs, rational rhs) -> std::strong_ordering
  {
    const int lhs_sign{sign(lhs)}, rhs_sign{sign(rhs)};
    if (lhs_sign != rhs_sign)
      return lhs_sign <=> rhs_sign;
    // The magnitudes cross-multiplied in 128 bits, reversed for negative values: exact for every pair, no division.
    const std::uint64_t lhs_ad{abs_den(lhs.Den)}, rhs_ad{abs_den(rhs.Den)};
    return lhs_sign < 0 ? limb::mul_compare(rhs.Num, lhs_ad, lhs.Num, rhs_ad)
                        : limb::mul_compare(lhs.Num, rhs_ad, rhs.Num, lhs_ad);
  }

  // lhs against a finite double finer than 2^-62:
  // |lhs| = N/D against s·2^-k as N·2^k against s·D, within two 64-bit factors.
  [[nodiscard]] [[gnu::cold]] [[gnu::noinline]] constexpr std::strong_ordering
  compare_fine_double(rational lhs, double rhs)
  {
    const int ls{sign(lhs)}, rs{rhs < 0 ? -1 : 1};
    if (ls != rs)
      return ls <=> rs;
    const auto [s, exp2] = abs_fields(rhs);
    const int           k{-exp2}; // rhs = s·2^-k, k > 62
    const std::uint64_t n{lhs.Num}, d{abs_den(lhs.Den)};
    // s·D < 2^117: past that width N·2^k is larger.
    const auto mag{std::bit_width(n) + k > 117
                     ? std::strong_ordering::greater
                     : limb::mul_compare(n << (k - 63), std::uint64_t{1} << 63, s, d)}; // N·2^(k−63) < 2^54
    return ls < 0 ? (0 <=> mag) : mag;
  }

  // lhs against a double, exactly (non-finite raises). Every rational lies inside ±2^64,
  // so a larger double is decided by its sign.
  [[nodiscard]] inline constexpr std::strong_ordering compare_double(rational lhs, double rhs)
  {
    if (is_finite(rhs) && past_64_bits(rhs)) [[unlikely]]
      return rhs < 0 ? std::strong_ordering::greater : std::strong_ordering::less;
    if (abs_fraction_exact(rhs) || not is_finite(rhs)) [[likely]]
      return lhs <=> rational{rhs};
    return compare_fine_double(lhs, rhs);
  }

  // lhs against a floating point of any width: a long double with bits past the double's compares
  // as N·2^180 against its scaled magnitude times D.
  template <std::floating_point T>
  [[nodiscard]] constexpr std::strong_ordering compare_float(rational lhs, T rhs)
  {
    if constexpr (wide_float<T>)
      if (is_finite(rhs) && !is_double_value(rhs)) [[unlikely]]
      {
        const int ls{sign(lhs)}, rs{rhs < 0 ? -1 : 1};
        if (ls != rs)
          return ls <=> rs;
        const T              a{rhs < 0 ? -rhs : rhs};
        std::strong_ordering mag{std::strong_ordering::equal};
        if (!(a < static_cast<T>(0x1p64))) // past every rational
          mag = std::strong_ordering::less;
        else if (a < static_cast<T>(0x1p-64)) // below every nonzero rational
          mag = std::strong_ordering::greater;
        else
        {
          using W = wide_uint<5>;
          const auto [m, tail] = scaled_magnitude(a);
          mag = (W{lhs.Num} << wide_float_shift) <=> W{m} * W{abs_den(lhs.Den)};
          if (mag == 0)
            mag = 0 <=> tail;
        }
        return ls < 0 ? (0 <=> mag) : mag;
      }
    return compare_double(lhs, static_cast<double>(rhs));
  }

  template <plain_number T>
  [[nodiscard]] constexpr bool rational::operator==(T value) const
  {
    if constexpr (std::floating_point<T>)
      return compare_float(*this, value) == 0;
    else
      return operator==(rational{value});
  }

  template <plain_number T>
  [[nodiscard]] inline constexpr auto operator<=>(T lhs, rational rhs)
  {
    if constexpr (std::floating_point<T>)
      return 0 <=> compare_float(rhs, lhs);
    else
      return rational{lhs} <=> rhs;
  }

  template <plain_number T>
  [[nodiscard]] inline constexpr auto operator<=>(rational lhs, T rhs)
  {
    if constexpr (std::floating_point<T>)
      return compare_float(lhs, rhs);
    else
      return lhs <=> rational{rhs};
  }

  // The operators, all consteval, like a grid number's: an overflow is a compile error that names the operation.
  // At run time exact values are nums; the library's own steps on rational raws are the named functions above.

  // A 64-bit step may overflow although the sum fits once reduced, which add_wide settles.
  [[nodiscard]] inline consteval rational operator+(rational lhs, rational rhs)
  {
    const auto r{rational_add<true, false>(lhs, rhs)};
    return r ? *r : *add_wide<true>(lhs, rhs);
  }

  [[nodiscard]] inline consteval rational operator-(rational lhs, rational rhs) { return lhs + -rhs; }

  [[nodiscard]] inline consteval rational operator*(rational lhs, rational rhs)
  {
    return *rational_mul<true>(lhs, rhs);
  }

  [[nodiscard]] inline consteval rational operator/(rational lhs, rational rhs)
  {
    return *rational_div<true>(lhs, rhs);
  }

  // The checked ops as error values, in constant evaluation too: for the 64-bit fast steps,
  // each with an exact fallback, and for code that asks whether a result fits.
  [[nodiscard]] inline constexpr std::expected<rational, error> try_add(rational a, rational b)
  {
    const auto r{rational_add<true, false>(a, b)};
    if (!r) [[unlikely]]
      return add_wide<false>(a, b);
    return r;
  }
  [[nodiscard]] inline constexpr std::expected<rational, error> try_sub(rational a, rational b)
  {
    return try_add(a, -b);
  }
  [[nodiscard]] inline constexpr std::expected<rational, error> try_mul(rational a, rational b)
  {
    return rational_mul<true, false>(a, b);
  }
  [[nodiscard]] inline constexpr std::expected<rational, error> try_div(rational a, rational b)
  {
    return rational_div<true, false>(a, b);
  }

#define LIBQ_RATIONAL_OP(op)                                           \
  template <plain_number T>                                            \
  [[nodiscard]] inline consteval auto operator op(T lhs, rational rhs) \
  {                                                                    \
    return rational{lhs} op rhs;                                       \
  }                                                                    \
  template <plain_number T>                                            \
  [[nodiscard]] inline consteval auto operator op(rational lhs, T rhs) \
  {                                                                    \
    return lhs op rational{rhs};                                       \
  }                                                                    \
  inline consteval rational& rational::operator op##=(rational rhs)    \
  {                                                                    \
    *this = *this op rhs;                                              \
    return *this;                                                      \
  }                                                                    \
  template <plain_number T>                                            \
  inline consteval rational& operator op##=(rational& lhs, T rhs)      \
  {                                                                    \
    return lhs op##= rational{rhs};                                    \
  }

  LIBQ_RATIONAL_OP(+)
  LIBQ_RATIONAL_OP(-)
  LIBQ_RATIONAL_OP(*)
  LIBQ_RATIONAL_OP(/)
#undef LIBQ_RATIONAL_OP

  [[nodiscard]] inline constexpr bool divides_evenly(rational dividend, rational divisor)
  {
    if (divisor == 0)
      return true; // the convention: everything divides 0 evenly

    // Whether dividend/divisor is an integer, without forming the quotient:
    // for p/q over r/s in lowest terms, iff q | s and r | p.
    const std::uint64_t p{dividend.Num}, q{abs_den(dividend.Den)};
    const std::uint64_t r{divisor.Num}, s{abs_den(divisor.Den)};
    return (s % q == 0) && (p % r == 0);
  }
} // namespace q::detail

// (Internal: the raw of continuous nums and the fast path of exact arithmetic. To a user an exact value is a num.)

#endif // LIBQ_ID_DETAIL_RATIONAL_HPP
