// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_FLOAT_BITS_HPP
#define LIBQ_ID_DETAIL_FLOAT_BITS_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/error.hpp> // error, detail::raise

#include <bit>
#include <limits>
#include <concepts>
#include <cstdint>
#include <utility>

// Floating-point values read and built from their IEEE-754 bits, constexpr and without <cmath>.
namespace q::detail
{
  // The binary64 fields: the sign, 52 stored significand bits, and the 11-bit biased exponent
  // (0: zero or subnormal, 0x7FF: infinity or NaN).
  inline constexpr std::uint64_t sign_mask     = 0x8000'0000'0000'0000;
  inline constexpr std::uint64_t mantissa_mask = 0x000F'FFFF'FFFF'FFFF;
  constexpr int biased_exponent(std::uint64_t bits) noexcept { return static_cast<int>((bits >> 52) & 0x7FF); }

  // A finite |value| as Significand·2^Exp2, exactly.
  struct float_fields
  {
    std::uint64_t Significand;
    int           Exp2;
  };
  constexpr float_fields abs_fields(double value) noexcept
  {
    const auto          bits{std::bit_cast<std::uint64_t>(value)};
    const int           e   {biased_exponent(bits)};
    const std::uint64_t m   {bits & mantissa_mask};
    return e == 0 ? float_fields{m, 1 - 1023 - 52} : float_fields{m | std::uint64_t{1} << 52, e - 1023 - 52};
  }

  inline constexpr double frexp(double value, int* exp) noexcept
  {
    if (value == 0.0)
    {
      *exp = 0;
      return value;
    }

    auto bits{std::bit_cast<std::uint64_t>(value)};
    auto e   {biased_exponent(bits)};

    if (e == 0x7FF)
    {
      *exp = 0;
      return value;
    }

    if (e == 0)
    {
      // A subnormal: scale up and recurse.
      double scaled{value * 0x1p53};
      double result{frexp(scaled, exp)};
      *exp -= 53;
      return result;
    }

    *exp = e - 0x3FE;
    bits = (bits & (sign_mask | mantissa_mask)) | (std::uint64_t{0x3FE} << 52);
    return std::bit_cast<double>(bits);
  }

  // value·2^exp for any exp, rounded to nearest even. Past ±2200 every finite double overflows
  // or underflows alike, so exp is clamped there.
  constexpr double ldexp(double value, int exp) noexcept
  {
    exp = exp > 2200 ? 2200 : exp < -2200 ? -2200 : exp;
    if (value == 0.0 || exp == 0)
      return value;

    auto bits{std::bit_cast<std::uint64_t>(value)};
    auto e   {biased_exponent(bits)};

    if (e == 0x7FF)
      return value; // inf or NaN

    // Normalize a subnormal.
    int extra{0};
    if (e == 0)
    {
      bits  = std::bit_cast<std::uint64_t>(value * 0x1p53);
      e     = biased_exponent(bits);
      extra = -53;
    }

    int new_exp{e + exp + extra};

    if (new_exp >= 0x7FF) // overflow: ±inf
    {
      return (bits & sign_mask) ? -std::numeric_limits<double>::infinity() : std::numeric_limits<double>::infinity();
    }

    if (new_exp > 0) // a normal result
    {
      bits = (bits & (sign_mask | mantissa_mask)) | (static_cast<std::uint64_t>(new_exp) << 52);
      return std::bit_cast<double>(bits);
    }

    // A subnormal result, or an underflow.
    auto mantissa{(bits & mantissa_mask) | (std::uint64_t{1} << 52)};
    int  shift   {1 - new_exp};

    if (shift > 53)
      return std::bit_cast<double>(bits & sign_mask); // ±0

    // Round to nearest even.
    std::uint64_t dropped{mantissa & ((std::uint64_t{1} << shift) - 1)};
    mantissa >>= shift;
    std::uint64_t halfway{std::uint64_t{1} << (shift - 1)};
    if (dropped > halfway || (dropped == halfway && (mantissa & 1)))
      ++mantissa;

    bits = (bits & sign_mask) | mantissa;
    return std::bit_cast<double>(bits);
  }

  // value·2^k by one multiplication where 2^k is a normal double, else by ldexp. For the run-time kernels.
  constexpr double scale_pow2(double value, int k) noexcept
  {
    if (k >= -1022 && k <= 1023) [[likely]]
      return value * std::bit_cast<double>(static_cast<std::uint64_t>(k + 1023) << 52);
    return ldexp(value, k);
  }

  // By comparisons only: NaN compares false with everything.
  template <std::floating_point T>
  constexpr bool is_finite(T v) noexcept
  {
    return v == v && v < std::numeric_limits<T>::infinity() && -std::numeric_limits<T>::infinity() < v;
  }

  // |v| ≥ 2^64 or NaN: past every 64-bit integer and rational.
  template <std::floating_point T>
  constexpr bool past_64_bits(T v) noexcept
  {
    return !(v < static_cast<T>(0x1p64) && v > static_cast<T>(-0x1p64));
  }

  // Whether abs_fraction keeps a finite double below 2^64 exactly: its reduced denominator is at most 2^62.
  // Every |value| ≥ 2^-10 qualifies.
  constexpr bool abs_fraction_exact(double value) noexcept
  {
    const auto bits{std::bit_cast<std::uint64_t>(value) & ~sign_mask};
    if (biased_exponent(bits) >= 1023 - 10 || bits == 0)
      return true;
    const auto [significand, exp2] = abs_fields(value);
    return exp2 + std::countr_zero(significand) >= -62;
  }

  // A finite double as num/den, den a power of two, the engine behind rational(double).
  constexpr std::pair<std::uint64_t, std::uint64_t> abs_fraction(double value, bool& exact)
  {
    if (not is_finite(value))
      raise(error::not_finite, "q::detail::abs_fraction: non-finite double");

    if (value == 0.0)
      return {0, 1};
    auto [significand, exp2] = abs_fields(value); // |value|; the sign is the caller's job

    // value == significand · 2^exp2, as num/den.
    if (exp2 >= 0) // integer-valued: scale up, den = 1
    {
      // |value| ≥ 2^64 has no 64-bit numerator.
      if (exp2 > 64 - std::bit_width(significand))
      {
        if consteval
        {
          constexpr_error<"no 64-bit rational for a double of magnitude 2^64 or more">();
        }
        raise(error::overflow, "q::detail::abs_fraction: |double| >= 2^64");
      }
      return {significand << exp2, 1};
    }

    // exp2 < 0: den = 2^(−exp2), capped at 2^62, since den is stored signed.
    // Past the cap the significand's low bits drop: every subnormal, and normals below about 2^-62, down to 0.
    int           den_pow{-exp2};
    constexpr int max_pow{62};
    if (den_pow > max_pow)
    {
      const int drop{den_pow - max_pow};
      exact       = drop <= std::countr_zero(significand); // only zero bits dropped
      significand = (drop >= 64) ? 0 : (significand >> drop);
      // The canonical {0, 1}, which callers take as it is.
      if (significand == 0)
        return {0, 1};
      den_pow = max_pow;
    }
    std::uint64_t den{std::uint64_t{1} << den_pow};

    // One shift by the shared factors of two.
    if (significand != 0)
    {
      const int trailing{std::countr_zero(significand)};
      const int shift   {trailing < den_pow ? trailing : den_pow};
      significand >>= shift;
      den >>= shift;
    }
    return {significand, den};
  }
  constexpr std::pair<std::uint64_t, std::uint64_t> abs_fraction(double value)
  {
    bool exact{true};
    return abs_fraction(value, exact);
  }

  // A long double whose value is a double.
  template <std::floating_point T>
  [[nodiscard]] constexpr bool is_double_value(T v) noexcept
  {
    return static_cast<T>(static_cast<double>(v)) == v; // NaN: false
  }

  // A long double wider than double, whose extra bits every exact path keeps.
  template <typename T>
  concept wide_float = std::floating_point<T> && (sizeof(T) > sizeof(double));

  // Whether a finite double d lies halfway between two adjacent floats.
  // There a cast breaks a tie that d's source value may not have, so the value must round again from its exact form.
  // f and the other neighbour f + 2(d − f) are exact in double.
  template <std::floating_point T>
  [[nodiscard]] constexpr bool narrow_midpoint(double d) noexcept
  {
    if constexpr (std::same_as<T, float> && std::numeric_limits<float>::is_iec559)
    {
      // On the bits: where float is normal, a tie has exactly 2^28 in the 29 bits that float drops.
      const auto bits{std::bit_cast<std::uint64_t>(d)};
      const int  e   {biased_exponent(bits)};
      if (e >= 1023 - 126 && e <= 1023 + 127) [[likely]]
        return (bits & 0x1FFF'FFFF) == 0x1000'0000;
      return (bits & ~sign_mask) != 0;
    }
    const T f{static_cast<T>(d)};
    if (!is_finite(f))
      return true; // past T's largest finite: decide exactly
    const double g{static_cast<double>(f) + 2 * (d - static_cast<double>(f))};
    return g != static_cast<double>(f) && static_cast<double>(static_cast<T>(g)) == g;
  }

  // A finite double's fields normalized: |d| = Significand·2^Exp2, Significand of 53 bits ({0, 0} for 0).
  [[nodiscard]] constexpr float_fields double_parts(double d) noexcept
  {
    const auto [m, exp2] = abs_fields(d);
    if (m == 0)
      return {0, 0};
    const int shift = 53 - std::bit_width(m); // a subnormal's leading 1 moves up
    return {m << shift, exp2 - shift};
  }

  // The doubles a floating point splits into, each the rounding error of the last:
  // f(part) for each, until a part is 0, f returns false, or 8 parts. Returns what is left.
  template <std::floating_point T, typename F>
  constexpr T for_each_double_part(T v, F f)
  {
    T rem{v};
    for (int i = 0; i < 8 && rem != 0; ++i)
    {
      const double d{static_cast<double>(rem)};
      if (d == 0 || !f(d))
        break;
      rem -= static_cast<T>(d);
    }
    return rem;
  }

} // namespace q::detail

#endif // LIBQ_ID_DETAIL_FLOAT_BITS_HPP
