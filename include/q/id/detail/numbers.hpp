// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_NUMBERS_HPP
#define LIBQ_ID_DETAIL_NUMBERS_HPP

#include <q/id/detail/config.hpp>

#include <concepts>
#include <cstdint>
#include <limits>
#include <type_traits>

// The overflow-detecting add, sub and mul, the concepts of plain numbers, and safe_abs.
namespace q
{
  namespace detail
  {
    // True on overflow; *result holds the wrapped value either way. (After Peter Sommerlad's odins.h, MIT license,
    // on GCC's __builtin_*_overflow: C++26's ckd_add is not constexpr in libstdc++ 16.)
    template <std::integral T>
    [[nodiscard]] constexpr bool add_overflow(T l, T r, T* result) noexcept
    {
      return __builtin_add_overflow(l, r, result);
    }

    template <std::integral T>
    [[nodiscard]] constexpr bool sub_overflow(T l, T r, T* result) noexcept
    {
      return __builtin_sub_overflow(l, r, result);
    }

    template <std::integral T>
    [[nodiscard]] constexpr bool mul_overflow(T l, T r, T* result) noexcept
    {
      return __builtin_mul_overflow(l, r, result);
    }

    struct rational;

    // A plain number, a value without a grid: integral, floating point, or the library's exact rational.
    // (Internal; the operand concept is numeric.)
    template <typename T>
    concept plain_number = std::integral<T> || std::floating_point<T> || std::same_as<rational, T>;

    // The builtin integers that are no numbers: a character ('5' is 53) and a bool. (int8_t and uint8_t are numbers.)
    template <typename T>
    concept character_or_bool =
      std::same_as<T, bool> || std::same_as<T, char> || std::same_as<T, wchar_t> || std::same_as<T, char8_t>
      || std::same_as<T, char16_t> || std::same_as<T, char32_t>;

    // The sources of the rational assignment path.
    template <typename T>
    concept fractional = std::floating_point<T> || std::same_as<rational, T>;

    // __int128: it takes the exact paths, never int64 or the 64-bit rational.
    template <typename T>
    concept wide_builtin = std::integral<T> && (std::numeric_limits<T>::digits > 64);

    // Whether a builtin integer's value fits the 64-bit rational's numerator.
    template <std::integral T>
    [[nodiscard]] constexpr bool fits_uint64_magnitude(T v) noexcept
    {
      if constexpr (wide_builtin<T>)
        return std::is_signed_v<T> && v < 0 ? !(v < -static_cast<T>(std::numeric_limits<std::uint64_t>::max()))
                                            : !(static_cast<T>(std::numeric_limits<std::uint64_t>::max()) < v);
      else
        return true;
    }

    template <std::signed_integral V>
    [[nodiscard]] constexpr std::uint64_t safe_abs(V value) noexcept
    {
      return (value >= 0) ? static_cast<std::uint64_t>(value) : std::uint64_t{0} - static_cast<std::uint64_t>(value);
    }
    // The int64 of a sign and a magnitude (at most 2^63, and 2^63 only when negative), modulo 2^64.
    [[nodiscard]] constexpr std::int64_t with_sign(bool negative, std::uint64_t magnitude) noexcept
    {
      return static_cast<std::int64_t>(negative ? std::uint64_t{0} - magnitude : magnitude);
    }
  } // namespace detail
} // namespace q

#endif // LIBQ_ID_DETAIL_NUMBERS_HPP
