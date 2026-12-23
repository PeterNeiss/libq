// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_NUMBER_TEXT_HPP
#define LIBQ_ID_DETAIL_NUMBER_TEXT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/rational.hpp> // rational, its checked arithmetic
#include <q/id/detail/error.hpp>    // error, constexpr_error

#include <algorithm>
#include <bit>
#include <expected>
#include <utility>

namespace q::detail
{
  // The number grammar of the literals and of text, read exactly:
  //   5, 1'000              integers
  //   1.25, .5, 1.5e2       decimals
  //   0xff, 0b1010          hexadecimal and binary integers
  //   0x1p-15, 0x1.8p3      hexadecimal with a power of two
  // A malformed or overflowing literal fails constant evaluation through constexpr_error<Msg>();
  // parse_text is the run-time form behind parse.
  constexpr int parse_digit(char c, int base)
  {
    if (c >= '0' && c <= '9')
    {
      int d{c - '0'};
      return d < base ? d : -1;
    }
    if (base == 16)
    {
      if (c >= 'a' && c <= 'f')
        return 10 + (c - 'a');
      if (c >= 'A' && c <= 'F')
        return 10 + (c - 'A');
    }
    return -1;
  }

  // Why a parse failed: a compile-time diagnostic for the literals, an error at run time.
  enum class parse_fail : unsigned char
  {
    none,
    empty,
    invalid_exponent,
    multiple_dots,
    dot_in_binary,
    invalid_digit,
    numerator_overflow,
    denominator_overflow,
    hex_fraction_too_long,
    p_exponent_too_large,
    p_exponent_denominator_overflow,
    e_exponent_numerator_overflow,
    e_exponent_denominator_overflow, // the overflow kinds last (parse_text)
  };

  struct parsed_number
  {
    rational   Value;
    parse_fail Fail;
  };

  // An unsigned number, scanned in one pass: the radix and the exponent come back, and each mantissa digit goes
  // to on_digit(d, in_frac, base), which returns false to stop the scan. parse_number (64-bit), parse_exact (wide),
  // parse_grid_literal (_g) and stand_in build on it, so all read one grammar.
  struct scanned_number
  {
    int        Base    = 10;
    int        Exp     = 0;     // capped at 100000: past it any value overflows
    bool       ExpNeg  = false;
    bool       HasP    = false; // 2^Exp (hex floats)
    bool       HasE    = false; // 10^Exp (decimal scientific)
    bool       Stopped = false; // on_digit returned false
    parse_fail Fail    = parse_fail::none;
  };

  template <typename OnDigit>
  [[gnu::always_inline]] constexpr scanned_number scan_number(const char* first, const char* last, OnDigit&& on_digit)
  {
    scanned_number r;
    auto fail = [&](parse_fail f)
    {
      r.Fail = f;
      return r;
    };
    if (last - first >= 2 && first[0] == '0') // a radix prefix
    {
      if (first[1] == 'x' || first[1] == 'X')
      {
        r.Base = 16;
        first += 2;
      }
      else if (first[1] == 'b' || first[1] == 'B')
      {
        r.Base = 2;
        first += 2;
      }
    }
    bool in_frac{false}, seen_digit{false};
    for (; first != last; ++first)
    {
      const char c{*first};
      if (c == '\'')
        continue;
      if (c == '.')
      {
        if (in_frac)
          return fail(parse_fail::multiple_dots);
        if (r.Base == 2)
          return fail(parse_fail::dot_in_binary);
        in_frac = true;
        continue;
      }
      if (((c == 'p' || c == 'P') && r.Base == 16) || ((c == 'e' || c == 'E') && r.Base == 10))
        break;
      const int d{parse_digit(c, r.Base)};
      if (d < 0)
        return fail(parse_fail::invalid_digit);
      seen_digit = true;
      if (!r.Stopped && !on_digit(d, in_frac, r.Base))
        r.Stopped = true; // keep scanning: malformed text still reports invalid_format
    }
    if (!seen_digit)
      return fail(parse_fail::empty);
    if (first == last)
      return r;
    (r.Base == 16 ? r.HasP : r.HasE) = true;
    bool exp_seen_digit{false}, exp_seen_sign{false}; // one sign, right after e or p
    for (++first; first != last; ++first)
    {
      const char c{*first};
      if (c == '\'')
        continue;
      if (!exp_seen_digit && !exp_seen_sign && (c == '+' || c == '-'))
      {
        r.ExpNeg      = (c == '-');
        exp_seen_sign = true;
        continue;
      }
      if (c < '0' || c > '9')
        return fail(parse_fail::invalid_exponent);
      if (r.Exp < 100000)
        r.Exp = r.Exp * 10 + (c - '0');
      exp_seen_digit = true;
    }
    if (!exp_seen_digit)
      return fail(parse_fail::invalid_exponent);
    return r;
  }

  // An unsigned number as a 64-bit rational.
  constexpr parsed_number parse_number(const char* first, const char* last)
  {
    auto fail = [](parse_fail f) { return parsed_number{rational{}, f}; };
    std::uint64_t num       {0};
    int           frac_len  {0};
    int           frac_zeros{0}; // deferred fractional zeros
    // A fractional zero matters only before a nonzero digit, so trailing zeros cannot overflow.
    const scanned_number sc{scan_number(
      first, last,
      [&](int d, bool in_frac, int base)
      {
        const std::uint64_t base_u{static_cast<std::uint64_t>(base)};
        if (in_frac && d == 0)
        {
          ++frac_zeros;
          return true;
        }
        for (; frac_zeros > 0; --frac_zeros, ++frac_len)
          if (mul_overflow(num, base_u, &num))
            return false;
        if (mul_overflow(num, base_u, &num) || add_overflow(num, static_cast<std::uint64_t>(d), &num))
          return false;
        if (in_frac)
          ++frac_len;
        return true;
      })};
    if (sc.Fail != parse_fail::none)
      return fail(sc.Fail);
    if (sc.Stopped)
      return fail(parse_fail::numerator_overflow);

    // The denominator from the fractional part: 10^frac_len for decimal, 2^(4·frac_len) for hex.
    std::uint64_t den{1};
    if (sc.Base == 10)
    {
      for (int k = 0; k < frac_len; ++k)
        if (mul_overflow(den, std::uint64_t{10}, &den))
          return fail(parse_fail::denominator_overflow);
    }
    else if (sc.Base == 16)
    {
      const int shift{4 * frac_len};
      if (shift >= 64)
        return fail(parse_fail::hex_fraction_too_long);
      den <<= shift;
    }

    // Zero stays zero whatever the exponent.
    if (num == 0)
      return parsed_number{rational{std::uint64_t{0}}, parse_fail::none};

    // The exponent scales the numerator, or the denominator when negative.
    std::uint64_t& side{sc.ExpNeg ? den : num};
    // A binary exponent (p). The factors of two cancel first,
    // so only a value past the 64-bit rational fails: 0x10p-66 is 2^-62.
    if (sc.HasP)
    {
      std::uint64_t& other {sc.ExpNeg ? num : den}; // the side the shift cancels against
      const int      cancel{std::min(std::countr_zero(other), sc.Exp)};
      other >>= cancel;
      const int e{sc.Exp - cancel};
      if (e >= 64)
        return fail(parse_fail::p_exponent_too_large);
      if (side > ~std::uint64_t{0} >> e)
        return fail(sc.ExpNeg ? parse_fail::p_exponent_denominator_overflow : parse_fail::numerator_overflow);
      side <<= e;
    }
    // A decimal exponent (e).
    if (sc.HasE)
      for (int k = 0; k < sc.Exp; ++k)
        if (mul_overflow(side, std::uint64_t{10}, &side))
          return fail(sc.ExpNeg ? parse_fail::e_exponent_denominator_overflow
                                : parse_fail::e_exponent_numerator_overflow);

    // In lowest terms before the denominator check: 0.5e-18 is 1/(2·10^18).
    cancel_gcd(num, den);
    if (!std::in_range<std::int64_t>(den))
      return fail(parse_fail::denominator_overflow);
    return parsed_number{rational{num, den}, parse_fail::none};
  }

  // Whether a literal is octal to C++: a leading 0, then only digits.
  // The grammar here is decimal, so 010 would silently be ten: refused.
  template <char... Chars>
  consteval bool octal_literal()
  {
    return sizeof...(Chars) >= 2 && Chars...[0] == '0' && ((Chars == '\'' || (Chars >= '0' && Chars <= '9')) && ...);
  }

  // Text as an optional sign and [First, Slash), with the denominator after Slash when Slash != last.
  struct signed_fraction_text
  {
    bool        Neg;
    const char* First;
    const char* Slash;
  };
  constexpr signed_fraction_text split_fraction(const char* first, const char* last) noexcept
  {
    const bool neg{first != last && *first == '-'};
    if (first != last && (*first == '+' || *first == '-'))
      ++first;
    return {neg, first, std::find(first, last, '/')};
  }

  // The sign and N/D around one (text → an expected value); N/0 is division_by_zero.
  template <class One, class IsZero>
  constexpr auto parse_fraction(const char* first, const char* last, One one, IsZero is_zero)
  {
    const auto [neg, f, slash] = split_fraction(first, last);
    auto v{one(f, slash)};
    if (v && slash != last)
    {
      const auto d{one(slash + 1, last)};
      if (!d)
        return d;
      if (is_zero(*d))
        return decltype(v){std::unexpect, error::division_by_zero};
      v = *v / *d;
    }
    if (v && neg)
      v = -*v;
    return v;
  }

  // Whether text is a fraction N/D, which the exact parser reads (wide_value.hpp).
  constexpr bool fraction_text(const char* first, const char* last) noexcept
  {
    return std::find(first, last, '/') != last;
  }

  // [-+]digits[.digits] with at most 18 digits, and nothing else. (Always inline: parse's fast path, which GCC's
  // unit-growth limit otherwise leaves out of line in some translation units, at 30 instructions more a call.)
  struct plain_decimal_t
  {
    std::int64_t Value;
    int          Decimals;
    bool         Ok;
  };
  [[gnu::always_inline]] constexpr plain_decimal_t plain_decimal(const char* first, const char* last) noexcept
  {
    constexpr plain_decimal_t no{0, 0, false};
    bool neg{false};
    if (first != last && (*first == '-' || *first == '+'))
      neg = *first++ == '-';
    std::int64_t v{0};
    int          digits{0}, decimals{-1};
    for (; first != last; ++first)
    {
      const char c{*first};
      if (c >= '0' && c <= '9')
      {
        if (++digits > 18)
          return no;
        v = v * 10 + (c - '0');
        if (decimals >= 0)
          ++decimals;
      }
      else if (c == '.' && decimals < 0)
        decimals = 0;
      else
        return no;
    }
    if (digits == 0 || decimals == 0) // "", "-", "1." and "." take the full grammar
      return no;
    return {neg ? -v : v, decimals < 0 ? 0 : decimals, true};
  }

  // 10^n in T (n ≤ 18 for an int64, 19 for a uint64).
  template <class T = std::int64_t>
  constexpr T power_of_ten(int n) noexcept
  {
    T p{1};
    for (int i = 0; i < n; ++i)
      p *= 10;
    return p;
  }
  // v/10^d (|v| < 10^18, d ≤ 18) in lowest terms without a gcd: only v's trailing zero bits and factors 5 cancel.
  constexpr rational decimal_rational(std::int64_t v, int d) noexcept
  {
    std::uint64_t m{v < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(v) : static_cast<std::uint64_t>(v)};
    if (m == 0)
      return rational_from_parts(0, 1);
    const int twos{std::countr_zero(m) < d ? std::countr_zero(m) : d};
    m >>= twos;
    int fives{0};
    while (fives < d && m % 5 == 0)
    {
      m /= 5;
      ++fives;
    }
    std::int64_t den{std::int64_t{1} << (d - twos)};
    for (int i = fives; i < d; ++i)
      den *= 5;
    return rational_from_parts(m, v < 0 ? -den : den);
  }

  // Run-time text → an exact value, for a number that is no fraction. Malformed text is error::invalid_format;
  // a value past 64 bits is error::overflow, which sends parse to the exact parser.
  constexpr std::expected<rational, error> parse_text(const char* first, const char* last)
  {
    const auto [neg, f, slash] = split_fraction(first, last);
    const parsed_number r{parse_number(f, slash)};
    if (r.Fail != parse_fail::none || slash != last)
      return std::unexpected{r.Fail >= parse_fail::numerator_overflow ? error::overflow : error::invalid_format};
    return neg ? -r.Value : r.Value;
  }
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_NUMBER_TEXT_HPP
