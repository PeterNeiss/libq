// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// io: ALL of the library's string / stream / std::format support, gathered into one opt-in header.
// The core (id.hpp and everything it pulls) never includes this,
// so a freestanding / bare-metal build that never includes "q/id/io.hpp"
// pays zero <string>/<ostream>/<format> cost.
//
// Provides:
//   * to_string(rational | interval | grid | num_like | arithmetic | error)
//   * to_string_debug(num_like)        value + raw + raw type + grid
//   * operator<< and operator>> (one token, failbit on error)
//   * parse<B, F>(std::string_view), parse_exact<B>(std::string_view)
//   * std::formatter<id<key{G, P}>>, std::formatter<rational> (with <format>)
//   * type_name_of<B>                   a readable name of a num type
// units/io.hpp builds on it (to_string and std::formatter of quantities).
#ifndef LIBQ_ID_IO_HPP
#define LIBQ_ID_IO_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <format>
#include <numeric>
#include <istream>
#include <ostream>
#include <string>
#include <string_view>
#include <type_traits>

namespace q
{
  namespace detail
  {
    // Decimal digits of a wide integer: 19 digits per division by 10^19,
    // a normalized limb whose reciprocal is a constant (limb::div_preinv: two multiplications per limb, no divide),
    // written from the end of a buffer.
    template <std::size_t N, bool S>
    constexpr std::string wide_to_decimal(wide_int<N, S> v)
    {
      constexpr std::uint64_t d  {10'000'000'000'000'000'000ull}; // ≥ 2^63
      constexpr std::uint64_t inv{limb::reciprocal(d)};
      const bool              neg{v.negative()};
      wide_int<N, false>      u(neg ? -v : v);
      std::size_t             n{limb::top_size(u.Word, N)};
      char                    buf[N * 20 + 24];
      char* const             end{buf + sizeof buf};
      char*                   p  {end};
      while (n > 1 || (n == 1 && u.Word[0] >= d))
      {
        std::uint64_t r{0};
        for (std::size_t i = n; i-- > 0;)
        {
          const auto qr{limb::div_preinv(r, u.Word[i], d, inv)};
          u.Word[i] = qr.Hi;
          r         = qr.Lo;
        }
        while (n > 0 && u.Word[n - 1] == 0)
          --n;
        char        tmp[24];
        char* const e{std::to_chars(tmp, tmp + sizeof tmp, r).ptr};
        p -= 19;
        std::fill(p, p + 19, '0'); // r < 10^19: its digits, right-aligned
        std::copy_backward(tmp, e, p + 19);
      }
      char        tmp[24];
      char* const e{std::to_chars(tmp, tmp + sizeof tmp, n == 0 ? std::uint64_t{0} : u.Word[0]).ptr};
      p -= e - tmp;
      std::copy(tmp, e, p);
      if (neg)
        *--p = '-';
      return std::string(p, end);
    }

    // The digits of a wide magnitude in base 2, 8 or 16 (upper or lower case), or 10.
    template <std::size_t N>
    std::string wide_to_base(wide_int<N, false> u, int base, bool upper)
    {
      if (base == 10)
        return wide_to_decimal(u);
      const char* const digits{upper ? "0123456789ABCDEF" : "0123456789abcdef"};
      std::string       out;
      do
      {
        const auto [q, r] = divmod_small(u, static_cast<std::uint64_t>(base));
        out.insert(out.begin(), digits[r]);
        u = q;
      } while (!u.is_zero());
      return out;
    }

    // Decimal digits of num/den (den > 0) on demand: the integer part, then the fraction one chunk at a time.
    // Tail() says whether anything nonzero is left, which rounding needs to tell a tie from a value above it.
    template <std::size_t K>
    struct decimal_stream
    {
      using W = wide_uint<K + 1>;
      W Rem, Den;

      constexpr decimal_stream(const wide_uint<K>& num, const wide_uint<K>& den) : Rem{num}, Den{den} {}

      constexpr std::string whole()
      {
        const auto [q, r] = W::divmod(Rem, Den);
        Rem = r;
        return wide_to_decimal(q);
      }
      constexpr std::string next(int n)
      {
        std::string out;
        for (; n > 0; n -= 19)
        {
          const int chunk{n < 19 ? n : 19};
          const auto [q, r] = W::divmod(Rem * W{power_of_ten<std::uint64_t>(chunk)}, Den);
          char        digits[20];
          const auto  end{std::to_chars(digits, digits + sizeof digits, static_cast<std::uint64_t>(q)).ptr};
          const std::string_view part{digits, static_cast<std::size_t>(end - digits)};
          out.append(static_cast<std::size_t>(chunk) - part.size(), '0') += part;
          Rem = r;
        }
        return out;
      }
      constexpr bool tail() const { return !Rem.is_zero(); }
    };

    // The characters a uint64 takes at most (18446744073709551615). A to_chars that gets these, not the rest of its
    // buffer, leaves the writes after it provably inside the buffer (else GCC warns of an overflow, at -O2).
    inline constexpr std::ptrdiff_t u64_digits{20};

    // The same for 64-bit parts, in builtin integers:
    // the decimal digits by std::to_chars, and the fraction's by one multiplication (den divides 10^digits);
    // past 19 decimals, the wide form.
    template <std::size_t K>
    constexpr std::string fraction_to_string(bool neg, wide_uint<K> num, wide_uint<K> den, int min_digits);
    inline std::string fraction_to_string_u64(bool neg, std::uint64_t num, std::uint64_t den, int min_digits)
    {
      if (std::has_single_bit(den)) // a binary fraction: reduce by shifting
      {
        const int z{std::countr_zero(num | den)};
        num >>= z;
        den >>= z;
      }
      else
      {
        const std::uint64_t g{std::gcd(num, den)};
        num /= g;
        den /= g;
      }
      const int     twos{std::countr_zero(den)};
      std::uint64_t rest{den >> twos};
      int           fives{0};
      while (rest != 1 && rest % 5 == 0)
        rest /= 5, ++fives;
      char  buf[64]; // (-num/den is at most 42 characters)
      char* p{buf};
      if (neg && num != 0)
        *p++ = '-';
      if (rest != 1) // num/den
      {
        p    = std::to_chars(p, p + u64_digits, num).ptr;
        *p++ = '/';
        p    = std::to_chars(p, p + u64_digits, den).ptr;
        return std::string(buf, p);
      }
      int digits{twos > fives ? twos : fives};
      if (digits < min_digits)
        digits = min_digits;
      if (digits > 19)
        return fraction_to_string<1>(neg, wide_uint<1>{num}, wide_uint<1>{den}, min_digits);
      p = std::to_chars(p, p + u64_digits, num / den).ptr;
      if (digits != 0)
      {
        const std::uint64_t frac{(num % den) * (power_of_ten<std::uint64_t>(digits) / den)}; // < 10^digits
        *p++ = '.';
        char        tmp[24];
        char* const end{std::to_chars(tmp, tmp + sizeof tmp, frac).ptr};
        const auto  len{static_cast<int>(end - tmp)};
        for (int i = len; i < digits; ++i)
          *p++ = '0';
        p = std::copy(tmp, end, p);
      }
      return std::string(buf, p);
    }

    // num/den (den > 0) in the forms parse reads:
    // its exact decimal when the reduced denominator is 2^a·5^b (however many digits, and at least min_digits
    // decimals), else "num/den".
    template <std::size_t K>
    constexpr std::string fraction_to_string(bool neg, wide_uint<K> num, wide_uint<K> den, int min_digits)
    {
      using U = wide_uint<K>;
      const U g{wide_gcd(den, num)};
      num /= g;
      den /= g;
      std::string str = neg && !num.is_zero() ? "-" : "";
      U           rest{den};
      const int   twos{static_cast<int>(strip_factor(rest, 2))}; // ≤ the bit width
      const int   fives{static_cast<int>(strip_factor(rest, 5))};
      if (!(rest == U{1}))
        return str += wide_to_decimal(num) + "/" + wide_to_decimal(den);
      // num·10^digits/den is an integer: its decimals end there.
      decimal_stream<K> ds{num, den};
      str += ds.whole();
      int digits{twos > fives ? twos : fives};
      if (digits < min_digits)
        digits = min_digits;
      if (digits != 0)
        str += '.' + ds.next(digits);
      return str;
    }
  } // namespace detail

  // to_string: pretty-prints `rational`, `interval`, `grid`,
  // plus a fallback for plain arithmetic types and the exact form for nums.
  // A value prints as its exact decimal when it has one, else as num/den.
  [[nodiscard]] inline std::string to_string(q::detail::rational r)
  {
    return detail::fraction_to_string_u64(r.Den < 0, r.Num, detail::abs_den(r.Den), 0);
  }

  namespace detail
  {
    // The decimals every value of B prints with:
    // n for a decimal lattice, one whose value unit (the notch, or gcd(Notch, Lower) off 0)
    // has a denominator 2^a·5^b with b ≥ 1 (per<100>, 0.05, 1e-18), with n = max(a, b);
    // else 0 (the value decides).
    template <num_like B>
    inline constexpr int fixed_decimals = []
    {
      if constexpr (!notched<B>)
        return 0;
      else
      {
        grid_int  q{grid_denominator(grid_of<B>.value_unit())};
        const int two{static_cast<int>(strip_factor(q, 2))}; // ≤ the bit width
        const int five{static_cast<int>(strip_factor(q, 5))};
        return q == grid_int{1} && five > 0 ? (two > five ? two : five) : 0;
      }
    }();
    // A Q-format grid whose notch 1/K is a decimal notch (K divides 10^n for its n fixed decimals, n ≤ 18):
    // printed from the raw by integer steps.
    template <num_like B>
    inline constexpr std::uint64_t fixed_point_scale = []
    {
      if constexpr (!q_format_fits<B> || fixed_decimals<B> == 0 || fixed_decimals<B> > 18)
        return std::uint64_t{0};
      else
      {
        const std::uint64_t p{power_of_ten<std::uint64_t>(fixed_decimals<B>)};
        const std::uint64_t k{abs_den(notch64<B>.Den)};
        return p % k == 0 ? p / k : std::uint64_t{0};
      }
    }();
    template <num_like B>
    inline constexpr bool fixed_point_text = fixed_point_scale<B> != 0;
    // A Q-format grid with a binary notch 1/2^k, k ≤ 19: printed from the raw by a shift and one multiplication
    // (its fraction f/2^k has k − ctz(f) decimals, (f >> ctz(f))·5^(k − ctz(f)), below 10^19).
    template <num_like B>
    inline constexpr int binary_point_bits = []
    {
      if constexpr (!q_format_fits<B> || !notched<B>)
        return 0;
      else
      {
        const std::uint64_t k{abs_den(notch64<B>.Den)};
        return notch64<B>.Num == 1 && k > 1 && std::has_single_bit(k) && std::countr_zero(k) <= 19
             ? std::countr_zero(k)
             : 0;
      }
    }();
    inline constexpr auto powers_of_5 = []
    {
      std::array<std::uint64_t, 20> p{};
      p[0] = 1;
      for (std::size_t i = 1; i < p.size(); ++i)
        p[i] = p[i - 1] * 5;
      return p;
    }();
  } // namespace detail

  // A grid number of any size, in the forms of to_string(rational).
  [[nodiscard]] constexpr std::string to_string(const grid_number& g);

  [[nodiscard]] inline std::string to_string(interval ival)
  {
    std::string str{"["};

    str += q::to_string(ival.Lower);
    str += "..";
    str += q::to_string(ival.Upper);
    str += "]";
    return str;
  }

  [[nodiscard]] inline std::string to_string(grid g)
  {
    std::string str{"{"};

    str += q::to_string(g.interval());
    str += ", ";
    str += q::to_string(g.Notch);
    if (g.MaxDenominator != 0)
    {
      str += ", den<=";
      str += q::to_string(g.MaxDenominator);
    }
    str += "}";
    return str;
  }

  // delegate to std::to_string
  template <typename V>
    requires(std::integral<V> || std::floating_point<V>)
  [[nodiscard]] auto to_string(V value)
  {
    return std::to_string(value);
  }

  // type_name_of<T>: short raw-type label for to_string_debug.
  // Lives here (not in id/detail/numbers.hpp) so the core never pulls <string_view>.
  namespace detail
  {
    template <typename T>
    inline constexpr std::string_view type_name_of = wide_integer<T>       ? "wide_int"
                                                   : wide_rational_like<T> ? "wide_rational"
                                                                           : "unknown";
    template <>
    inline constexpr std::string_view type_name_of<std::uint8_t> = "uint8_t";
    template <>
    inline constexpr std::string_view type_name_of<std::uint16_t> = "uint16_t";
    template <>
    inline constexpr std::string_view type_name_of<std::uint32_t> = "uint32_t";
    template <>
    inline constexpr std::string_view type_name_of<std::uint64_t> = "uint64_t";
    template <>
    inline constexpr std::string_view type_name_of<std::int8_t> = "int8_t";
    template <>
    inline constexpr std::string_view type_name_of<std::int16_t> = "int16_t";
    template <>
    inline constexpr std::string_view type_name_of<std::int32_t> = "int32_t";
    template <>
    inline constexpr std::string_view type_name_of<std::int64_t> = "int64_t";
    template <>
    inline constexpr std::string_view type_name_of<rational> = "rational";
    template <>
    inline constexpr std::string_view type_name_of<point_slot> = "point";
    template <>
    inline constexpr std::string_view type_name_of<wide_uint<2>> = "wide_uint<2>";
    template <>
    inline constexpr std::string_view type_name_of<wide_uint<3>> = "wide_uint<3>";
  } // namespace detail

  // to_string / to_string_debug / operator<< for nums and rational.
  // The debug form also prints the raw value, raw type, and grid,
  // useful when inspecting failing tests or storage choices.
  namespace detail
  {
    // An exact value, with at least min_digits decimals.
    template <std::size_t K>
    std::string exact_to_string(wide_rational<K> f, int min_digits = 0)
    {
      const bool neg{f.Num.negative()};
      return fraction_to_string(neg, wide_uint<K>{neg ? -f.Num : f.Num}, wide_uint<K>{f.Den}, min_digits);
    }
  } // namespace detail

  template <std::size_t N, bool S>
  [[nodiscard]] inline std::string to_string(detail::wide_int<N, S> v)
  {
    return detail::wide_to_decimal(v);
  }

  // A grid number of any size, in decimal (reads the interned limbs; no new big values are formed at runtime).
  [[nodiscard]] constexpr std::string to_string(const detail::big_int& v)
  {
    detail::big::mag m = v.magnitude();
    std::string      out;
    do
    {
      // m /= 10^19, rem = m % 10^19
      const std::uint64_t rem{detail::limb::div_1(m.data(), m.data(), m.size(),
                                                  std::uint64_t{10'000'000'000'000'000'000ull})};
      detail::big::trim(m);
      char        digits[20];
      std::string part(digits, std::to_chars(digits, digits + sizeof digits, rem).ptr);
      if (!m.empty())
        part.insert(0, 19 - part.size(), '0');
      out.insert(0, part);
    } while (!m.empty());
    return v.negative() ? "-" + out : out;
  }

  namespace detail
  {
    template <std::size_t K>
    constexpr std::string big_fraction_to_string(const big_rational& r)
    {
      const auto n{r.Num.truncate_to<wide_uint<K>>()}; // two's complement
      return fraction_to_string(r.Num.negative(), r.Num.negative() ? -n : n, static_cast<wide_uint<K>>(r.Den), 0);
    }
  } // namespace detail

  [[nodiscard]] constexpr std::string to_string(const grid_number& g)
  {
    const detail::big_rational r{g.big()};
    const int                  bits{r.Num.bit_width() > r.Den.bit_width() ? r.Num.bit_width() : r.Den.bit_width()};
    if (bits < 512)
      return detail::big_fraction_to_string<8>(r);
    if (bits < 4096)
      return detail::big_fraction_to_string<64>(r);
    const std::string num{q::to_string(r.Num)};
    return r.is_integer() ? num : num + "/" + q::to_string(r.Den);
  }

  namespace detail
  {
    // The nums whose exact text fits a 48-character buffer and prints from the raw:
    // integer grids, decimal notches (fixed_point_text) and binary notches (binary_point_bits).
    template <num_like B>
    inline constexpr bool buffered_text = []
    {
      if constexpr (wide_valued<B>)
        return false;
      else
        return (integer_lattice<B> && values_fit_int64<B>) || fixed_point_text<B>
            || (binary_point_bits<B> != 0 && fixed_decimals<B> == 0);
    }();
    inline constexpr std::size_t text_buffer = 48;
    // Writes b's text from p (text_buffer characters): its end.
    template <num_like B>
      requires buffered_text<B>
    char* write_text(char* p, B b)
    {
      if constexpr (integer_lattice<B> && values_fit_int64<B>)
        return std::to_chars(p, p + text_buffer, to_value(b)).ptr;
      else
      {
        // A notch 1/K: the integer part, then the fraction's decimals.
        constexpr std::int64_t K  {notch_int64<B>.Q};
        const std::int64_t     num{raw_int64(b) + lower_int64<B> * K};
        const std::uint64_t    a  {num < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(num)
                                 : static_cast<std::uint64_t>(num)};
        if (num < 0)
          *p++ = '-';
        std::uint64_t frac;
        int           digits;
        if constexpr (fixed_point_text<B>)
        {
          // a decimal notch: n decimals of the remainder (K divides 10^n)
          p      = std::to_chars(p, p + u64_digits, a / K).ptr;
          frac   = (a % K) * fixed_point_scale<B>;
          digits = fixed_decimals<B>;
        }
        else
        {
          // a binary notch 1/2^k: f/2^k has k − ctz(f) decimals
          constexpr int k{binary_point_bits<B>};
          p = std::to_chars(p, p + u64_digits, a >> k).ptr;
          const std::uint64_t f{a & static_cast<std::uint64_t>(K - 1)};
          if (f == 0)
            return p;
          const int z{std::countr_zero(f)};
          digits = k - z;
          frac   = (f >> z) * powers_of_5[digits];
        }
        *p++ = '.';
        char        tmp[24];
        char* const end{std::to_chars(tmp, tmp + sizeof tmp, frac).ptr};
        for (auto i = end - tmp; i < digits; ++i)
          *p++ = '0';
        return std::copy(tmp, end, p);
      }
    }
  } // namespace detail

  // A num's exact value: with a decimal notch, every value prints that notch's decimals (19.90, 2.00);
  // otherwise its shortest exact form, a decimal when it has one, else N/D.
  template <num_like B>
  [[nodiscard]] inline std::string to_string(B b)
  {
    constexpr int n{detail::fixed_decimals<B>};
    if constexpr (detail::wide_valued<B> && detail::integer_lattice<B> && !detail::point_storage<B>)
      // integers past 64 bits: the value's digits, no fraction to reduce
      return detail::wide_to_decimal(
        detail::value_in_units<detail::wide_sint<detail::exact_limbs<B>>, grid_number{1}>(b));
    else if constexpr (detail::wide_valued<B>)
      return detail::exact_to_string(detail::exact_of(b), n);
    else if constexpr (detail::buffered_text<B>)
    {
      char buf[detail::text_buffer];
      return std::string(buf, detail::write_text(buf, b));
    }
    else
    {
      const detail::rational r{detail::as_rational(b)};
      return detail::fraction_to_string_u64(r.Den < 0, r.Num, detail::abs_den(r.Den), n);
    }
  }

  template <num_like B>
  [[nodiscard]] inline std::string to_string_debug(B b)
  {
    std::string str;
    str += q::to_string(b);
    str += " {";
    if constexpr (detail::fraction_storage<B>)
      str += detail::exact_to_string(b.raw());
    else
      str += q::to_string(+b.raw());
    str += "[" + std::string(detail::type_name_of<detail::raw_t<B>>);
    constexpr auto slots{grid_of<B>.step_count()};
    str += " Max:" + q::to_string(slots) + "] ";
    str += q::to_string(grid_of<B>);
    str += "}";
    return str;
  }

  inline std::ostream& operator<<(std::ostream& stream, q::detail::rational r)
  {
    stream << q::to_string(r);
    return stream;
  }

  // An error code as its message: "division by zero".
  [[nodiscard]] inline std::string to_string(error e) { return error_message(e); }

  inline std::ostream& operator<<(std::ostream& stream, error e) { return stream << error_message(e); }

  template <num_like B>
  inline std::ostream& operator<<(std::ostream& stream, B b)
  {
    if constexpr (detail::buffered_text<B>) // no string: the stream's width and fill still apply
    {
      char buf[detail::text_buffer];
      stream << std::string_view(buf, detail::write_text(buf, b));
    }
    else
      stream << q::to_string(b);
    return stream;
  }

  // parse<B>(text), parse<B>(text, clamp) and parse_exact<B>(text): the std::string_view forms of the pointer-pair
  // overloads.
  template <num_like B, class... Pol>
    requires detail::optional_flags<Pol...>
  [[nodiscard]] constexpr std::expected<B, error> parse(std::string_view text, Pol&&... pol)
  {
    return parse<B>(text.data(), text.data() + text.size(), pol...);
  }
  template <class B, policy_flag F>
  void parse(std::string_view) = delete (LIBQ_WHY_flag_argument);
  template <num_like B>
  [[nodiscard]] constexpr std::expected<B, error> parse_exact(std::string_view text)
  {
    return parse_exact<B>(text.data(), text.data() + text.size());
  }

  // Reads one whitespace-delimited token and parses it with parse<B>.
  // On an error the stream's failbit is set and `b` is left unchanged.
  template <num_like B>
  inline std::istream& operator>>(std::istream& stream, B& b)
  {
    std::string token;
    if (!(stream >> token))
      return stream;
    if (const auto r = parse<B>(token); r)
      b = *r;
    else
      stream.setstate(std::ios_base::failbit);
    return stream;
  }

} // namespace q

// std::format integration
namespace q::detail
{
  // Shared spec handling: an empty `{}` is left to the derived format() (exact to_string);
  // a non-empty spec is parsed and applied by `Numeric`.
  template <class Inner>
  struct numeric_spec_formatter
  {
    Inner Numeric{};
    bool  HasSpec = false;

    constexpr auto parse(std::format_parse_context& ctx)
    {
      auto it{ctx.begin()};
      if (it != ctx.end() && *it != '}')
      {
        HasSpec = true;
        return Numeric.parse(ctx);
      }
      return it;
    }
  };

  // Keep the first `keep` digits of the magnitude `d` (digits[keep..] and a nonzero tail are what is cut),
  // rounded by `mode` for a value of the given sign.
  // A carry out of the first digit prepends a '1'; returns whether it did.
  inline bool round_digits(std::string& d, std::size_t keep, bool tail, round_mode mode, bool negative)
  {
    const bool more{tail || d.find_first_not_of('0', keep + 1) != std::string::npos};
    const char cut {keep < d.size() ? d[keep] : '0'};
    d.resize(keep);
    // The cut digit and what follows it, against half a unit of the last kept digit.
    const remainder_class r{cut == '0' && !more   ? remainder_class::zero
                            : cut < '5'           ? remainder_class::below_half
                            : cut == '5' && !more ? remainder_class::half
                                                  : remainder_class::above_half};
    if (!rounds_away(mode, negative, r, keep > 0 && (d[keep - 1] - '0') % 2 == 1))
      return false;
    for (std::size_t i = keep; i-- > 0;)
    {
      if (d[i] != '9')
      {
        ++d[i];
        return false;
      }
      d[i] = '0';
    }
    d.insert(d.begin(), '1');
    return true;
  }

  // A std::format spec for exact values: [[fill]align][sign][#][0][width][.precision][type],
  // type one of f F e E g G (or none).
  // The digits come from the exact value, rounded once by the type's rounding mode (display_rounding),
  // so wide and big values print correctly.
  // On integers (Integer) the integer types d b B o x X too, of any size, without a precision;
  // `#` prefixes the base (0b, 0B, 0, 0x, 0X), and `0` pads after the sign and the prefix.
  template <bool Integer = false>
  struct exact_format_spec
  {
    char Fill = ' ', Align = 0, Sign = '-', Type = 0;
    bool Alt = false, Zero = false;
    int  Width = 0, Precision = -1;

    [[nodiscard]] constexpr bool integer_type() const noexcept
    {
      return Type != 0 && std::string_view{"dbBoxX"}.find(Type) != std::string_view::npos;
    }

    constexpr auto parse(std::format_parse_context& ctx)
    {
      auto       it{ctx.begin()};
      const auto end{ctx.end()};
      auto       is_align = [](char c) { return c == '<' || c == '>' || c == '^'; };
      auto       number   = [&](int& v)
      {
        for (v = 0; it != end && *it >= '0' && *it <= '9'; ++it)
          v = v * 10 + (*it - '0');
      };
      if (it != end && it + 1 != end && is_align(it[1]) && *it != '{' && *it != '}')
      {
        Fill  = *it;
        Align = it[1];
        it += 2;
      }
      else if (it != end && is_align(*it))
        Align = *it++;
      if (it != end && (*it == '+' || *it == '-' || *it == ' '))
        Sign = *it++;
      if (it != end && *it == '#')
      {
        Alt = true;
        ++it;
      }
      if (it != end && *it == '0')
      {
        Zero = true;
        ++it;
      }
      number(Width);
      if (it != end && *it == '.')
      {
        ++it;
        if (it == end || *it < '0' || *it > '9')
          throw std::format_error("libq: precision needs digits");
        number(Precision);
      }
      if (it != end && std::string_view{Integer ? "fFeEgGdbBoxX" : "fFeEgG"}.find(*it) != std::string_view::npos)
        Type = *it++;
      if (it != end && *it != '}')
        throw std::format_error("libq: unsupported format spec (use f, e or g with fill, align, sign, #, 0, "
                                "width and precision; d, b, o or x on integers)");
      if (integer_type() && Precision >= 0)
        throw std::format_error("libq: an integer format type takes no precision");
      return it;
    }

    // v's shortest form (to_string) without its sign, which body() reads only without a type or precision
    // (else empty).
    template <class V>
    std::string plain_text(const V& v) const
    {
      if (Type != 0 || Precision >= 0)
        return {};
      std::string s{q::to_string(v)};
      if (!s.empty() && s[0] == '-')
        s.erase(0, 1);
      return s;
    }

    // An exact value's text by the spec, then written with its sign.
    template <std::size_t K, typename Ctx>
    auto write_exact(const wide_rational<K>& f, std::string_view plain, round_mode mode, Ctx& ctx) const
    {
      const bool neg{f.Num.negative()};
      if (integer_type()) // an integer: f.Den is 1
      {
        const int         base{Type == 'd' ? 10 : Type == 'o' ? 8 : (Type | 0x20) == 'b' ? 2 : 16};
        const std::string digits{wide_to_base(wide_uint<K>{abs(f.Num)}, base, Type == 'X')};
        const char*       prefix{!Alt || base == 10 ? ""
                               : base == 8        ? (digits == "0" ? "" : "0")
                               : Type == 'b'      ? "0b"
                               : Type == 'B'      ? "0B"
                               : Type == 'x'      ? "0x"
                                                  : "0X"};
        return write(neg, digits, ctx, prefix);
      }
      return write(neg, body(wide_uint<K>{abs(f.Num)}, wide_uint<K>{f.Den}, plain, neg, mode), ctx);
    }

    // The value's text: `plain` (to_string) for no type and no precision, else the digits the spec asks for.
    template <std::size_t K>
    std::string body(const wide_uint<K>& num,
                     const wide_uint<K>& den,
                     std::string_view    plain,
                     bool                negative,
                     round_mode          mode) const
    {
      if (Type == 0 && Precision < 0)
        return std::string{plain};
      const char t    {Type == 0 ? 'g' : static_cast<char>(Type | 0x20)}; // lower case
      const bool upper{Type == 'F' || Type == 'E' || Type == 'G'};
      int        p    {Precision < 0 ? 6 : Precision};
      if (t == 'f')
        return fixed(num, den, p, negative, mode);
      if (t == 'g')
      {
        p = p == 0 ? 1 : p;
        // The exponent after rounding to p significant digits picks the form.
        int         x{0};
        const auto  e{scientific(num, den, p - 1, x, negative, mode)};
        std::string out;
        if (x < p && x >= -4)
          out = fixed(num, den, p - 1 - x, negative, mode);
        else
          out = e;
        if (!Alt && out.find('.') != std::string::npos)
        {
          const std::size_t ep{out.find('e')};
          std::string       m{out.substr(0, ep)}, tail{ep == std::string::npos ? "" : out.substr(ep)};
          m.erase(m.find_last_not_of('0') + 1);
          if (m.back() == '.')
            m.pop_back();
          out = m + tail;
        }
        return upper ? to_upper(out) : out;
      }
      int               x{0};
      const std::string out{scientific(num, den, p, x, negative, mode)};
      return upper ? to_upper(out) : out;
    }

    // Sign, then fill and alignment (numbers align right; `0` pads after the sign and a base prefix).
    template <typename Ctx>
    auto write(bool negative, std::string text, Ctx& ctx, std::string_view prefix = {}) const
    {
      std::string sign{std::string{negative      ? "-"
                                 : Sign == '+' ? "+"
                                 : Sign == ' ' ? " "
                                               : ""}
                       + std::string{prefix}};
      std::size_t len {sign.size() + text.size()};
      std::size_t pad {static_cast<std::size_t>(Width) > len ? static_cast<std::size_t>(Width) - len : 0};
      std::string out;
      if (Zero && Align == 0)
        out = sign + std::string(pad, '0') + text;
      else if (Align == '<')
        out = sign + text + std::string(pad, Fill);
      else if (Align == '^')
        out = std::string(pad / 2, Fill) + sign + text + std::string(pad - pad / 2, Fill);
      else
        out = std::string(pad, Fill) + sign + text;
      return std::format_to(ctx.out(), "{}", out);
    }

  private:
    static std::string to_upper(std::string s)
    {
      std::ranges::replace(s, 'e', 'E');
      return s;
    }

    template <std::size_t K>
    std::string fixed(const wide_uint<K>& num, const wide_uint<K>& den, int p, bool negative, round_mode mode) const
    {
      decimal_stream<K> ds{num, den};
      const std::string whole{ds.whole()};
      std::string       d{whole + ds.next(p + 1)};
      round_digits(d, whole.size() + static_cast<std::size_t>(p), ds.tail(), mode, negative); // a carry lengthens d
      std::string out{d.substr(0, d.size() - static_cast<std::size_t>(p))};
      if (p > 0 || Alt)
        out += '.';
      return out + d.substr(d.size() - static_cast<std::size_t>(p));
    }

    // d.ddd…e±XX with p decimals; x receives the exponent.
    template <std::size_t K>
    std::string
    scientific(const wide_uint<K>& num, const wide_uint<K>& den, int p, int& x, bool negative, round_mode mode) const
    {
      decimal_stream<K> ds{num, den};
      std::string       d{ds.whole()}; // from the first significant digit on
      x = static_cast<int>(d.size()) - 1;
      if (d == "0" && !num.is_zero())
        for (x = 0; d == "0"; --x) // the first nonzero digit of the fraction
          d = ds.next(1);
      if (static_cast<int>(d.size()) < p + 2)
        d += ds.next(p + 2 - static_cast<int>(d.size()));
      if (round_digits(d, static_cast<std::size_t>(p) + 1, ds.tail(), mode, negative))
      {
        ++x;
        d.pop_back();
      }
      std::string out{d.substr(0, 1)};
      if (p > 0 || Alt)
        out += '.';
      out += d.substr(1);
      const int ax{x < 0 ? -x : x};
      return out + (x < 0 ? "e-" : "e+") + (ax < 10 ? "0" : "") + std::to_string(ax);
    }
  };

  // The rounding a format spec applies to B:
  // B's own mode when its policy names one (as storing at that precision would round; every mode carries snap),
  // else ties to even.
  template <num_like B>
  inline constexpr round_mode display_rounding =
    has_flag(policy_of<B>, snap) ? rounding_of(policy_of<B>) : round_mode::half_even;
} // namespace q::detail

// Empty `{}` prints to_string.
// A notched integer grid within int64 takes the integer specs (std::formatter<std::int64_t>: {:>4}, {:#x});
// every other num takes the exact specs ({:.2f}, {:e}, {:g}, fill / align / sign / width),
// rounded from the exact value by the type's rounding mode (ties to even without one),
// and an integer grid past int64 the integer types too ({:#x}, {:b}, {:o}, {:d}).
template <q::key K>
  requires(q::detail::num_key<K>)
struct std::formatter<q::id<K>>
  : q::detail::numeric_spec_formatter<std::conditional_t<
      q::detail::integer_lattice<q::id<K>> && q::detail::values_fit_int64<q::id<K>>,
      std::formatter<std::int64_t>,
      q::detail::exact_format_spec<q::detail::integer_lattice<q::id<K>>>>>
{
  using B = q::id<K>;
  // Integer formatting only for a notched integer grid:
  // a continuous grid (notch 0) holds fractions even between integer bounds.
  static constexpr bool integer_path = q::detail::integer_lattice<B> && q::detail::values_fit_int64<B>;

  template <typename Ctx>
  auto format(const B& b, Ctx& ctx) const
  {
    namespace d = q::detail;
    if constexpr (integer_path)
      return this->Numeric.format(d::to_value(b), ctx);
    else if (!this->HasSpec)
    {
      // (The text through std::formatter<std::string_view>, which writes it at once; ranges::copy into
      // ctx.out() wrote a character at a time.)
      if constexpr (d::buffered_text<B>)
      {
        char buf[d::text_buffer];
        return std::formatter<std::string_view>{}.format(std::string_view(buf, d::write_text(buf, b)), ctx);
      }
      else
        return std::formatter<std::string_view>{}.format(q::to_string(b), ctx);
    }
    else
      return this->Numeric.write_exact(d::exact_of(b), this->Numeric.plain_text(b), d::display_rounding<B>, ctx);
  }
};

template <>
struct std::formatter<q::detail::rational> : q::detail::numeric_spec_formatter<q::detail::exact_format_spec<>>
{
  template <typename Ctx>
  auto format(const q::detail::rational& r, Ctx& ctx) const
  {
    namespace d = q::detail;
    if (!HasSpec)
      return std::format_to(ctx.out(), "{}", q::to_string(r));
    return Numeric.write_exact(d::exact_of(r), Numeric.plain_text(r), d::round_mode::half_even, ctx);
  }
};

#endif // LIBQ_ID_IO_HPP
