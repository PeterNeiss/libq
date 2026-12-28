// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_GRID_RATIONAL_HPP
#define LIBQ_ID_DETAIL_GRID_RATIONAL_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/rational.hpp>
#include <q/id/detail/number_text.hpp> // the literal grammar (_g)
#include <q/id/detail/big_rational.hpp>

#include <utility> // std::unreachable

// The numbers of a grid, of any size: inline while they fit the 64-bit rational, else an interned big_rational.
//   grid_number                             a limit or a notch
//   grid_int                                an exact integer: step counts, value indices
//   grid_numerator(r), grid_denominator(r)  the signed numerator and the positive denominator as grid_int
//   grid_divides_evenly(a, n)               a / n is an integer (true for n == 0)
//   grid_same_lattice(a, b, n)              (a − b) / n is an integer (true for n == 0)
//   fits_rational(r), to_rational(r)        for the 64-bit fast paths
namespace q::detail
{
  // grid_same_lattice for 64-bit rationals. A difference past their range is tested in four limbs:
  // (a − b)/n = (a_n·b_d − b_n·a_d)·n_d / (a_d·b_d·n_n).
  constexpr bool same_lattice64(const rational& a, const rational& b, const rational& n)
  {
    if (n == 0)
      return true;
    if (const auto d = try_sub(a, b)) [[likely]]
      return divides_evenly(*d, n);
    using W = wide_sint<4>;
    auto num_of = [](const rational& r) { return signed_numerator<W>(r); };
    auto den_of = [](const rational& r) { return W{abs_den(r.Den)}; };
    const W num{(num_of(a) * den_of(b) - num_of(b) * den_of(a)) * den_of(n)};
    const W den{den_of(a) * den_of(b) * num_of(n)};
    return num % den == W{0};
  }

  using grid_int = big_int;
} // namespace q::detail

namespace q
{
  // grid_number: an exact rational of any size, a structural type. It is the type of a grid's limits, notch and bound,
  // of _g and of lower_of, upper_of and notch_of.
  // A value that fits the 64-bit rational is held inline, as detail::rational holds it, so a grid's type reads short:
  // grid_number{1, 100, 0} is 1/100. Zero is all zero bits, which a mangled name leaves out.
  // A larger value is an interned big_rational, marked by Den == 0 and Num == 1. (The mark is tested, not the pointer:
  // under -fsanitize=null GCC cannot compare an interned pointer with nullptr in a constant expression.)
  // One form per value, so equal values are the same template argument.
  struct grid_number
  {
    std::uint64_t               Num{0};
    std::int64_t                Den{0};
    const detail::big_rational* Big{nullptr};

    // v < 0, without the comparison for an unsigned T (GCC warns about it for a bool).
    template <std::integral T>
    static constexpr bool negative(T v) noexcept
    {
      if constexpr (std::is_signed_v<T>)
        return v < 0;
      else
        return false;
    }

    constexpr grid_number() = default;
    template <std::integral T>
      requires(std::numeric_limits<T>::digits <= 64)
    constexpr grid_number(T v) noexcept
      : Num{negative(v) ? std::uint64_t{0} - static_cast<std::uint64_t>(v) : static_cast<std::uint64_t>(v)},
        Den{v == 0 ? 0 : negative(v) ? -1 : 1} {}
    template <std::integral T>
      requires(std::numeric_limits<T>::digits > 64)
    constexpr grid_number(T v) : grid_number(detail::big_rational{v}) {}
    constexpr grid_number(detail::big_int n, detail::big_int d = detail::big_int{1})
      : grid_number(detail::big_rational{n, d}) {}
    // A 64-bit rational, in lowest terms whether or not it was.
    constexpr grid_number(const detail::rational& r)
      : grid_number(detail::big_rational{detail::big_int::of_limb(r.Num, r.Den < 0),
                                         detail::big_int{detail::abs_den(r.Den)}}) {}
    template <detail::rational_convertible T>
    constexpr grid_number(const T& v) : grid_number(detail::rational(v)) {}
    constexpr grid_number(std::floating_point auto d) : grid_number(detail::big_rational{d}) {} // exact
    constexpr grid_number(const detail::big_rational& b)
    {
      if (b.fits_rational())
      {
        if (b.Num.Small == 0)
          return; // zero: all zero bits
        Num = b.Num.Small;
        const std::int64_t d{static_cast<std::int64_t>(b.Den.Small)};
        // A denominator is positive: the optimizer then knows that Den != 0, so big() never reads Big here.
        [[assume(d > 0)]];
        Den = b.Num.negative() ? -d : d;
        return;
      }
      if consteval
      {
        Num = 1;
        Den = 0;
        Big = std::define_static_object(b);
      }
      else
      {
#if __STDC_HOSTED__
        if (const detail::big_rational* const held{detail::run_time_numbers::hold(&b, 1)}; held != nullptr)
        {
          Num = 1;
          Big = held;
          return;
        }
#endif
        detail::fail_hard<"grid number past 64 bits at run time">(error::overflow);
      }
    }

    // The value as a big_rational, in lowest terms.
    [[nodiscard]] constexpr detail::big_rational big() const
    {
      if (Den == 0)
      {
        if (Num == 0)
          return detail::big_rational{};
        // At run time only a constant's big value is copied, so Big is set.
        // (The optimizer would warn of its dereference.)
        if !consteval
        {
          if (Big == nullptr)
            std::unreachable();
        }
        return *Big;
      }
      detail::big_rational r;
      r.Num = detail::big_int::of_limb(Num, Den < 0);
      r.Den = detail::big_int{detail::abs_den(Den)};
      return r;
    }
    // The numerator (signed) and the denominator (> 0), in lowest terms.
    [[nodiscard]] constexpr detail::big_int numerator() const { return big().Num; }
    [[nodiscard]] constexpr detail::big_int denominator() const { return big().Den; }

    [[nodiscard]] constexpr bool fits_rational() const noexcept { return Den != 0 || Num == 0; }
    [[nodiscard]] constexpr bool negative() const noexcept
    {
      return Den != 0 ? Den < 0 : Num != 0 && Big->Num.negative();
    }
    [[nodiscard]] constexpr bool is_zero() const noexcept { return Den == 0 && Num == 0; }
    [[nodiscard]] constexpr bool is_integer() const noexcept
    {
      return Den != 0 ? (Den == 1 || Den == -1) : Num == 0 || Big->is_integer();
    }

    // A reduced 64-bit rational as it is held: inline, zero as all zero bits.
    static constexpr grid_number of_reduced(const detail::rational& r) noexcept
    {
      grid_number g;
      if (r.Num != 0)
      {
        g.Num = r.Num;
        g.Den = r.Den;
      }
      return g;
    }

    // The 64-bit rational of a value that fits (fits_rational()).
    [[nodiscard]] constexpr detail::rational small() const noexcept
    {
      return Den != 0 ? detail::rational_from_parts(Num, Den) : detail::rational{};
    }

    // Implicit, so that the 64-bit paths work on a small grid.
    // A value past 64 bits fails the build when such a path meets it.
    constexpr operator detail::rational() const
    {
      if (Den == 0)
      {
        if (Num == 0)
          return detail::rational{};
        detail::fail_hard<"grid number past 64 bits on a path that needs a 64-bit rational">(error::overflow);
      }
      return detail::rational_from_parts(Num, Den);
    }
    constexpr explicit operator double() const { return static_cast<double>(big()); }
    constexpr explicit operator float() const { return static_cast<float>(big()); }

    // By content, never by address.
    friend constexpr bool operator==(const grid_number& a, const grid_number& b)
    {
      if (a.Den != b.Den || a.Num != b.Num)
        return false;
      return a.Den != 0 || a.Num == 0 || *a.Big == *b.Big;
    }
    friend constexpr std::strong_ordering operator<=>(const grid_number& a, const grid_number& b)
    {
      if (a.fits_rational() && b.fits_rational())
        return a.small() <=> b.small();
      return a.big() <=> b.big();
    }

    // By name, for run-time paths on 64-bit values.
    static constexpr grid_number neg(const grid_number& a)
    {
      if (a.Den == 0)
        return a.Num == 0 ? a : grid_number{detail::big_rational::neg(*a.Big)};
      grid_number r{a};
      r.Den = -r.Den;
      return r;
    }
    // Two values that fit take the 64-bit checked ops, which reduce; anything else the big ones,
    // which are slow even for small values.
    static constexpr grid_number add(const grid_number& a, const grid_number& b)
    {
      if (a.fits_rational() && b.fits_rational())
        if (const auto r{detail::try_add(a.small(), b.small())})
          return of_reduced(*r);
      return detail::big_rational::add(a.big(), b.big());
    }
    static constexpr grid_number sub(const grid_number& a, const grid_number& b)
    {
      if (a.fits_rational() && b.fits_rational())
        if (const auto r{detail::try_sub(a.small(), b.small())})
          return of_reduced(*r);
      return detail::big_rational::sub(a.big(), b.big());
    }
    static constexpr grid_number mul(const grid_number& a, const grid_number& b)
    {
      if (a.fits_rational() && b.fits_rational())
        if (const auto r{detail::try_mul(a.small(), b.small())})
          return of_reduced(*r);
      return detail::big_rational::mul(a.big(), b.big());
    }
    // Pre: b ≠ 0.
    static constexpr grid_number div(const grid_number& a, const grid_number& b)
    {
      if (a.fits_rational() && b.fits_rational())
        if (const auto r{detail::try_div(a.small(), b.small())})
          return of_reduced(*r);
      return detail::big_rational::div(a.big(), b.big());
    }

    // Found by argument-dependent lookup.
    friend constexpr grid_number abs(grid_number a)
    {
      if (a.Den == 0)
        return a.Num == 0 ? a : grid_number{detail::abs(*a.Big)};
      if (a.Den < 0)
        a.Den = -a.Den;
      return a;
    }
    // The gcd of two fractions: the gcd of the numerators over the lcm of the denominators.
    friend constexpr grid_number gcd(const grid_number& a, const grid_number& b)
    {
      if (a.fits_rational() && b.fits_rational())
        if (const auto r{detail::gcd(a.small(), b.small())})
          return of_reduced(*r);
      return detail::gcd(a.big(), b.big());
    }

    friend consteval grid_number operator-(const grid_number& a) { return neg(a); }
    friend consteval grid_number operator+(const grid_number& a, const grid_number& b) { return add(a, b); }
    friend consteval grid_number operator-(const grid_number& a, const grid_number& b) { return sub(a, b); }
    friend consteval grid_number operator*(const grid_number& a, const grid_number& b) { return mul(a, b); }
    friend consteval grid_number operator/(const grid_number& a, const grid_number& b) { return div(a, b); }

    // Exact overloads for an integer or the 64-bit rational, which convert to both grid_number and rational.
    // (A comparison with a rational needs no reduced form, so a run-time range check forms no big value.)
    template <detail::big_operand T>
    friend constexpr std::strong_ordering operator<=>(const grid_number& a, const T& b)
    {
      if constexpr (std::same_as<T, detail::rational>)
      {
        if (a.fits_rational())
          return a.small() <=> b;
        return *a.Big <=> detail::big_rational{b};
      }
      else
        return a <=> grid_number{b};
    }
    template <detail::big_operand T>
    friend constexpr bool operator==(const grid_number& a, const T& b)
    {
      return (a <=> b) == 0;
    }
    LIBQ_MIXED_ARITH(grid_number, +)
    LIBQ_MIXED_ARITH(grid_number, -)
    LIBQ_MIXED_ARITH(grid_number, *)
    LIBQ_MIXED_ARITH(grid_number, /)
#undef LIBQ_MIXED_ARITH
  };
} // namespace q

namespace q::detail
{
  // As a transient fraction, for tests that run at run time too.
  constexpr big::fraction fraction_of(const grid_number& r) { return fraction_of(r.big()); }

  constexpr grid_int grid_numerator(const grid_number& r) { return r.numerator(); }
  constexpr grid_int grid_denominator(const grid_number& r) { return r.denominator(); }

  // (a − b) / n is an integer: b and a share n's lattice. No big value is formed, so it runs at run time too.
  constexpr bool grid_same_lattice(const grid_number& a, const grid_number& b, const grid_number& n)
  {
    if (n == 0)
      return true;
    if (a.fits_rational() && b.fits_rational() && n.fits_rational())
      return same_lattice64(a, b, n);
    return big::same_lattice(fraction_of(a), fraction_of(b), fraction_of(n));
  }

  // (Everything divides 0 evenly.)
  constexpr bool grid_divides_evenly(const grid_number& a, const grid_number& n)
  {
    return grid_same_lattice(a, grid_number{0}, n);
  }

  constexpr bool fits_rational(const grid_number& r) { return r.fits_rational(); }
  constexpr rational to_rational(const grid_number& r) { return r; }

  constexpr grid_int grid_numerator(const rational& r) noexcept
  {
    const grid_int n{r.Num};
    return r.Den < 0 ? big_int::neg(n) : n;
  }
  constexpr grid_int grid_denominator(const rational& r) noexcept { return grid_int{abs_den(r.Den)}; }

  // The value bits a signed integer needs to hold every value in [lo, hi].
  constexpr int signed_value_bits(const grid_int& lo, const grid_int& hi) noexcept
  {
    auto mag = [](const grid_int& v)
    {
      return bit_width_of(v.negative() ? big_int::neg(big_int::add(v, grid_int{1})) : v);
    };
    const int a{mag(lo)}, b{mag(hi)};
    return a > b ? a : b;
  }

  // r rounded to an integer by M (half away from zero for nearest).
  template <round_mode M>
  constexpr grid_number grid_round(const grid_number& r)
  {
    const grid_int n  {grid_numerator(r)}, d{grid_denominator(r)};
    grid_int       q  {n / d};
    const grid_int rem{n - q * d};
    const bool     neg{n.negative()};
    const bool     odd{!(q / grid_int{2} * grid_int{2} == q)};
    if (rounds_away(M, neg, classify_remainder(M, neg ? -rem : rem, d), odd))
      q = neg ? q - grid_int{1} : q + grid_int{1};
    return grid_number{q};
  }

  // An unsigned number in [first, last) in the whole literal grammar, exactly and of any size: the scan's failure,
  // else none and the value in out. The _g and _q literals and an id's text (id/detail/id_text.hpp) read numbers here.
  constexpr parse_fail scan_exact(const char* first, const char* last, grid_number& out, int max_exp = 10000)
  {
    // The value is m·B^e (B the radix), times 2^±n or 10^±n. Zero digits are held back and multiplied in only before
    // a later nonzero digit, so trailing zeros never grow m, a transient magnitude interned once at the end.
    big::mag m;
    int      e{0}, zeros{0};
    const scanned_number sc{scan_number(
      first, last,
      [&](int d, bool in_frac, int b)
      {
        if (d == 0)
          ++zeros;
        else
        {
          for (; zeros > 0; --zeros)
            big::mul_add(m, static_cast<std::uint64_t>(b), 0);
          big::mul_add(m, static_cast<std::uint64_t>(b), static_cast<std::uint64_t>(d));
        }
        e -= in_frac;
        return true;
      })};
    if (sc.Fail != parse_fail::none)
      return sc.Fail;
    if (sc.Exp > max_exp)
      return parse_fail::e_exponent_numerator_overflow;
    if (m.empty())
    {
      out = grid_number{0};
      return parse_fail::none;
    }
    grid_int num{grid_int::from_mag(std::move(m), false)}, den{1};
    const auto power = [](grid_int x, unsigned n) // x^n
    {
      grid_int r{1};
      for (; n != 0; n >>= 1)
      {
        if (n & 1u)
          r = grid_int::mul(r, x);
        if (n > 1)
          x = grid_int::mul(x, x);
      }
      return r;
    };
    const auto scale = [&](int x, int k) // ·x^k
    {
      grid_int& side{k < 0 ? den : num};
      side = grid_int::mul(side, power(grid_int{x}, static_cast<unsigned>(k < 0 ? -k : k)));
    };
    scale(sc.Base, e + zeros);
    if (sc.HasP || sc.HasE)
      scale(sc.HasP ? 2 : 10, sc.ExpNeg ? -sc.Exp : sc.Exp);
    out = grid_number{num, den};
    return parse_fail::none;
  }

  // The _g literal, and _q, its point.
  template <char... Chars>
  consteval grid_number parse_grid_literal()
  {
    if constexpr (octal_literal<Chars...>())
      constexpr_error<"_g/_q literal: a leading 0 makes an octal literal; write the number without it">();
    constexpr char text[] = {Chars...};
    grid_number    out;
    const parse_fail f{scan_exact(text, text + sizeof(text), out)};
    if (f == parse_fail::empty)
      constexpr_error<"_g/_q literal: expected digits">();
    if (f == parse_fail::e_exponent_numerator_overflow)
      constexpr_error<"_g/_q literal: exponent too large">();
    if (f != parse_fail::none)
      constexpr_error<"_g/_q literal: digits, a point and an exponent only">();
    return out;
  }

  // The checked builder of per<D>, so that a static_assert fires at the user's spelling.
  // D is an integer of at least 1, of any size.
  template <auto D>
  consteval auto make_per()
  {
    if constexpr (std::integral<decltype(D)>)
    {
      static_assert(D >= 1, "per<D> is the positive step 1/D; a continuous grid is spelled 0");
      if constexpr (std::in_range<std::int64_t>(D))
        return rational{std::int64_t{1}, static_cast<std::int64_t>(D)};
      else
        return grid_number{1} / grid_number{D};
    }
    else
    {
      static_assert(std::same_as<decltype(D), grid_number>, "per<D>: D is an integer");
      static_assert(D >= 1 && grid_denominator(D) == grid_int{1},
                    "per<D> is the positive step 1/D for an integer D; a continuous grid is spelled 0");
      if constexpr (fits_rational(grid_number{1} / D))
        return to_rational(grid_number{1} / D);
      else
        return grid_number{1} / D;
    }
  }
} // namespace q::detail

namespace q
{
  // per<D> is the step 1/D: per<256>, per<0x1p70_g>. Any other ratio is a point, "360/4096"_q,
  // and an integer step a plain integer.
  template <auto D>
  inline constexpr auto per = detail::make_per<D>();

  // A grid number of any size: 1267650600228229401496703205376_g, 1e-30_g, 0x1p-100_g.
  inline namespace literals
  {
    template <char... Chars>
    consteval grid_number operator""_g()
    {
      return detail::parse_grid_literal<Chars...>();
    }
  } // namespace literals
} // namespace q

#endif // LIBQ_ID_DETAIL_GRID_RATIONAL_HPP
