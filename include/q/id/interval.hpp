// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_INTERVAL_HPP
#define LIBQ_ID_INTERVAL_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/rational.hpp>
#include <q/id/detail/grid_rational.hpp>

namespace q
{
  // interval: inclusive Lower and Upper, a structural type, with includes, excludes and overlaps.
  // Its + - * / compute result intervals at compile time.
  // Division by an interval that holds 0 is error::division_by_zero; grid::operator/ then divides by its two halves.
  struct interval
  {
    grid_number Lower;
    grid_number Upper;

    interval()                          = default;
    constexpr interval(const interval&) = default;
    // (On an lvalue only: an assignment to grid::interval() would change nothing.)
    constexpr interval& operator=(const interval&) & = default;

    constexpr interval(grid_number lower, grid_number upper) : Lower{lower}, Upper{upper} {}
    constexpr interval(detail::plain_number auto lower, detail::plain_number auto upper)
      : Lower{lower}, Upper{upper} {}

    template <auto I>
    static constexpr bool validate()
    {
      static_assert(I.Lower <= I.Upper, "interval: Lower must not pass Upper");
      return true;
    }

    [[nodiscard]] constexpr bool     operator==(const interval& rhs) const = default;
    // By name, for grids computed at run time (<q/dynid.hpp>). div's divisor holds no 0.
    static constexpr interval neg(const interval& a) { return {grid_number::neg(a.Upper), grid_number::neg(a.Lower)}; }
    static constexpr interval add(const interval& a, const interval& b)
    {
      return {grid_number::add(a.Lower, b.Lower), grid_number::add(a.Upper, b.Upper)};
    }
    static constexpr interval mul(const interval& a, const interval& b);
    static constexpr interval div(const interval& a, const interval& b);

    [[nodiscard]] consteval interval operator-() const { return neg(*this); }

    // (Without forming Upper − Lower, so no number past 64 bits is made.)
    [[nodiscard]] constexpr bool divides_evenly(const grid_number& notch) const
    {
      return detail::grid_same_lattice(Upper, Lower, notch);
    }
  };

  [[nodiscard]] constexpr bool includes(const interval& iv, const interval& rhs) noexcept
  {
    return iv.Lower <= rhs.Lower && rhs.Upper <= iv.Upper;
  }

  [[nodiscard]] constexpr bool includes(const interval& iv, const detail::rational& r) noexcept
  {
    return iv.Lower <= r && r <= iv.Upper;
  }

  [[nodiscard]] constexpr bool includes(const interval& iv, const grid_number& r) noexcept
  {
    return iv.Lower <= r && r <= iv.Upper;
  }

  // A floating point is compared exactly, against big limits as a transient fraction.
  template <detail::plain_number A>
  [[nodiscard]] constexpr bool includes(const interval& iv, A a) noexcept
  {
    if constexpr (std::floating_point<A>)
    {
      if (!detail::is_finite(static_cast<double>(a)))
        return false;
      if (detail::fits_rational(iv.Lower) && detail::fits_rational(iv.Upper))
      {
        if (detail::past_64_bits(a))
          return false;
        return detail::to_rational(iv.Lower) <= a && a <= detail::to_rational(iv.Upper);
      }
      const auto f{detail::big::fraction_of_float(a)};
      return detail::big::compare(detail::fraction_of(iv.Lower), f) <= 0
          && detail::big::compare(f, detail::fraction_of(iv.Upper)) <= 0;
    }
    else
      return includes(iv, grid_number{a});
  }

  // *Strictly disjoint*: no value in common. `!includes()` is weaker:
  // two overlapping intervals neither include nor exclude.
  [[nodiscard]] constexpr bool excludes(const interval& iv, const interval& rhs) noexcept
  {
    return rhs.Upper < iv.Lower || iv.Upper < rhs.Lower;
  }

  // `includes(rhs, iv)`: rhs may contain iv, with neither endpoint in it.
  [[nodiscard]] constexpr bool overlaps(const interval& iv, const interval& rhs) noexcept
  {
    return includes(rhs, iv) || includes(iv, rhs.Lower) || includes(iv, rhs.Upper);
  }

  // The hull of four corner results: an interval product or quotient.
  namespace detail
  {
    [[nodiscard]] constexpr interval corner_hull(grid_number a, grid_number b, grid_number c, grid_number d) noexcept
    {
      const grid_number lo1{a < b ? a : b}, hi1{a < b ? b : a};
      const grid_number lo2{c < d ? c : d}, hi2{c < d ? d : c};
      return interval{lo1 < lo2 ? lo1 : lo2, hi1 < hi2 ? hi2 : hi1};
    }

    // The smallest interval holding both.
    [[nodiscard]] constexpr interval interval_hull(const interval& a, const interval& b) noexcept
    {
      return interval{a.Lower < b.Lower ? a.Lower : b.Lower, a.Upper < b.Upper ? b.Upper : a.Upper};
    }
  } // namespace detail

  constexpr interval interval::mul(const interval& a, const interval& b)
  {
    return detail::corner_hull(grid_number::mul(a.Lower, b.Lower), grid_number::mul(a.Lower, b.Upper),
                               grid_number::mul(a.Upper, b.Lower), grid_number::mul(a.Upper, b.Upper));
  }
  constexpr interval interval::div(const interval& a, const interval& b)
  {
    return detail::corner_hull(grid_number::div(a.Lower, b.Lower), grid_number::div(a.Lower, b.Upper),
                               grid_number::div(a.Upper, b.Lower), grid_number::div(a.Upper, b.Upper));
  }

  [[nodiscard]] consteval interval operator+(const interval& lhs, const interval& rhs)
  {
    return interval::add(lhs, rhs);
  }

  [[nodiscard]] consteval interval operator-(const interval& lhs, const interval& rhs) { return operator+(lhs, -rhs); }

  [[nodiscard]] consteval interval operator*(const interval& lhs, const interval& rhs)
  {
    return interval::mul(lhs, rhs);
  }

  [[nodiscard]] consteval std::expected<interval, error> operator/(const interval& lhs, const interval& rhs)
  {
    if (includes(rhs, 0))
      return std::unexpected{error::division_by_zero};
    return interval::div(lhs, rhs);
  }

  [[nodiscard]] inline constexpr auto operator<=>(const interval& lhs, const interval& rhs) -> std::partial_ordering
  {
    if (lhs.Upper < rhs.Lower)
      return std::partial_ordering::less;

    if (lhs.Lower > rhs.Upper)
      return std::partial_ordering::greater;

    if (lhs.Lower == rhs.Lower && lhs.Upper == rhs.Upper)
      return std::partial_ordering::equivalent;

    return std::partial_ordering::unordered;
  }

} // namespace q

#endif // LIBQ_ID_INTERVAL_HPP
