// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The large tables of the double-double kernels, from the integer path's exact series. They took a program that uses
// atan or asin a second to compile, so math/detail/tables.hpp has them written out: tools/dd_tables.cpp writes that
// header with these functions, and math_engine.test.cpp compares the two.
#ifndef LIBQ_TESTS_DD_TABLES_HPP
#define LIBQ_TESTS_DD_TABLES_HPP

#include <q/id.hpp>
#include <q/math.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <iterator>
#include <numeric>
#include <ranges>
#include <utility>

#ifndef LIBQ_MATH_NO_FP
namespace q::math::detail::dd
{
  // quick_log's entries: R = n/256, with −ln R = ln(256/n) as a multiple of 2^-42 and what is left. The sums of
  // ln(i/(i − 1)) = 2·atanh(1/(2i − 1)) run outward from n = 256, each a short series at scale S + 16.
  template <int S>
  constexpr std::array<quick_log_entry, quick_log_steps> quick_log_table() noexcept
  {
    constexpr int W{S + 16};
    auto          step = [](int i)
    {
      const fixed s{engine::inverse_series<engine::limbs_of<fixed>>(2 * i - 1, +1, S + 16)};
      return s + s;
    };
    constexpr int                    least{180}, most{380};
    std::array<fixed, most - least + 1> ln{}; // ln(n/256)
    for (int n = 257; n <= most; ++n)
      ln[static_cast<std::size_t>(n - least)] = ln[static_cast<std::size_t>(n - 1 - least)] + step(n);
    for (int n = 255; n >= least; --n)
      ln[static_cast<std::size_t>(n - least)] = ln[static_cast<std::size_t>(n + 1 - least)] - step(n + 1);
    std::array<quick_log_entry, quick_log_steps> r{};
    for (int i = 0; i < quick_log_steps; ++i)
    {
      const int   n    {quick_log_reciprocal(i)};
      const fixed value{-ln[static_cast<std::size_t>(n - least)]};
      const fixed unit {fixed{1} << (W - 42)};
      const fixed count{(value + (unit >> 1)) >> (W - 42)};
      const dd    rest {of_fixed(value - count * unit, W)};
      r[static_cast<std::size_t>(i)] = {
        n * 0x1p-8, static_cast<double>(static_cast<std::int64_t>(count)) * 0x1p-42, rest.Hi};
    }
    return r;
  }

  // atan(j/64) at scale S, from the integer atan: one constant expression per entry,
  // so that each has the compiler's whole evaluation budget.
  template <int S, int J>
  inline constexpr fixed atan_entry = static_cast<fixed>(engine::atan_fixed<S>(fixed{J} << (S - 6), 0).Value);

  // The angle of a point (x, y), y ≥ 0, from u = atan of the smaller coordinate over the larger, by octant:
  // u, π/2 − u (y > x ≥ 0), π − u (x < 0), π/2 + u (y > −x > 0); here at u = atan(j/64), j = 0 … 64.
  template <int S>
  constexpr std::array<dd, 4 * 65> angle_table() noexcept
  {
    const fixed half{static_cast<fixed>(engine::pi_q<S - 1>)}, pi{static_cast<fixed>(engine::pi_q<S>)};
    return [&]<int... J>(std::integer_sequence<int, J...>)
    {
      return std::array<dd, 4 * 65>{of_fixed(atan_entry<S, J>, S)..., of_fixed(half - atan_entry<S, J>, S)...,
                                    of_fixed(pi - atan_entry<S, J>, S)..., of_fixed(half + atan_entry<S, J>, S)...};
    }(std::make_integer_sequence<int, 65>{});
  }

  // atan c at scale S: 0; then sums of atan c' − atan c = atan((c' − c)/(1 + c·c')), outward from atan 1 = π/4, whose
  // neighbours are 65/64 and 127/128; each a short series at scale S + 16 (a unit lost per term).
  // c = a·2^e, a = 65 + 2m, e = o − 13 for the m-th 32nd of the octave o; 128 = 128·2^0 is the last.
  template <int S>
  constexpr std::array<quick_atan_entry, quick_atan_steps + 2> quick_atan_table() noexcept
  {
    constexpr int W{S + 16};
    auto at = [](int i) // the i-th point, 1/2^13 as its unit
    {
      return i == quick_atan_steps + 1 ? std::int64_t{128} << 13
                                       : std::int64_t{65 + 2 * ((i - 1) % 32)} << ((i - 1) / 32);
    };
    // atan((d − c)/(1 + c·d)) of two points c < d in units of 2^-13
    auto between = [](std::int64_t c, std::int64_t d)
    {
      const std::uint64_t q{(std::uint64_t{1} << 26) + static_cast<std::uint64_t>(c * d)};
      const fixed         t{engine::div_small(fixed{d - c} << (S + 16 + 13), q)};
      const fixed         z{(t * t) >> (S + 16)};
      fixed               sum{t}, p{t};
      for (std::uint64_t k = 3; !p.is_zero(); k += 2)
      {
        p = (p * z) >> (S + 16);
        const fixed term{engine::div_small(p, k)};
        sum = (k & 2) != 0 ? sum - term : sum + term;
      }
      return sum;
    };
    std::array<quick_atan_entry, quick_atan_steps + 2> r{};
    const auto put = [&](int i, const fixed& v)
    {
      const dd h{of_fixed(v, W)};
      r[static_cast<std::size_t>(i)] = {quick_atan_point_of(i), h.Hi, h.Lo};
    };
    const fixed one{static_cast<fixed>(engine::pi_q<S + 14>)}; // π/4 at scale S + 16
    constexpr int past{7 * 32 + 1};                            // the first point above 1
    fixed         v{one};
    std::int64_t  c{1 << 13};
    for (int i = past; i < quick_atan_steps + 2; ++i)
    {
      v = v + between(c, at(i));
      c = at(i);
      put(i, v);
    }
    v = one;
    c = 1 << 13;
    for (int i = past - 1; i > 0; --i)
    {
      v = v - between(at(i), c);
      c = at(i);
      put(i, v);
    }
    return r;
  }

  // ln(j/128), j = 96 … 192: sums of ln(i/(i − 1)) = 2·atanh(1/(2i − 1)) outward from j = 128,
  // each a short series at scale S + 16 (a unit lost per term).
  template <int S>
  constexpr std::array<dd, 97> log_table() noexcept
  {
    constexpr int W{S + 16};
    auto          step = [](int i)
    {
      const fixed s{engine::inverse_series<engine::limbs_of<fixed>>(2 * i - 1, +1, S + 16)}; // (Clang: no W here)
      return s + s;
    };
    const auto         to_dd = [](const fixed& s) { return of_fixed(s, W); };
    std::array<dd, 97> r{}; // r[32] = ln 1 = 0
    // Upward: r[j − 96] = Σ step(i), i = 129 … j.
    std::array<fixed, 64> up;
    std::ranges::transform(std::views::iota(129, 193), up.begin(), step);
    std::inclusive_scan(up.begin(), up.end(), up.begin());
    std::ranges::transform(up, r.begin() + 33, to_dd);
    // Downward: r[j − 96] = −Σ step(i), i = j + 1 … 128, j = 127 … 96.
    std::array<fixed, 32> down;
    std::ranges::transform(
      std::views::iota(97, 129) | std::views::reverse, down.begin(), [&](int i) { return -step(i); });
    std::inclusive_scan(down.begin(), down.end(), down.begin());
    std::ranges::transform(down, std::make_reverse_iterator(r.begin() + 32), to_dd);
    return r;
  }

  template <int S>
  constexpr std::array<dd, 128> cbrt_table() noexcept
  {
    std::array<dd, 128> t{};
    for (int i = 0; i < 128; ++i)
      t[static_cast<std::size_t>(i)] = cbrt_of<S>(1 << 11, cbrt_num(i));
    return t;
  }
} // namespace q::math::detail::dd
#endif // LIBQ_MATH_NO_FP

#endif // LIBQ_TESTS_DD_TABLES_HPP
