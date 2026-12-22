// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_NUMERIC_LIMITS_HPP
#define LIBQ_ID_NUMERIC_LIMITS_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/core.hpp>

#include <limits>
#include <string_view> // std::hash (<functional> would cost every program its include)

// numeric_limits and hash: std:: specializations for id<key{G, P}>.
// Part of the umbrella: a TU without them would silently get the primary numeric_limits
// (is_specialized false, max() a zero raw), and an ODR violation beside one that has them.
// numeric_limits reports the *grid* bounds (Lower/Upper), not the raw type's limits.
// std::hash hashes the Raw member (rational raw: Num+Den, boost-style combine).
// (std::common_type lives in arithmetic.hpp, always on.)

template <q::key K>
  requires(q::detail::num_key<K>)
struct std::numeric_limits<q::id<K>>
{
private:
  static constexpr q::grid        G{q::detail::key_grid<K>};
  static constexpr q::policy_flag P{q::detail::key_policy<K>};

public:
  using B = q::id<K>;

  static constexpr bool is_specialized = true;
  static constexpr bool is_signed      = (G.Lower < q::detail::rational{0});
  // Every value is an integer: a non-zero integer notch over an integer Lower.
  static constexpr bool is_integer        = q::detail::integer_lattice<B>;
  static constexpr bool is_exact          = true; // rational + integer raw are both exact
  static constexpr bool is_bounded        = true;
  static constexpr bool is_modulo         = (P & q::wrap) != 0;
  static constexpr bool has_infinity      = false;
  static constexpr bool has_quiet_NaN     = false;
  static constexpr bool has_signaling_NaN = false;
  static constexpr bool traps             = q::detail::is_checked(P);
  static constexpr bool is_iec559         = false;
  static constexpr int  radix             = 2;
  // The mode stores round by (rounding_of, the one precedence every path uses).
  static constexpr std::float_round_style round_style = []
  {
    using enum q::detail::round_mode;
    switch (q::detail::rounding_of(P))
    {
      case floor:
        return std::round_toward_neg_infinity;
      case ceil:
        return std::round_toward_infinity;
      case nearest:
      case half_even:
        return std::round_to_nearest;
      default:
        return std::round_toward_zero;
    }
  }();

  // digits / digits10 from the grid, not its (unspecified) storage:
  // the bits of the narrowest integer that numbers every value, less a sign bit when the grid holds negatives,
  // 8 for {0, 255}, 7 for {-128, 127}, 6 for {0, 100}.
  // A point or a continuous grid has no such count: 0.
  static constexpr int digits = []
  {
    namespace d = ::q::detail;
    if constexpr (G.Notch == 0)
      return 0;
    else
      return d::bit_width_of(G.step_count() + d::grid_int{1}) - 1 - (G.Lower < ::q::grid_number{0} ? 1 : 0);
  }();
  static constexpr int digits10 = digits * 30103 / 100000; // ⌊digits·log10 2⌋

  // (Each a value of B's grid, stored while compiling by B's grid-number constructor, of any size.)
  static constexpr B min() noexcept { return B{G.Lower}; }
  static constexpr B max() noexcept { return B{G.Upper}; }
  static constexpr B lowest() noexcept { return B{G.Lower}; }
  // An exact type has no rounding error: epsilon and round_error are 0, as for the integer types.
  // They exist where 0 is a value of the grid; on any other grid generic code gets a compile error, not a stand-in.
  static constexpr B epsilon() noexcept
    requires(G.representable(::q::grid_number{0}))
  {
    return B{::q::grid_number{0}};
  }
  static constexpr B round_error() noexcept
    requires(G.representable(::q::grid_number{0}))
  {
    return epsilon();
  }
};

template <q::key K>
  requires(q::detail::num_key<K>)
struct std::hash<q::id<K>>
{
  using B = q::id<K>;

  // Boost-style combine of h with v, and with the limbs of a wide integer.
  template <class V>
  static constexpr std::size_t mix(std::size_t h, V v) noexcept
  {
    return h ^ (std::hash<V>{}(v) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
  }
  static constexpr std::size_t combine(std::size_t h, const auto& w) noexcept
  {
    for (std::uint64_t limb : w.Word)
      h = mix(h, limb);
    return h;
  }

  constexpr std::size_t operator()(const B& b) const noexcept
  {
    if constexpr (q::detail::point_storage<B>)
      return 0; // one value: the type
    else if constexpr (q::detail::fraction_storage<B>)
      return combine(combine(0, b.raw().Num), b.raw().Den); // a reduced fraction
    else if constexpr (q::detail::rational_storage<B>)
      return mix(std::hash<std::uint64_t>{}(b.raw().Num), b.raw().Den);
    else if constexpr (q::detail::wide_index_storage<B>)
      return combine(0, b.raw());
    else
      return std::hash<q::detail::raw_t<B>>{}(b.raw());
  }
};

#endif // LIBQ_ID_NUMERIC_LIMITS_HPP
