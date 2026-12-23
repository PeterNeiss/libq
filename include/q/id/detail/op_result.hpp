// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_OP_RESULT_HPP
#define LIBQ_ID_DETAIL_OP_RESULT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/generic.hpp>
#include <q/id/grid.hpp>
#include <q/id/policy_flag.hpp>

namespace q::detail
{
  enum class exact_op : unsigned char { add, mul, div };

  // Whether the 64-bit kernels compute L op R into the continuous Result exactly.
  // Its raw holds every value, being sized from the bound; the kernels' intermediates have to fit too:
  //   +  each operand over the common denominator D_L·D_R fits uint64;
  //   ×  nothing more;
  //   ÷  the divisor's numerator fits int64 (1/r moves it to the denominator).
  template <exact_op Op, num_like Result, num_like L, num_like R>
  inline constexpr bool exact_fits = []
  {
    if constexpr (fraction_storage<Result>)
      return true;
    else if constexpr (!rational_storage<Result>)
      return false;
    else
    {
      if constexpr (Op == exact_op::add)
      {
        const grid_int d{den_bound(grid_of<L>) * den_bound(grid_of<R>)};
        return num_bound(interval_of<L>, d).fits_limb() && num_bound(interval_of<R>, d).fits_limb();
      }
      else if constexpr (Op == exact_op::div)
        return num_bound(grid_of<R>) <= std::numeric_limits<std::int64_t>::max();
      else
        return true;
    }
  }();

  // Where they do not fit, the op computes exactly in wide integers and stores that: no check, no expected.
  template <exact_op Op, num_like Result, num_like L, num_like R>
  inline constexpr bool exact_path_fits =
    rational_storage<Result> && (!exact_fits<Op, Result, L, R> || wide_valued<L> || wide_valued<R>);

  // x * c and x / c for a point c != 0: the result's lattice is x's, scaled, so its offset is x's offset,
  // counted from the far end for a negative scale. No multiplication at all.
  template <num_like Point, num_like X, num_like Result>
  inline constexpr bool point_scale =
    point_grid<Point> && lower_of<Point> != 0 && notched<X> && !wide_valued<X> && !wide_valued<Result>;

  template <num_like Result, num_like Point, num_like X>
  constexpr Result scale_by_point(const X& x) noexcept
  {
    static_assert(max_index_of<Result> == max_index_of<X>);
    const std::uint64_t off{raw_offset<X>(x.raw())};
    return Result::from_raw(raw_from_offset<Result>(lower_of<Point> < 0 ? max_index_of<X> - off : off), unsafe);
  }
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_OP_RESULT_HPP
