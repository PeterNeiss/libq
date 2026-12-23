// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_MULTIPLICATION_HPP
#define LIBQ_ID_DETAIL_MULTIPLICATION_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/op_result.hpp>
#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/grid.hpp>
#include <q/id/detail/call_policy.hpp>

// l * r on grid_of<L> * grid_of<R>. Integer raws multiply their value indices (wide_value.hpp),
// in int64 where the grids allow, else by wrapping arithmetic as wide as the result. A point only scales.
namespace q::detail
{
  template <num_like L, num_like R = L>
  struct multiplication
  {
    static constexpr grid result_grid = grid_of<L> * grid_of<R>;
    static constexpr key result_key{result_grid, result_flags<L, R>}; // the operands' shared policy
    using result = id<result_key>;

    // The policy has nothing to decide.
    template <policy_flag F = none, typename E = empty_ref>
    static constexpr result mul(L lhs, R rhs, call_policy<F, E> = {})
    {
      if constexpr (point_scale<R, L, result>) // x * detail::point_v<c>: x's offset (op_result.hpp)
        return scale_by_point<result, R>(lhs);
      else if constexpr (point_scale<L, R, result>)
        return scale_by_point<result, L>(rhs);
      else if constexpr (fraction_storage<result>)
        return result::from_raw(fraction_raw_of<raw_t<result>>(exact_of(lhs) * exact_of(rhs)), unsafe);
      else if constexpr (exact_path_fits<exact_op::mul, result, L, R>)
        return result::from_raw(rational_of(exact_of(lhs) * exact_of(rhs)), unsafe);
      else if constexpr (rational_storage<result>)
        return result::from_raw(mul_unchecked(as_rational(lhs), as_rational(rhs)), unsafe);
      else if constexpr (point_storage<result>) // point × point, or × 0: the grid's one value
        return result::from_raw(raw_t<result>{}, unsafe);
      else
      {
        // Integer raws: the values multiply in their own units (a notch, a value unit, or |c| for a point c),
        // and the product counts the product of the units. Exact for every grid and sign, at any width.
        static_assert(integer_storage<L> && integer_storage<R>);
        constexpr grid_number U{unit_of<L> * unit_of<R>};
        using W = index_work_t<result, L, unit_of<L>, R, unit_of<R>, U>;
        return from_value_in_units<result, U>(value_in_units<W, unit_of<L>>(lhs)
                                              * value_in_units<W, unit_of<R>>(rhs));
      }
    }
  };

  // Whether l * r has a result, as a constraint: a grid with a bound.
  template <num_like L, num_like R, policy_flag = none>
  inline constexpr bool mul_defined = bounded_grid(grid_of<typename multiplication<L, R>::result>);

  // What * and the *= of the policy handles call.
  struct mul_op
  {
    template <class L, class R, class P>
    constexpr auto operator()(const L& l, const R& r, P&& p) const
    {
      return multiplication<L, R>::mul(l, r, std::forward<P>(p));
    }
  };
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_MULTIPLICATION_HPP
