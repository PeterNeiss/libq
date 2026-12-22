// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_ADDITION_HPP
#define LIBQ_ID_DETAIL_ADDITION_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/op_result.hpp>
#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/grid.hpp>
#include <q/id/detail/call_policy.hpp>

#include <utility>

// addition: add(L, R, policy) -> id<key{G}>, G = grid_of<L> + grid_of<R>.
// The result interval holds every run-time sum,
// and a continuous result's raw is sized from its denominator bound, so a sum never fails.
// The shapes: a continuous result (an exact fraction or a rational raw), a point,
// or integer raws added as counts of a common unit.
namespace q::detail
{
  template <num_like L, num_like R = L>
  struct addition
  {
    static constexpr grid result_grid = grid_of<L> + grid_of<R>;
    static constexpr key result_key{result_grid, result_flags<L, R>}; // the operands' shared policy
    using result = id<result_key>;

    // Total: the policy has nothing to decide.
    template <policy_flag F = none, typename E = empty_ref>
    static constexpr result add(L lhs, R rhs, call_policy<F, E> = {})
    {
      if constexpr (fraction_storage<result>)
        return result::from_raw(fraction_raw_of<raw_t<result>>(exact_of(lhs) + exact_of(rhs)), unsafe);
      else if constexpr (exact_path_fits<exact_op::add, result, L, R>)
        return result::from_raw(rational_of(exact_of(lhs) + exact_of(rhs)), unsafe);
      else if constexpr (rational_storage<result>)
        return result::from_raw(add_unchecked(lhs, rhs), unsafe);
      else if constexpr (point_storage<result>)
        return result::from_raw(raw_t<result>{}, unsafe); // point + point: a point
      else
      {
        // Integer raws (a notched result has no continuous operand):
        // the values are added in a unit dividing both operands' (the result notch gcd(N_L, N_R) on anchored
        // grids), in int64 or by wrapping arithmetic (wide_value.hpp). Exact for every grid, at any width.
        // A sum within 31 bits adds in int32: narrow raws need no widening, and a checked store after it compares
        // in the same register (a product keeps int64, which its multiply prefers).
        static_assert(integer_storage<L> && integer_storage<R>);
        constexpr grid_number U{gcd(unit_of<L>, unit_of<R>)};
        using W = std::conditional_t<(index_work_bits<result, L, U, R, U, U> <= 31), std::int32_t,
                                     index_work_t<result, L, U, R, U, U>>;
        return from_value_in_units<result, U>(value_in_units<W, U>(lhs) + value_in_units<W, U>(rhs));
      }
    }
  };

  // Whether l + r has a result, as a constraint of add, + and +=
  // (so a requires-expression or an `if constexpr` probe gets the answer, not a hard error):
  // a result grid with a bound, its fractions within detail::max_fraction_bits.
  // F, the call's flags, is there for symmetry with div_defined; a sum ignores it.
  template <num_like L, num_like R, policy_flag = none>
  inline constexpr bool add_defined = bounded_grid(grid_of<typename addition<L, R>::result>);

  // The same for l - r, that is l + (−r).
  template <num_like L, num_like R, policy_flag = none>
  inline constexpr bool sub_defined = add_defined<L, decltype(-std::declval<const R&>())>;

  // The operations as function objects: what +, - and the policy handles' += and -= call.
  struct add_op
  {
    template <class L, class R, class P>
    constexpr auto operator()(const L& l, const R& r, P&& p) const
    {
      return addition<L, R>::add(l, r, std::forward<P>(p));
    }
  };
  struct sub_op
  {
    template <class L, class R, class P>
    constexpr auto operator()(const L& l, const R& r, P&& p) const
    {
      return add_op{}(l, -r, std::forward<P>(p));
    }
  };
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_ADDITION_HPP
