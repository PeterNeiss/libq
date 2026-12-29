// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_CURSOR_HPP
#define LIBQ_ID_CURSOR_HPP

#include <q/id/detail/config.hpp>

#include <q/id/compare.hpp>

namespace q
{
  // cursor<T, Step>: a num on {{Lower, Upper + Step}, Step} of T, which steps from Lower through Upper to one step past
  // it, the end. It keeps T's policy, starts at Lower, and carries cursor_marker, which gives it `end(t)`.
  // Step is a number, T's notch by default: a positive whole number of notches that divides T's range,
  // so that every value but the end is a value of T. T may be a quantity or a point; Step is then a number in T's unit.
  //   for (cursor<time_t, per<4>> t; t != end(t); ++t) …
  namespace detail
  {
    template <num_like T>
    consteval grid cursor_grid(const auto& step)
    {
      const grid_number s{grid{step}.Lower};
      if (!(s > 0))
        constexpr_error<"cursor<T, Step>: the step must be positive - a cursor steps forward, one past the end">();
      if (notch_of<T> == 0)
        constexpr_error<"cursor<T, Step>: T has no notch - a continuous grid has no lattice to step on">();
      if (!interval_of<T>.divides_evenly(s))
        constexpr_error<"cursor<T, Step>: the step must divide the range of T evenly">();
      if (!grid_divides_evenly(s, notch_of<T>))
        constexpr_error<"cursor<T, Step>: the step must be a whole number of notches of T">();
      return grid{interval{lower_of<T>, upper_of<T> + s}, s};
    }
  } // namespace detail

  template <detail::carries_number T, auto Step = notch_of<detail::carried_number_t<T>>>
  using cursor = detail::on_number_t<T, id<key{detail::cursor_grid<detail::carried_number_t<T>>(Step),
                                                 policy_of<detail::carried_number_t<T>> | detail::cursor_marker}>>;

  // end(t): one step past T's Upper. Only a cursor has one: on any other num Upper is a value.
  template <detail::carries_number B>
    requires(has_flag(policy_of<detail::carried_number_t<B>>, detail::cursor_marker))
  [[nodiscard]] constexpr auto end(const B&) noexcept
  {
    constexpr auto top{detail::point_v<upper_of<detail::carried_number_t<B>>>};
    return detail::carrier<B>::make(top);
  }
} // namespace q

#endif // LIBQ_ID_CURSOR_HPP
