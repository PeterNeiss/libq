// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_GENERIC_HPP
#define LIBQ_ID_GENERIC_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/call_policy.hpp>   // error_ref
#include <q/id/detail/introspection.hpp> // grid_of, policy_of, num_like, numeric
#include <q/id/detail/storage.hpp>       // storage concepts, raw/value plumbing

#include <type_traits>

// The type-level layer the other headers build on: the public queries (id/detail/introspection.hpp),
// the storage shapes (id/detail/storage.hpp), and here the num_assignable concept with its diagnostics.
namespace q
{
  namespace detail
  {
    // The two non-trivial clauses of `num_assignable`, shared with its diagnostic. Concepts, not bools,
    // so that `||` stops *instantiation*: notches_compatible<L, R> is never formed when R is no num.
    template <typename L, typename R, policy_flag P = checked>
    concept assign_intervals_ok =
      (!num_like<R> && !std::integral<R>)
      // wrap and clamp bring any value into range, so a disjoint interval is fine for them
      || has_any_flag(store_flags_of<L, P>, wrap | clamp) || not excludes(interval_of<L>, interval_of<R>);

    template <typename L, typename R, policy_flag P>
    concept assign_notch_ok = !num_like<R> || has_flag(store_flags_of<L, P>, snap) || notches_compatible<L, R>;

    // Every value of R lies on L's lattice (or within L's MaxDenominator), so a store never reports rounding_error.
    // The type of a double, a rational or a grid number says nothing about a lattice: false.
    template <typename L, typename R>
    consteval bool values_on_lattice()
    {
      if constexpr (num_like<R>)
      {
        if constexpr (point_grid<R> && notched<L>)
          return point_on_lattice<L, R>; // (the range is values_in_range's question)
        else if constexpr (point_grid<R>)
          return grid_of<L>.MaxDenominator == 0
              || !(grid_numerator(grid_of<L>.MaxDenominator) < grid_denominator(lower_of<R>));
        else if constexpr (notched<L>)
          return notched<R> && notches_compatible<L, R>;
        else if constexpr (grid_of<L>.MaxDenominator == 0)
          return true;
        else if constexpr (!notched<R>) // continuous into continuous: the bounds
          return grid_of<R>.MaxDenominator != 0 && !(grid_of<L>.MaxDenominator < grid_of<R>.MaxDenominator);
        else // a lattice: every value's denominator divides den(Lower)·den(Notch)
          return !(grid_numerator(grid_of<L>.MaxDenominator)
                   < grid_denominator(lower_of<R>) * grid_denominator(notch_of<R>));
      }
      else if constexpr (std::integral<R>)
      {
        if constexpr (notched<L>)
          return grid_divides_evenly(grid_number{1}, notch_of<L>)
              && grid_same_lattice(grid_number{0}, lower_of<L>, notch_of<L>);
        else
          return true;
      }
      else
        return false;
    }

    // Every value of R lies in L's interval, or the flags F clamp or wrap it.
    template <typename L, typename R, policy_flag F>
    consteval bool values_in_range()
    {
      if constexpr (num_like<R> || std::integral<R>)
        return has_any_flag(F, clamp | wrap) || includes(interval_of<L>, interval_of<R>);
      else
        return false; // a double may be NaN; a rational or grid number has no interval in its type
    }

    // store_proven<L, R, P>: the grids prove that a store of any R into L under P cannot fail at run time,
    // or P is `unsafe`. Any other store needs a channel or a constant.
    template <typename L, typename R, policy_flag P = policy_of<L>>
    concept store_proven =
      !is_checked(store_flags_of<L, P>)
      || (values_in_range<L, R, store_flags_of<L, P>>()
          && (has_flag(store_flags_of<L, P>, snap) || values_on_lattice<L, R>()));

    // A store under a call's policy Pol runs on L's twin under Pol's flags over L's (override_flags):
    // the same grid, so the raw carries over. It is proven there, or Pol reports into an error&.
    template <typename L, typename Pol>
    inline constexpr policy_flag flags_with = store_flags_of<L, policy_of<Pol>>;
    template <typename L, typename Pol>
    using twin_with = with_flags_t<L, flags_with<L, Pol>>;
    template <typename L, typename R, typename Pol>
    concept store_proven_with = store_proven<twin_with<L, Pol>, R, flags_with<L, Pol>> || reports_into_error<Pol>;

    // R's notch for a diagnostic (0 for a non-num, which never fails there).
    template <typename R>
    consteval grid_number notch_or_zero()
    {
      if constexpr (num_like<R>)
        return notch_of<R>;
      else
        return grid_number{0};
    }
  } // namespace detail

  // What L = R needs at compile time: R is numeric, the intervals overlap (a float or a rational has none),
  // and the notches fit or the policy rounds. (Named to avoid std::assignable_from.)
  template <typename L, typename R, policy_flag P = checked>
  concept num_assignable =
    detail::numeric<R> && detail::assign_intervals_ok<L, R, P> && detail::assign_notch_ok<L, R, P>;

  namespace detail
  {
    // R assigns to L under a call's one-shot policy Pol (store_proven_with's twin).
    template <typename L, typename R, typename Pol>
    concept assignable_with = num_assignable<twin_with<L, Pol>, R, flags_with<L, Pol>>;
  } // namespace detail

  // Instantiating `num_assignable_why<L, R, P>` fires a static_assert per failed clause, with both grids' numbers. It
  // backs `explain_assignable`; num's deleted stores name only the clause, since a deletion's reason is a fixed string.
  namespace detail
  {
    template <typename L, typename R, policy_flag P = checked>
    struct num_assignable_why
    {
      // Each clause as a plain bool before the static_assert: on a concept GCC would print the whole satisfaction tree
      // on top of the message. Each clause guards itself, so evaluating all three is safe when R is not numeric.
      static constexpr bool is_numeric   = numeric<R>;
      static constexpr bool intervals_ok = detail::assign_intervals_ok<L, R, P>;
      static constexpr bool notch_ok     = detail::assign_notch_ok<L, R, P>;
      static_assert(is_numeric, "num_assignable: rhs is not numeric (must be a num or arithmetic type)");
      static_assert(
        intervals_ok,
        detail::diag_text{} << "num_assignable: rhs interval lies entirely outside lhs interval and the policy "
                               "(not wrap/clamp) cannot bring it into range — assignment can never succeed (lhs ["
                            << interval_of<L>.Lower << ", " << interval_of<L>.Upper << "], rhs ["
                            << interval_of<R>.Lower << ", " << interval_of<R>.Upper << "])");
      static_assert(
        notch_ok,
        detail::diag_text{} << "num_assignable: incompatible notches — use `x.with(round_toward_zero)` or a "
                               "rounding policy to allow rounding (lhs notch "
                            << notch_of<L> << ", rhs notch " << detail::notch_or_zero<R>() << ")");
      static constexpr bool value = num_assignable<L, R, P>;
    };
  } // namespace detail

  // `static_assert(q::explain_assignable<DstNum, decltype(src)>);` prints the reasons with the grids' numbers.
  template <typename Dst, typename Src, policy_flag P = policy_of<Dst>>
  inline constexpr bool explain_assignable = detail::num_assignable_why<Dst, std::remove_cvref_t<Src>, P>::value;
} // namespace q

#endif // LIBQ_ID_GENERIC_HPP
