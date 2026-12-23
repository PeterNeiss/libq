// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_GENERIC_HPP
#define LIBQ_ID_GENERIC_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/call_policy.hpp>   // error_ref
#include <q/id/detail/introspection.hpp> // grid_of, policy_of, num_like, numeric
#include <q/id/detail/storage.hpp>       // storage concepts, raw/value plumbing

#include <type_traits>

// generic: the type-level layer every other header builds on:
// the public introspection (id/detail/introspection.hpp), the storage shapes (id/detail/storage.hpp),
// and here the num_assignable concept with its diagnostics.
namespace q
{
  namespace detail
  {
    // The two non-trivial clauses of `num_assignable`,
    // named so the concept and its `num_assignable_why` diagnostic share one definition.
    // Concepts (not bools) so `||` short-circuits *instantiation*
    // (e.g. notches_compatible<L,R> is never formed when R isn't num_like).
    template <typename L, typename R, policy_flag P = checked>
    concept assign_intervals_ok =
      (!num_like<R> && !std::integral<R>)
      // wrap/clamp bring any value into range, so a disjoint rhs interval is fine for them
      // (the integral-rhs path already allows it: int's interval is unbounded).
      || has_any_flag(store_flags_of<L, P>, wrap | clamp) || not excludes(interval_of<L>, interval_of<R>);

    template <typename L, typename R, policy_flag P>
    concept assign_notch_ok = !num_like<R> || has_flag(store_flags_of<L, P>, snap) || notches_compatible<L, R>;

    // Every value of R lies on L's lattice (or within L's MaxDenominator),
    // so a store of an R into L never reports rounding_error.
    // A double, a rational or a grid number carries no lattice in its type: never.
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

    // store_proven<L, R, P>: the grids prove that a store of any R into L under P cannot fail at run time:
    // the range and the notch both hold, or P is `unsafe` (the fit is then a precondition).
    // A store that is not proven needs a channel (an error&, an on_error hook, try_make), or a constant.
    template <typename L, typename R, policy_flag P = policy_of<L>>
    concept store_proven =
      !is_checked(store_flags_of<L, P>)
      || (values_in_range<L, R, store_flags_of<L, P>>()
          && (has_flag(store_flags_of<L, P>, snap) || values_on_lattice<L, R>()));

    // A store under a call's one-shot policy Pol runs on L's twin under Pol's flags over L's (override_flags):
    // the same grid, so the raw carries over. It is proven there by the grids, or Pol reports into an error&.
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

  // Compile-time prerequisites for L = R, gating three failure modes at the call site:
  // (1) R is numeric;
  // (2) intervals overlap (typed-interval R only: skipped for float/rational, which have no static interval);
  // (3) integer notch ratio or snap set (else R's notch doesn't divide L's; opt into rounding).
  // Named `num_assignable` to avoid shadowing std::assignable_from.
  template <typename L, typename R, policy_flag P = checked>
  concept num_assignable =
    detail::numeric<R> && detail::assign_intervals_ok<L, R, P> && detail::assign_notch_ok<L, R, P>;

  namespace detail
  {
    // R assigns to L under a call's one-shot policy Pol (store_proven_with's twin).
    template <typename L, typename R, typename Pol>
    concept assignable_with = num_assignable<twin_with<L, Pol>, R, flags_with<L, Pol>>;
  } // namespace detail

  // Diagnostic helper: instantiating `num_assignable_why<L,R,P>` fires a named static_assert per failed clause,
  // with the two grids' intervals and notches.
  // Backs the public `explain_assignable` probe below;
  // num's deleted stores (id/detail/core.hpp) name only the clause,
  // as a deletion's reason is a fixed string.
  namespace detail
  {
    template <typename L, typename R, policy_flag P = checked>
    struct num_assignable_why
    {
      // Collapse each clause to a plain bool *before* the static_assert.
      // Asserting on a concept-id makes GCC dump the whole satisfaction tree
      // ("constraints not satisfied / no operand of the disjunction…") on top of the message;
      // a bool condition prints just the message.
      // Each clause is self-guarding (the inner disjunctions gate `notches_compatible<L,R>` on `num_like<R>`),
      // so evaluating all three unconditionally is safe even when R is not numeric.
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

  // Public manual probe: `static_assert(q::explain_assignable<DstNum, decltype(src)>);`
  // emits the named per-clause reasons with the grids' numbers.
  template <typename Dst, typename Src, policy_flag P = policy_of<Dst>>
  inline constexpr bool explain_assignable = detail::num_assignable_why<Dst, std::remove_cvref_t<Src>, P>::value;
} // namespace q

#endif // LIBQ_ID_GENERIC_HPP
