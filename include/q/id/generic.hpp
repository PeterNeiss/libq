// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_GENERIC_HPP
#define LIBQ_ID_GENERIC_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/call_policy.hpp>   // error_ref
#include <q/id/detail/introspection.hpp> // grid_of, policy_of, num_like, numeric
#include <q/id/detail/storage.hpp>       // storage concepts, raw/value plumbing

#include <type_traits>
#include <utility>

// The type-level layer the other headers build on: the public queries (id/detail/introspection.hpp),
// the storage shapes (id/detail/storage.hpp), and here the num_assignable concept with its diagnostics.
namespace q
{
  namespace detail
  {
    // v rounded onto L's lattice as a store rounds it, limits aside.
    template <typename L, round_mode M>
    consteval grid_number round_onto_lattice(const grid_number& v)
    {
      const grid_number t{(v - lower_of<L>) / notch_of<L>};
      const grid_int    q{floor_quotient(t, grid_number{1})}, d{grid_denominator(t)}, r{grid_numerator(t) - q * d};
      const grid_int    index{q + lower_index_wide<L>};
      const bool        odd{index % grid_int{2} != grid_int{0}};
      const bool        up{rounds_up(M, v < 0, classify_remainder(M, r, d), odd)};
      return lower_of<L> + grid_number{up ? q + grid_int{1} : q} * notch_of<L>;
    }

    // Where the values of R (a num or an integer type) lie once a store into L under the flags F has rounded them.
    // Rounding keeps their order, so the ends decide. Toward zero onto a lattice without 0 does not keep it: values
    // of either sign swap the two points around 0, so those count too.
    template <typename L, typename R, policy_flag F>
    inline constexpr interval stored_interval = []
    {
      if constexpr (has_flag(F, snap) && notched<L>)
      {
        const interval    iv{interval_of<R>};
        const grid_number lo{round_onto_lattice<L, rounding_of(F)>(iv.Lower)};
        const grid_number hi{round_onto_lattice<L, rounding_of(F)>(iv.Upper)};
        if (rounding_of(F) != round_mode::trunc || anchored<L> || !(iv.Lower < 0) || iv.Upper < 0)
          return interval{lo, hi};
        const interval around{round_onto_lattice<L, round_mode::floor>(0), round_onto_lattice<L, round_mode::ceil>(0)};
        return interval_hull(interval_hull(interval{lo, lo}, interval{hi, hi}), around);
      }
      else
        return interval_of<R>;
    }();
    // (R's own interval first: it settles most stores without that arithmetic.)
    template <typename L, typename R, policy_flag F>
    concept values_within =
      includes(interval_of<L>, interval_of<R>) || includes(interval_of<L>, stored_interval<L, R, F>);
    template <typename L, typename R, policy_flag F>
    concept values_meet =
      !excludes(interval_of<L>, interval_of<R>) || !excludes(interval_of<L>, stored_interval<L, R, F>);

    // The two non-trivial clauses of `num_assignable`, shared with its diagnostic. Concepts, not bools,
    // so that `||` stops *instantiation*: notches_compatible<L, R> is never formed when R is no num.
    template <typename L, typename R, policy_flag P = checked>
    concept assign_intervals_ok =
      (!num_like<R> && !std::integral<R>)
      // wrap and clamp bring any value into range, so a disjoint interval is fine for them
      || has_any_flag(store_flags_of<L, P>, wrap | clamp) || values_meet<L, R, store_flags_of<L, P>>;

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

    // Every value of R lies in L's interval once F has rounded it, or F clamps or wraps it.
    template <typename L, typename R, policy_flag F>
    consteval bool values_in_range()
    {
      if constexpr (num_like<R> || std::integral<R>)
        return has_any_flag(F, clamp | wrap) || values_within<L, R, F>;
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
    // The inverse of a modulo m (a, m > 0, coprime), in [0, m).
    consteval grid_int modular_inverse(const grid_int& a, const grid_int& m)
    {
      grid_int r0{m}, r1{a % m}, t0{0}, t1{1};
      while (!r1.is_zero())
      {
        const grid_int q{r0 / r1};
        r0 = std::exchange(r1, r0 - q * r1);
        t0 = std::exchange(t1, t0 - q * t1);
      }
      return t0.negative() ? t0 + m : t0;
    }

    // The lattices a + i·n and b + j·m meet in [lo, hi], lo on or above a.
    // With g = gcd(n, m), i solves i·(n/g) ≡ (b − a)/g modulo m/g, and the common values lie lcm(n, m) apart.
    consteval bool lattices_meet(const grid_number& a, const grid_number& n, const grid_number& b, const grid_number& m,
                                 const grid_number& lo, const grid_number& hi)
    {
      const grid_number g{gcd(n, m)};
      if (hi < lo || !grid_same_lattice(b, a, g))
        return false;
      const grid_int    period{grid_numerator(m / g)};
      const grid_int    offset{(grid_numerator((b - a) / g) % period + period) % period};
      const grid_int    i{offset * modular_inverse(grid_numerator(n / g), period) % period};
      const grid_number first{a + grid_number{i} * n}, step{grid_number{period} * n};
      const grid_number below{grid_number{floor_quotient(hi - first, step)} * step + first}; // the last one up to hi
      return !(below < lo);
    }

    // may_store<L, R, P>: some value of R can be stored into L under P, so a store that reports is worth compiling.
    // (Of a double or a rational the type says nothing. Unsafe skips the notch check, so it needs notches that fit.)
    template <typename L, typename R, policy_flag P>
    consteval bool some_value_fits()
    {
      constexpr policy_flag F{store_flags_of<L, P>};
      if constexpr (!assign_intervals_ok<L, R, P>)
        return false;
      else if constexpr (!num_like<R> || has_flag(F, snap) || !is_checked(F))
        return assign_notch_ok<L, R, P>;
      else
      {
        constexpr bool past{!includes(interval_of<L>, interval_of<R>)};
        if constexpr (past && has_flag(F, clamp))
          return true;
        else if constexpr (point_grid<R>)
          return values_on_lattice<L, R>() && (!past || has_flag(F, wrap));
        else if constexpr (!notched<L> || !notched<R> || point_grid<L>)
          return notches_compatible<L, R> || grid_same_lattice(lower_of<L>, lower_of<R>, notch_of<R>);
        else
          return lattices_meet(lower_of<R>, notch_of<R>, lower_of<L>, notch_of<L>,
                               has_flag(F, wrap) || lower_of<L> < lower_of<R> ? lower_of<R> : lower_of<L>,
                               has_flag(F, wrap) || upper_of<R> < upper_of<L> ? upper_of<R> : upper_of<L>);
      }
    }
    template <typename L, typename R, policy_flag P = checked>
    concept may_store = numeric<R> && some_value_fits<L, R, P>();

    // R assigns to L under a call's one-shot policy Pol (store_proven_with's twin).
    template <typename L, typename R, typename Pol>
    concept assignable_with = num_assignable<twin_with<L, Pol>, R, flags_with<L, Pol>>
                           || (reports_into_error<Pol> && may_store<twin_with<L, Pol>, R, flags_with<L, Pol>>);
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
