// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_ASSIGNMENT_HPP
#define LIBQ_ID_DETAIL_ASSIGNMENT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/assign_exact.hpp> // the exact store and the out-of-range cascade
#include <q/id/detail/count_slot.hpp>
#include <q/id/detail/store_plan.hpp>
#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/grid.hpp>

#include <bit>
#include <utility>

namespace q::detail
{
  // Stores into a num. Four specializations by source: integral, floating point, rational, num.
  // Each stores an in-range value and hands any other to the policy (apply_clamp, apply_wrap, or a report).

  // The flags of a store into L under the policy P with the action A: a hook brings the flag of its kind.
  template <num_like L, typename P, typename A>
  inline constexpr policy_flag plan_flags =
    override_flags(store_flags_of<L, plain_t<P>::Flags>, implied_flags<plain_t<A>>);

  // The overshoot of a clamp, the source minus the limit now in lhs, L's Lower (low) or Upper.
  template <num_like L, typename R>
  constexpr auto overshoot_of(const L& lhs, const R& rhs, bool low)
  {
    if constexpr (std::floating_point<R>)
      return is_finite(rhs) ? make_clamp_overshoot<L, R>(exact_of_source<L>(rhs) + -exact_of(lhs))
                            : infinite_clamp_overshoot<L, R>(rhs < 0);
    else if constexpr (std::integral<R>)
      return make_clamp_overshoot<L, R>(exact_of(rhs) + -exact_of(lhs));
    else
    {
      // R's grid minus the two-point grid of L's limits (assign_exact.hpp): by nums where they give that type.
      using limits = id<key{limits_grid<L>}>;
      if constexpr (!wide_valued<R> && !wide_valued<L>
                    && requires(const R& r, const limits& l)
                       {
                         { r - l } -> std::same_as<clamp_overshoot_t<L, R>>;
                       })
        return rhs - limits::from_raw(raw_of_slot<limits>(point_grid<L> || low ? 0 : 1), unsafe);
      else
        return make_clamp_overshoot<L, R>(exact_of(rhs) + -exact_of(lhs));
    }
  }

  // A policy that records failures without a branch: an error_set, with no hook.
  template <typename P, typename A>
  inline constexpr bool records_branch_free = []
  {
    if constexpr (requires { plain_t<P>::records_branch_free; })
      return plain_t<P>::records_branch_free && std::same_as<plain_t<A>, no_action>;
    else
      return false;
  }();

  // Stores what a kernel decided under Plan and tells the hook or the policy; `exactly` stores what it left open.
  // (A generic lambda, so that its body is not even formed where the kernel decides everything.)
  template <const auto& Plan, num_like L, typename R, typename P, typename A, typename Exactly>
  [[gnu::always_inline]] constexpr void finish_store(L& lhs, const R& rhs, const planned_raw& r, P& policy, A& action,
                                                     Exactly exactly)
  {
    const auto raw{static_cast<raw_t<L>>(r.Raw)};
    if constexpr (!std::floating_point<R> && Plan.S == 1 && !Plan.Clamps && !Plan.Wraps && records_branch_free<P, A>)
    {
      // Only an overflow can fail: lhs stays by a select, so an element-wise loop vectorizes.
      const bool out{r.Status != store_status::ok};
      lhs = L::from_raw(out ? lhs.raw() : raw, unsafe);
      policy.record(out, error::overflow);
      return;
    }
    if (r.Status == store_status::ok) [[likely]]
    {
      lhs = L::from_raw(raw, unsafe);
      return;
    }
    if constexpr (clamp_action<A>)
      if (r.Status == store_status::clamped)
      {
        lhs = L::from_raw(raw, unsafe);
        action.Fn(lhs, overshoot_of(lhs, rhs, r.Raw == Plan.First));
        return;
      }
    if constexpr (wrap_action<A>)
      if (r.Status == store_status::folded)
      {
        lhs = L::from_raw(raw, unsafe);
        action.Fn(lhs, make_wrap_carry<L, R>(r.Carry));
        return;
      }
    if constexpr (!Plan.Every)
      if (r.Status == store_status::open)
        return exactly();
    report_failure(lhs, policy, action, error_of(r.Status));
  }

  // From an integer: by its plan (store_plan.hpp). A continuous or wide target has none, and takes the integer
  // as a 64-bit rational, or exactly.
  template <num_like L, std::integral R>
  struct assignment<L, R>
  {
    template <typename P, typename A = no_action>
    static constexpr L& assign(L& lhs, const R& rhs, P&& policy, A&& action = {})
    {
      // wrap and clamp bring any value into range.
      static_assert(assign_intervals_ok<L, R, plain_t<P>::Flags>,
                    "rhs type's range lies entirely outside lhs interval and the policy cannot bring it into range");
      if constexpr (wide_builtin<R>)
      {
        // (A range hook gets a number on R's grid.)
        constexpr R most{std::numeric_limits<std::int64_t>::max()};
        if (no_range_hook<A> && rhs <= most && (rhs >= R{0} || -(rhs + R{1}) <= most)) [[likely]]
          return assignment<L, std::int64_t>::assign(lhs, static_cast<std::int64_t>(rhs), policy, action);
        return assign_exact<R>(lhs, exact_of(rhs), policy, std::forward<A>(action));
      }
      else if constexpr (constexpr const auto& plan{
                           integer_plan_of<grid_of<L>, plan_flags<L, P, A>, !no_range_hook<A>, R>};
                         plan.S != 0)
      {
        finish_store<plan>(lhs, rhs, store_integer(static_cast<decltype(plan.Least)>(rhs), plan), policy, action,
                           [&](auto...) { assign_exact<R>(lhs, exact_of(rhs), policy, action); });
        return lhs;
      }
      else if constexpr (wide_valued<L> || !no_range_hook<A>)
        return assign_exact<R>(lhs, exact_of(rhs), policy, std::forward<A>(action));
      else
        return assignment<L, rational>::assign(lhs, rational{rhs}, policy, std::forward<A>(action));
    }
  };

  // From a floating point: by the kernel of its plan (store_plan.hpp), which leaves little open.
  // A target without one is continuous or wide, or a lattice off 0 past 2^51: through the 64-bit rational, or exactly.
  template <num_like L, std::floating_point R>
  struct assignment<L, R>
  {
  private:
    // An exact store without a range hook, out of line: by value and with the flags only, so neither lhs
    // nor a caller's error leaves its register. A failure is returned, since a failed store leaves lhs intact.
    struct exact_result
    {
      L     Value;
      error Code;
    };
    template <policy_flag F>
    [[gnu::cold]] [[gnu::noinline]] static constexpr exact_result exact_value(double v)
    {
      exact_result r{};
      const auto   policy{make_policy<F>(r.Code)};
      // Past 2^64 only a fold needs the value itself.
      if (!has_flag(F, wrap) && past_64_bits(v))
        assign_exact<R>(r.Value, exact_of_large<L>(v), policy, no_action{});
      else
        assign_exact<R>(r.Value, exact_of_double<L>(v), policy, no_action{});
      return r;
    }

    // What the kernel leaves open.
    template <typename P, typename A>
    static constexpr void store_exact(L& lhs, double v, P&& policy, A&& action)
    {
      if constexpr (no_range_hook<A>)
      {
        const auto r{exact_value<store_flags_of<L, plain_t<P>::Flags>>(v)};
        if (r.Code == error{}) [[likely]]
          lhs = r.Value;
        else
          report_failure(lhs, policy, action, r.Code);
      }
      else if (is_finite(v))
        assign_exact<R>(lhs, exact_of_double<L>(v), policy, action);
      else if constexpr (!uses_flag<L, P, clamp>)
        report_failure(lhs, policy, action, error::not_finite);
      else
      {
        // An on_clamp hears of an infinity too, with the end of the overshoot's grid.
        assign_exact<R>(lhs, exact_of_large<L>(v), policy, no_action{});
        if constexpr (clamp_action<plain_t<A>>)
          action.Fn(lhs, infinite_clamp_overshoot<L, R>(v < 0));
      }
    }

    // Without a kernel.
    template <typename P, typename A>
    static constexpr void store_general(L& lhs, double v, P&& policy, A&& action)
    {
      if (v != v || (!uses_flag<L, P, clamp> && !is_finite(v))) [[unlikely]]
        return report_failure(lhs, policy, action, error::not_finite);
      // (A range hook gets a number on R's grid, so past the limits it takes the exact store.)
      if (!past_64_bits(v) && abs_fraction_exact(v) && (no_range_hook<A> || includes(interval_of<L>, v))) [[likely]]
      {
        if constexpr (wide_valued<L>)
          assign_exact<R>(lhs, exact_of(rational{v}), policy, action);
        else
          assignment<L, rational>::assign(lhs, rational{v}, policy, action);
      }
      else
        store_exact(lhs, v, policy, action);
    }

  public:
    template <typename P, typename A = no_action>
    static constexpr L& assign(L& lhs, const R& rhs, P&& policy, A&& action = {})
    {
      const double v{static_cast<double>(rhs)};
      if constexpr (wide_float<R>)
      {
        // A long double that is a double stores as that double; one with bits past it stores exactly.
        if (!is_finite(rhs) || static_cast<R>(v) == rhs) [[likely]]
          return assignment<L, double>::assign(lhs, v, policy, std::forward<A>(action));
        // Past the double range: a stand-in past every limit clamps or overflows, but a fold needs the exact value.
        if constexpr (uses_flag<L, P, wrap>)
          if (!is_finite(v))
          {
            report_failure(lhs, policy, action, error::overflow);
            return lhs;
          }
        return assign_exact<R>(lhs, exact_of_long_double<L>(rhs), policy, std::forward<A>(action));
      }
      else
      {
        constexpr const double_plan& plan{
          double_plan_of<grid_of<L>, plan_flags<L, P, A>, !no_range_hook<A>>};
        if constexpr (plan.Kernel == double_kernel::none)
          store_general(lhs, v, policy, action);
        else
          finish_store<plan>(lhs, rhs, store_double<plan.Kernel>(v, plan), policy, action,
                             [&](auto...) { store_exact(lhs, v, policy, action); });
        return lhs;
      }
    }
  };

  // From a rational
  template <num_like L>
  struct assignment<L, rational>
  {
  private:
    using R = rational;

    template <typename P, typename A>
    static constexpr void apply_clamp(L& lhs, R rhs, P&&, A&& action)
    {
      const bool low{rhs < lower64<L>};
      // The clamp target is an endpoint: no rounding.
      lhs = L::from_raw(endpoint_raw<L>(low), unsafe);

      if constexpr (clamp_action<plain_t<A>>) // the source minus the limit, exact
        action.Fn(lhs, make_clamp_overshoot<L, R>(exact_of(rhs) + -exact_of(lhs)));
    }

  public:
    // Public, for the num specialization's wrap. Rounds onto the lattice, then folds into [Lower, Lower + period).
    template <typename P, typename A>
    static constexpr void apply_wrap(L& lhs, R rhs, P&& policy, A&& action)
    {
      // Round first, by the policy, then fold: a value on the lattice folds onto a point, so rounding never carries it
      // past Upper.
      rational rhs_r{rhs};
      if constexpr (!notched<L> && grid_of<L>.MaxDenominator != 0 && uses_flag<L, P, snap>)
      {
        // A bounded continuous grid rounds onto its bound first, too: a fold keeps the denominator.
        // (A Farey neighbour p/q of N/d with q ≤ bound < d has p ≤ N, a 64-bit rational.)
        rhs_r = rational_of(round_to_bound<L, plain_t<P>>(exact_of(rhs_r)));
      }
      else if constexpr (uses_flag<L, P, snap>)
      {
        const auto r{try_round_to_lattice<L, P>(rhs_r)};
        if (!r) [[unlikely]]
          return wrap_exact(lhs, exact_of(rhs_r), policy, action);
        rhs_r = *r;
      }
      // The store itself, then the carry.
      auto finish = [&](const rational& folded, const auto& q)
      {
        assignment<L, rational>::store_checked(lhs, folded, policy, action);
        if constexpr (wrap_action<plain_t<A>>)
          action.Fn(lhs, make_wrap_carry<L, R>(q));
      };
      if (abs_den(rhs_r.Den) == 1 && notch64<L> == 1 && abs_den(lower64<L>.Den) == 1)
      {
        // An integer on a unit lattice folds exactly (the grid may span 2^64 values, past the rational range).
        using fold = unit_fold<L, source_lo<rational>, source_hi<rational>>;
        using W    = typename fold::W;
        const auto [q, w] = fold::fold(static_cast<W>(grid_numerator(rhs_r)));
        const W v{fold::lower + w};
        return finish(
          v < W{0} ? -rational{static_cast<std::uint64_t>(-v)} : rational{static_cast<std::uint64_t>(v)}, q);
      }
      // q = ⌊(rhs − Lower)/period⌋, wrapped = rhs − q·period. A step past the 64-bit rational,
      // or a count past int64, folds exactly instead.
      const auto span {try_sub(upper64<L>, lower64<L>)};
      const auto range{span ? try_add(*span, notch64<L>) : span};
      const auto off  {try_sub(rhs_r, lower64<L>)};
      const auto quot {(range && off) ? try_div(*off, *range) : off};
      if (!range || !quot || *quot < rational{std::numeric_limits<std::int64_t>::min()}
          || *quot > rational{std::numeric_limits<std::int64_t>::max()}) [[unlikely]]
        return wrap_exact(lhs, exact_of(rhs_r), policy, action);
      const std::int64_t q{floor(*quot)};
      const auto         qr{try_mul(rational{q}, *range)};
      const auto         w{qr ? try_sub(rhs_r, *qr) : qr};
      if (!w) [[unlikely]]
        return wrap_exact(lhs, exact_of(rhs_r), policy, action);
      finish(*w, q);
    }

    // The exact fold, for a far value on a fine grid:
    // the exact store's wrap, with its exact carry. (On a continuous L, overflow where the folded value has no
    // 64-bit rational.)
    template <typename P, typename A, std::size_t K>
    [[gnu::cold]] [[gnu::noinline]] static constexpr void
    wrap_exact(L& lhs, const wide_rational<K>& v, P&& policy, A&& action)
    {
      if constexpr (integer_storage<L>)
        assign_exact<R>(lhs, v, policy, action);
      else
      {
        constexpr std::size_t KK{std::max(K, exact_limbs<L>)};
        const auto f{wide_fold(wide_rational<KK>{v}, exact_of<KK>(lower_of<L>), exact_of<KK>(upper_of<L>))};
        const auto r{try_rational(f.Value)};
        if (!r)
          return report_failure(lhs, policy, action, error::overflow);
        assignment<L, rational>::store_checked(lhs, *r, policy, action);
        if constexpr (wrap_action<plain_t<A>>)
          action.Fn(lhs, make_wrap_carry<L, R>(f.Carry));
      }
    }

    // The exact wide slot for a quotient past the 64-bit rational, kept off the hot path.
    // It returns 16 bytes, not the 72-byte exact_index_result:
    // GCC charges the copy of a large return value against inlining the whole store (+17 % instructions measured).
    struct wide_slot_result
    {
      std::uint64_t Slot;
      bool          Exact;
    };
    template <typename P>
    [[gnu::cold]] [[gnu::noinline]] static constexpr wide_slot_result wide_slot(rational v)
    {
      const exact_index_result r{exact_index<L, rounding_for<L, P>>(exact_of(v))};
      return {static_cast<std::uint64_t>(r.Index), r.Exact}; // in range: fits 64 bits
    }

    template <typename P, typename A = no_action>
    static constexpr void store_checked(L& lhs, R rhs, P&& policy, A&& action = {})
    {
      if constexpr (rational_storage<L>)
      {
        const rational rv{rhs};
        // Continuous: the value itself. A denominator past the bound is off the grid:
        // rounded by a policy that rounds, else reported.
        if (abs_den(rv.Den) > to_rational(grid_of<L>.MaxDenominator).Num) [[unlikely]]
        {
          if constexpr (uses_flag<L, P, snap>)
          {
            lhs = L::from_raw(rational_of(onto_bound<L, plain_t<P>>(exact_of(rv))), unsafe);
            return;
          }
          else if (std::is_constant_evaluated() || is_checked(store_flags_of<L, plain_t<P>::Flags>))
            return report_failure(lhs, policy, action, error::rounding_error);
        }
        lhs = L::from_raw(rv, unsafe);
      }
      else if constexpr (point_grid<L>)
        lhs = L::from_raw({}, unsafe); // a point: its value is the type
      else
      {
        // Stores the k-th slot.
        auto store_slot = [&](auto k) { lhs = L::from_raw(raw_from_offset<L>(k), unsafe); };

        constexpr bool has_round_flag{uses_flag<L, P, snap>}; // every round_* flag contains snap
        // The slot onum/den when it is exact or P rounds; else false, and the rational path below reports it.
        auto stores_slot = [&](std::uint64_t onum, std::uint64_t den)
        {
          const std::uint64_t q{onum / den}, r{onum % den}; // one division
          if (r == 0)
          {
            store_slot(q);
            return true;
          }
          if constexpr (has_round_flag)
          {
            store_slot(round_split<L, P>(q, r, den));
            return true;
          }
          return false;
        };

        const rational rv{rhs};
        // The integer shortcut of a lattice: with Notch = S/K and Lower = M/K, the offset is (num·K − M·aden)/(aden·S),
        // without two rational operations. MaxDen keeps every product inside int64; larger denominators fall through.
        // round_quotient does not change under reduction, so the slot is the rational path's.
        constexpr bool shortcut{lattice_codec<L>.MaxDen != 0};
        if constexpr (shortcut)
        {
          constexpr auto      c{lattice_codec<L>};
          const std::uint64_t aden{abs_den(rv.Den)};
          if (aden <= c.MaxDen)
          {
            // Unreduced: rounding and the exactness test do not change under reduction.
            const std::int64_t  num{signed_numerator(rv)};
            const std::uint64_t onum{ // ≥ 0: rhs ≥ Lower (in range)
              static_cast<std::uint64_t>(num * c.K - c.M * static_cast<std::int64_t>(aden))};
            const std::uint64_t den2{aden * static_cast<std::uint64_t>(c.S)};
            if (stores_slot(onum, den2))
              return;
          }
        }

        // The general slot: out of line behind a shortcut, where it is rare, inline where it is the only path.
        const wide_slot_result slot{shortcut ? rational_slot_cold<P>(rv) : rational_slot<P>(rv)};
        if constexpr (!has_round_flag)
          if (!slot.Exact && policy.checks_rounding()) [[unlikely]]
            return report_failure(lhs, policy, action, error::rounding_error);
        store_slot(slot.Slot);
      }
    }

  private:
    // The slot (v − Lower)/Notch, rounded, by 64-bit rationals, or by the exact wide index
    // where the quotient passes them.
    template <typename P>
    static constexpr wide_slot_result rational_slot(rational v)
    {
      const auto rel     {try_sub(v, lower64<L>)};
      const auto quotient{rel ? try_div(*rel, notch64<L>) : rel};
      if (!quotient.has_value()) [[unlikely]]
        return wide_slot<P>(v);
      if (quotient->Den == 1)
        return {quotient->Num, true};
      return {round_quotient<L, P>(quotient->Num, static_cast<std::uint64_t>(quotient->Den)), false};
    }
    template <typename P>
    [[gnu::cold]] [[gnu::noinline]] static constexpr wide_slot_result rational_slot_cold(rational v)
    {
      return rational_slot<P>(v);
    }

    // A rational source on integer limits: n/d ≤ m ⇔ n ≤ m·d, exact and without a division
    // (an overflowing m·d exceeds any n).
    static constexpr bool integer_bounds = abs_den(lower64<L>.Den) == 1
                                        && abs_den(upper64<L>.Den) == 1 && fits_int64(interval_of<L>);

    static constexpr bool out_of_interval(const R& rhs)
    {
      if constexpr (integer_bounds)
      {
        constexpr std::int64_t lo{signed_numerator(lower64<L>)};
        constexpr std::int64_t hi{signed_numerator(upper64<L>)};
        const std::uint64_t    n{rhs.Num}, d{abs_den(rhs.Den)};
        auto le = [&](std::uint64_t m)
        {
          std::uint64_t p;
          return mul_overflow(m, d, &p) || n <= p;
        };
        auto ge = [&](std::uint64_t m)
        {
          std::uint64_t p;
          return !mul_overflow(m, d, &p) && n >= p;
        };
        if (rhs.Den < 0 && n != 0) // value −n/d < 0
        {
          bool in_lo, in_hi;
          if constexpr (lo >= 0)
            in_lo = false;
          else
            in_lo = le(safe_abs(lo));
          if constexpr (hi >= 0)
            in_hi = true;
          else
            in_hi = ge(safe_abs(hi));
          return !(in_lo && in_hi);
        }
        bool in_lo, in_hi; // value n/d ≥ 0
        if constexpr (lo <= 0)
          in_lo = true;
        else
          in_lo = ge(static_cast<std::uint64_t>(lo));
        if constexpr (hi < 0)
          in_hi = false;
        else
          in_hi = le(static_cast<std::uint64_t>(hi));
        return !(in_lo && in_hi);
      }
      else
        return not includes(interval_of<L>, rhs);
    }

  public:
    template <typename P, typename A = no_action>
    static constexpr L& assign(L& lhs, const R& rhs, P&& policy, A&& action = {})
    {
      if constexpr (wide_valued<L>)
        return assign_exact<R>(lhs, exact_of(rhs), policy, std::forward<A>(action));
      else if (out_of_interval(rhs)) [[unlikely]]
        store_past_limit(lhs, rhs, policy, action);
      else
        store_checked(lhs, rhs, policy, action);
      return lhs;
    }

  private:
    template <typename P, typename A>
    static constexpr void store_past_limit(L& lhs, const R& rhs, P&& policy, A&& action)
    {
      // Round first: a value just outside may round onto an endpoint.
      if constexpr (rounds_before_range_check<L, plain_t<P>>)
        if (const auto rr = raw_if_rounds_inside<L, plain_t<P>>(rhs); rr.Ok)
        {
          lhs = L::from_raw(rr.Raw, unsafe);
          return;
        }
      // (No wrap action here: Wrappable = false.)
      if (!dispatch_out_of_range<false>(
            lhs,
            policy,
            action,
            [&] { apply_clamp(lhs, rhs, policy, action); },
            [&] { apply_wrap(lhs, rhs, policy, action); }))
        store_checked(lhs, rhs, policy, action); // unsafe
    }
  };

  // From a num. Its value is a count n of its unit U, so it stores as the integer n does on L's grid over U:
  // by the plan of that integer, or where every count rounds, clamps or folds without a branch, or needs more
  // than 64 bits, by count_onto (count_slot.hpp).
  template <num_like L, num_like R>
  struct assignment<L, R>
  {
  private:
    static constexpr bool        counted = integer_storage<R>; // (the point 0 counts in ones)
    static constexpr grid_number unit    = !counted || unit_of<R> == 0 ? grid_number{1} : unit_of<R>;

    template <policy_flag F, bool Hooked>
    static constexpr auto plan_of = []
    {
      if constexpr (counted)
        return count_plan_of<grid_of<L>, unit, F, Hooked, units_lo<R, unit>, units_hi<R, unit>>;
      else
        return no_plan;
    }();

    // The policy or the hook hears of a value off the notch.
    template <typename P, typename A>
    static constexpr bool has_channel = reports_into_error<P> || error_action<plain_t<A>>;

    // Every value of R lies within L's limits.
    static constexpr bool within = includes(interval_of<L>, interval_of<R>);

  public:
    // Whether count_onto stores R under F: every store that rounds, and any other that needs no branch,
    // but for one of L's own values, whose raw is a product and a sum.
    template <policy_flag F, typename A>
    static constexpr bool stores_count = []
    {
      if constexpr (!num_count<L, R, F>::ok || !no_range_hook<A>)
        return false;
      else
      {
        constexpr bool total{num_count<L, R, F>::total};
        constexpr bool rounds{!notches_compatible<L, R> && has_flag(F, snap) && is_checked(F)};
        if constexpr (rounds || (total && (!within || !notches_compatible<L, R>)))
          return true;
        else
          return plan_of<F, false>.S == 0;
      }
    }();

    template <typename P, typename A = no_action>
    static constexpr L& assign(L& lhs, const R& rhs, P&& policy, A&& action = {})
    {
      // wrap and clamp bring any value into range, so a disjoint interval is fine for them.
      static_assert(assign_intervals_ok<L, R, plain_t<P>::Flags>,
                    "rhs interval lies entirely outside lhs interval and the policy cannot bring it into range");
      static_assert(notches_compatible<L, R> || uses_flag<L, P, snap> || has_channel<P, A>,
                    "incompatible notches: use x.with(round_toward_zero) or a rounding policy to allow rounding");
      constexpr policy_flag F{plan_flags<L, P, A>};
      if constexpr (stores_count<F, A>)
      {
        const auto s{num_count<L, R, F>::template store<true>(rhs)};
        if constexpr (num_count<L, R, F>::total)
          lhs = L::from_raw(s.Raw, unsafe);
        else if (s.Status == store_status::ok) [[likely]]
          lhs = L::from_raw(s.Raw, unsafe);
        else if constexpr (is_checked(F))
          report_failure(lhs, policy, action, error_of(s.Status));
        else
          assign_exact<R>(lhs, exact_of(rhs), policy, action);
      }
      else if constexpr (constexpr const auto& plan{plan_of<F, !no_range_hook<A>>}; plan.S != 0)
        // (No name for the raw: with one, GCC 16 no longer vectorizes a loop that reports into an error set.)
        finish_store<plan>(lhs, rhs, store_integer(value_in_units<decltype(plan.Least), unit>(rhs), plan),
                           policy, action,
                           [&](auto...) { assign_exact<R>(lhs, exact_of(rhs), policy, action); });
      else if constexpr (wide_valued<L> || wide_valued<R>)
        assign_wide(lhs, rhs, policy, action);
      else if constexpr (within)
        assignment<L, rational>::store_checked(lhs, as_rational(rhs), policy, action);
      else if constexpr (!no_range_hook<A>)
        assign_exact<R>(lhs, exact_of(rhs), policy, action);
      else
        assignment<L, rational>::assign(lhs, as_rational(rhs), policy, action);
      return lhs;
    }

  private:
    // A raw past 64 bits on either side.
    template <typename P, typename A>
    static constexpr void assign_wide(L& lhs, const R& rhs, P& policy, A& action)
    {
      if constexpr (same_notch_raws<L, R>)
      {
        // Equal notches: the raw maps by a constant shift. Out of range takes the exact path's cascade below.
        using W = work_int_t<same_notch_bits<L, R>>;
        const W raw{static_cast<W>(rhs.raw()) + static_cast<W>(same_notch_shift<L, R>)};
        if (raw >= static_cast<W>(raw_lo_exact<L>) && raw <= static_cast<W>(raw_hi_exact<L>)) [[likely]]
        {
          lhs = L::from_raw(static_cast<raw_t<L>>(raw), unsafe);
          return;
        }
        // Past a limit: unsafe keeps the low bits, as the integer stores do;
        // a clamp without a hook stores the endpoint.
        if constexpr (!needs_runtime_range_check<L, plain_t<P>, plain_t<A>> && !wide_valued<L>)
        {
          lhs = L::from_raw(static_cast<raw_t<L>>(raw), unsafe);
          return;
        }
        else if constexpr ((uses_flag<L, P, clamp>
                            || (uses_flag<L, P, wrap>
                                && max_index_of<L> < std::uint64_t{std::numeric_limits<std::int64_t>::max()}))
                           && no_range_hook<A> && !wide_valued<L>)
        {
          // The endpoint, or the slot raw − raw_lo folded (the period fits int64).
          const W slot{raw - static_cast<W>(raw_lo_exact<L>)};
          lhs = L::from_raw(raw_from_offset<L>(past_range_slot<L, uses_flag<L, P, clamp>>(slot)), unsafe);
          return;
        }
      }
      assign_exact<R>(lhs, exact_of(rhs), policy, action);
    }
  };

  // Stores n·U, for an n that only its type bounds (the total of a sum): false, and nothing stored, where that takes
  // the exact store.
  template <grid_number U, num_like L, typename P>
  constexpr bool store_total(L& lhs, std::int64_t n, P& policy)
  {
    constexpr grid_int    lo{std::numeric_limits<std::int64_t>::min()}, hi{std::numeric_limits<std::int64_t>::max()};
    constexpr const auto& plan{count_plan_of<grid_of<L>, U, store_flags_of<L, plain_t<P>::Flags>, false, lo, hi>};
    if constexpr (plan.S == 0)
      return false;
    else
    {
      const planned_raw r{store_integer(static_cast<decltype(plan.Least)>(n), plan)};
      if (r.Status == store_status::open) [[unlikely]]
        return false;
      no_action none;
      finish_store<plan>(lhs, n, r, policy, none, [](auto...) {});
      return true;
    }
  }

  // Stores a grid number at run time (a constant, N - 1): only forming one is compile-time,
  // its limbs live in static storage. An integer too wide for L's exact type lies far outside L,
  // so a stand-in past the near limit takes the out-of-range path; a fraction that wide is overflow.
  template <num_like L, typename P>
  constexpr L& assign_grid_number(L& lhs, const grid_number& g, P&& policy)
  {
    constexpr std::size_t K{exact_limbs<L>};
    const big_rational    v{g.big()};
    auto limbs = [](const big_int& x) { return x.Size != 0 ? x.Size : std::size_t{1}; };
    if (limbs(v.Num) < K && limbs(v.Den) < K) [[likely]]
      return assign_exact<rational>(lhs, exact_of<K>(g), policy, no_action{});
    if (!v.is_integer())
    {
      no_action none;
      report_failure(lhs, policy, none, error::overflow);
      return lhs;
    }
    const wide_rational<K> one{wide_sint<K>{1}, wide_sint<K>{1}};
    const wide_rational<K> past{v.Num.negative() ? exact_of<K>(lower_of<L>) + -one
                                                 : exact_of<K>(upper_of<L>) + one};
    return assign_exact<rational>(lhs, past, policy, no_action{});
  }
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_ASSIGNMENT_HPP
