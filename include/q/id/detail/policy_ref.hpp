// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_POLICY_REF_HPP
#define LIBQ_ID_DETAIL_POLICY_REF_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/addition.hpp>
#include <q/id/detail/assignment.hpp>
#include <q/id/detail/call_policy.hpp>
#include <q/id/detail/lift.hpp>
#include <q/id/detail/multiplication.hpp>

#include <expected>
#include <utility>

// policy_ref and policy_buffer, the proxies that b.with(F), b.on_error(ec) and on_*() return
// (id/detail/core.hpp): a num (by reference, or owned for a temporary) with a call_policy<…>
// and at most one on_* action A (no_action for with(F) and on_error(ec)).
// Stores and compound ops go through them, which routes the action to its callback at the right stage.
namespace q
{
  namespace detail
  {
    // The shared assignment dispatch: src stored into dst under the policy and the action.
    // It backs policy_ref (dst is the wrapped num) and policy_buffer (dst is a fresh target),
    // so the store logic lives in one place.
    template <num_like Dst, numeric C, typename P, typename A>
    constexpr Dst& dispatch_assign(Dst& dst, const C& src, P& policy, A& action)
    {
      return assignment<Dst, C>::assign(dst, src, store_policy<Dst>(policy), action);
    }

    // The same into a fresh Target, the value read-out of policy_ref and policy_buffer.
    // A failed store (error&, on_error) leaves it at its default value (0, or Lower), not garbage.
    template <num_like Target, numeric C, typename P, typename A>
    constexpr Target dispatch_new(const C& src, P& policy, A& action)
    {
      Target r{};
      dispatch_assign(r, src, policy, action);
      return r;
    }

    // The flags of a read-out, a value of B stored into Target under a proxy's policy P: P's over Target's own, over
    // those B's operands shared (a product of clamping nums clamps into a target that names no range handling).
    template <class Target, class B, class P>
    inline constexpr policy_flag read_out_flags =
      override_flags(override_flags(policy_of<B>, policy_of<Target>), plain_t<P>::Flags);
    template <class Target, class B, class P>
    using read_out_policy = decltype(with_flags<read_out_flags<Target, B, P>>(std::declval<const P&>()));

    // policy_buffer, the sibling of policy_ref that with(F) returns on a temporary:
    // it owns the num by value (the temporary moves in), so the rounded value can be returned or stored
    // without dangling, and `auto square(small n) { return (n*n).with(round_toward_zero); }` is safe.
    // Value read-out only (no operator=: assigning into a throwaway means nothing),
    // with policy_ref's constrained conversion, so it stays SFINAE-friendly.
    // A proxy store of a C into B is proven by the grids under the proxy's flags, or has a channel:
    // an error& policy or an on_error hook.
    template <num_like B, typename C, typename P, typename A>
    inline constexpr bool proxy_store_ok =
      store_proven<B, C, policy_of<P>> || reports_into_error<P> || error_action<A>;

    // A builtin integer that stands for a number: no bool, no character type.
    // An index converts to one (core.hpp), and a compound assignment takes one.
    template <class T>
    concept index_integer = std::integral<T> && !character_or_bool<T>;

    // A builtin integer on the right of x += n, x -= n, x *= n:
    // a num on the whole range of its type (an int is an id<key{grid{INT_MIN, INT_MAX}}>),
    // so the result is stored back into x by the rules for any num.
    // (The binary x + n has no such reading: its type would be that range.)
    template <index_integer A>
    using lifted_t = id<key{grid{interval_of<A>, grid_number{1}}}>;
    template <class A>
    concept step_integer = index_integer<A> && integer_value_storage<lifted_t<A>>;
    template <step_integer A>
    [[nodiscard]] constexpr lifted_t<A> lift_integer(A a) noexcept
    {
      return lifted_t<A>::from_raw(static_cast<raw_t<lifted_t<A>>>(a), unsafe);
    }

#define LIBQ_WHY_proxy_unproven                                                                             \
  "libq: the value may fall outside the target grid, or off its notch, at run time - add clamp, wrap or a " \
  "rounding mode to the policy, report with on_error(ec) or on_error(f), or opt out with unsafe"

    // A plain number a proxy's grids cannot prove (a double, a rational, an int off the lattice):
    // a constant, stored once while compiling under the proxy's flags F into B's grid,
    // so a store that would fail is a compile error;
    // at run time it is stored again with the proxy's hooks, which fire (an on_clamp hears its overshoot).
    // A run-time value does not compile: it needs a report channel (on_error(ec) or an on_error hook).
    template <num_like B, policy_flag F>
    struct constant_value
    {
      bool        Floating = false;
      long double Float    = 0;  // a float, double or long double, exactly
      rational    Exact{};       // an integer or a rational

      template <std::floating_point X>
        requires num_assignable<with_flags_t<B, F>, X, F>
      consteval constant_value(X x) : Floating{true}, Float{x}
      {
        trial(x);
      }
      template <class X>
        requires(std::integral<X> || std::same_as<X, rational>) && num_assignable<with_flags_t<B, F>, X, F>
      consteval constant_value(const X& x) : Exact{x}
      {
        trial(x);
      }

      template <class Store>
      constexpr decltype(auto) visit(Store store) const
      {
        return Floating ? store(Float) : store(Exact);
      }

    private:
      template <class X>
      static consteval void trial(const X& x)
      {
        with_flags_t<B, F> twin;
        assignment<with_flags_t<B, F>, X>::assign(twin, x, make_policy<F>());
      }
    };

    template <num_like B, typename P, typename A = no_action>
    struct policy_buffer
    {
      B                       Owned;
      P                       Policy;
      [[no_unique_address]] A Action;

      template <num_like Target>
        requires num_assignable<Target, B, read_out_flags<Target, B, P>>
              && proxy_store_ok<Target, B, read_out_policy<Target, B, P>, A>
      constexpr operator Target()
      {
        auto policy{with_flags<read_out_flags<Target, B, P>>(Policy)};
        return dispatch_new<Target>(Owned, policy, Action);
      }
    };

    template <num_like B, typename P, typename A = no_action>
    struct policy_ref
    {
      B& Ref;
      P  Policy;
      // [[no_unique_address]]: a captureless action lambda, and no_action, take no room.
      [[no_unique_address]] A Action;

      // Stores go through dispatch_assign under this ref's Policy and actions:
      // into Ref for operator=, into a fresh target for the conversion below,
      // so a one-shot rounding can be read out as a value ((a * b).with(round_toward_zero)).
      template <numeric C>
        requires proxy_store_ok<B, C, P, A>
      constexpr B& operator=(const C& other)
      {
        return dispatch_assign(Ref, other, Policy, Action);
      }
      // A constant the grids cannot prove: checked while compiling (above).
      constexpr B& operator=(const constant_value<B, store_flags_of<B, plain_t<P>::Flags>>& c)
      {
        return c.visit([&](const auto& v) -> B& { return dispatch_assign(Ref, v, Policy, Action); });
      }
      template <num_like C>
        requires(!proxy_store_ok<B, C, P, A>)
      B& operator=(const C&) = delete (LIBQ_WHY_proxy_unproven);

      // The value read-out: a one-shot policy ref converts to any num the assignment could satisfy,
      // under this ref's flags over the target's own (read_out_flags).
      // So `Target t = (a * b).with(round_toward_zero);` and `return (a * b).with(round_toward_zero);` compile.
      // Constrained, so the proxy stays SFINAE-friendly (no over-broad convertibility).
      template <num_like Target>
        requires num_assignable<Target, B, read_out_flags<Target, B, P>>
              && proxy_store_ok<Target, B, read_out_policy<Target, B, P>, A>
      constexpr operator Target()
      {
        auto policy{with_flags<read_out_flags<Target, B, P>>(Policy)};
        return dispatch_new<Target>(Ref, policy, Action);
      }

      // A std::expected is never stored implicitly, through a proxy either:
      // check it and store *e, or use B::try_make(e).
      template <numeric C>
      B& operator=(const std::expected<C, error>&) = delete ("libq: a std::expected is not stored implicitly - "
                                                             "check it and store *e, or use T::try_make(e), "
                                                             "which passes its error on");

    private:
      // The policy of the ops on Ref: this ref's flags over B's own.
      using own_policy = decltype(store_policy<B>(std::declval<const P&>()));
      // The value an op's result holds (an expected's value type) assigns back.
      template <typename R>
      static constexpr bool stores_back = num_assignable<B, detail::unwrap_t<R>, policy_of<P>>
                                       && proxy_store_ok<B, detail::unwrap_t<R>, P, A>;
      // A divisor whose grid holds 0 needs a channel for the zero, or unsafe.
      template <num_like C>
      static constexpr bool divisor_ok = reports_into_error<P> || error_action<A>
                                      || !is_checked(store_flags_of<B, plain_t<P>::Flags> | policy_of<C>)
                                      || !grid_of<C>.representable(grid_number{0});

    public:
      // The compound ops with a num: the num's arithmetic, then dispatch_assign,
      // so the hooks fire on the narrowing back to B.
      // An expected result carrying an error (a zero divisor) reports through on_error if there is one,
      // else the policy.
      // Each is constrained on the free op it calls and on storing the result back under this policy,
      // so a requires probe sees what compiles: a 1/16 sum does not store into an integer grid without snap.
      // Zero: a divisor whose zero is reported (on_error, unless unsafe appears) and leaves Ref unchanged,
      // as id::operator/= does: div and mod under unsafe skip their own check, so dividing here would divide by
      // zero.
#define LIBQ_REF_COMPOUND(op, name)                                                                        \
  template <num_like C>                                                                                    \
    requires name##_defined<B, C>                                                                          \
          && stores_back<decltype(name##_op{}(                                                             \
               std::declval<const B&>(), std::declval<const C&>(), std::declval<own_policy&>()))>          \
  constexpr B& operator op##=(const C& rhs)                                                                \
  {                                                                                                        \
    return finalize_arith(name##_op{}(Ref, rhs, store_policy<B>(Policy)));                                 \
  }
      LIBQ_REF_COMPOUND(+, add)
      LIBQ_REF_COMPOUND(-, sub)
      LIBQ_REF_COMPOUND(*, mul)
#undef LIBQ_REF_COMPOUND
#define LIBQ_REF_DIVIDE(op, fn)                                                                            \
  template <num_like C>                                                                                    \
    requires stores_back<decltype(fn(                                                                      \
               std::declval<const B&>(), std::declval<const C&>(), std::declval<own_policy&>()))>          \
          && divisor_ok<C>                                                                                 \
  constexpr B& operator op##=(const C& rhs)                                                                \
  {                                                                                                        \
    if (rhs == 0)                                                                                          \
    {                                                                                                      \
      if constexpr (is_checked(policy_of<C>)) /* either operand silences it */                             \
        report_error(error::division_by_zero, "policy_ref::operator" #op "= division by zero");            \
      return Ref;                                                                                          \
    }                                                                                                      \
    return finalize_arith(fn(Ref, rhs, store_policy<B>(Policy)));                                          \
  }
      LIBQ_REF_DIVIDE(/, div)
      LIBQ_REF_DIVIDE(%, mod)
#undef LIBQ_REF_DIVIDE

      // A builtin integer steps as the num on its type's range (above).
      template <step_integer N>
        requires requires(policy_ref& r, const lifted_t<N>& v) { r += v; }
      constexpr B& operator+=(N n)
      {
        return *this += lift_integer(n);
      }
      template <step_integer N>
        requires requires(policy_ref& r, const lifted_t<N>& v) { r -= v; }
      constexpr B& operator-=(N n)
      {
        return *this -= lift_integer(n);
      }
      template <step_integer N>
        requires requires(policy_ref& r, const lifted_t<N>& v) { r *= v; }
      constexpr B& operator*=(N n)
      {
        return *this *= lift_integer(n);
      }

      // A rational has no grid: as on the num itself, a compound assignment takes a num
      // (0.5_q, "1/3"_q). (The message serves id/detail/core.hpp and arithmetic.hpp too; id.hpp undefines
      // it.)
#define LIBQ_WHY_rational                                                                         \
  "a num cannot be combined with a rational: write the constant as 0.5_q or \"1/3\"_q (a grid), " \
  "or store the rational into a num first"
#define LIBQ_NO_RATIONAL_ASSIGN(op)                        \
  template <std::same_as<rational> C>                      \
  B& operator op(const C&) = delete (LIBQ_WHY_rational);
      LIBQ_NO_RATIONAL_ASSIGN(+=)
      LIBQ_NO_RATIONAL_ASSIGN(-=)
      LIBQ_NO_RATIONAL_ASSIGN(*=)
      LIBQ_NO_RATIONAL_ASSIGN(/=)
      LIBQ_NO_RATIONAL_ASSIGN(%=)
#undef LIBQ_NO_RATIONAL_ASSIGN

    private:
      // A failed op leaves Ref unchanged: on_error takes the failure, else the policy reports it
      // (but unsafe skips a zero divisor).
      constexpr void report_error(error code, const char* what)
      {
        if constexpr (error_action<A>)
          Action.Fn(Ref, code, what);
        else if (code != error::division_by_zero || is_checked(store_flags_of<B, plain_t<P>::Flags>))
          Policy.report(code);
      }

      // An expected result (/ and % by a grid that holds 0) holds a value here:
      // its only error is the zero divisor, which /= and %= report first.
      template <typename R>
      constexpr B& finalize_arith(R&& result)
      {
        auto policy{compound_store_policy(store_policy<B>(Policy))};
        if constexpr (expected_like<R>)
          return dispatch_assign(Ref, *result, policy, Action);
        else
          return dispatch_assign(Ref, std::forward<R>(result), policy, Action);
      }
    };
#undef LIBQ_WHY_proxy_unproven
  } // namespace detail
} // namespace q

#endif // LIBQ_ID_DETAIL_POLICY_REF_HPP
