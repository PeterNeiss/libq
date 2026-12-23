// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_CALL_POLICY_HPP
#define LIBQ_ID_DETAIL_CALL_POLICY_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/error.hpp>         // error, raise, constexpr_error
#include <q/id/detail/introspection.hpp> // num_like, policy_of_impl
#include <q/id/policy_flag.hpp>

#include <expected>
#include <type_traits>

// The policy of a call or store: detail::call_policy<F, E>, the flags F plus an optional channel E,
// an error& or an error_set&. Users write make_policy<F>(), make_policy<F>(ec), or a flag.
namespace q
{
  // It derives from its channel, so that one without is empty.
  namespace detail
  {
    struct empty_ref {};
    struct error_ref
    {
      constexpr error_ref(error& ec) : Code{ec} {}
      error& Code;
    };
    // An error_set: a store records its failure without a branch and selects its value (Select);
    // a compound assignment does it behind a branch, since a select would chain its values.
    template <bool Select>
    struct error_set_ref
    {
      constexpr error_set_ref(error_set& s) : Set{s} {}
      error_set& Set;
    };
    // A compound assignment's failure, recorded out of line and cold, so that the branch to it stays a branch. Inline
    // it becomes a cmov, and a running total chains its values: 3 to 4 times slower. A plain store records inline:
    // out of line, the caller's error has its address taken, which cost an element-wise loop 10 %.
    struct error_ref_out_of_line : error_ref
    {
      using error_ref::error_ref;
    };
    [[gnu::cold]] [[gnu::noinline]] constexpr void record_first_failure(error& ec, error code)
    {
      if (ec == error{})
        ec = code;
    }
    [[gnu::cold]] [[gnu::noinline]] constexpr void insert_failure(error_set& s, error code) { s.insert(code); }

    template <typename E>
    inline constexpr bool is_error_set_ref = false;
    template <bool Select>
    inline constexpr bool is_error_set_ref<error_set_ref<Select>> = true;
    template <policy_flag F = none, typename E = empty_ref>
    struct call_policy : E
    {
      constexpr call_policy() = default;
      constexpr call_policy(error& ec)
        requires std::same_as<E, error_ref> || std::same_as<E, error_ref_out_of_line>
        : E(ec) {}
      constexpr call_policy(error_set& s)
        requires is_error_set_ref<E>
        : E(s) {}

      static constexpr policy_flag Flags = F;

      static constexpr bool test(policy_flag flag) { return has_flag(F, flag); }

      static constexpr bool checks_range()
      {
        if consteval
        {
          return true;
        }
        return is_checked(F);
      }

      static constexpr bool checks_rounding()
      {
        if consteval
        {
          return true;
        }
        return is_checked(F) && not test(snap);
      }

      // Reports a failure. With an error& it records the code (the first is kept), in constant evaluation too.
      // Without one, a failure is reached only in a constant expression, where the build fails with a text
      // that names the fix, or at run time by a broken precondition, sent to the handler.
      constexpr void report(error code) const
      {
        if constexpr (std::is_same_v<E, error_ref>)
        {
          // Inline, so that a caller's local error stays in a register.
          if (E::Code == error{})
            E::Code = code;
        }
        else if constexpr (std::is_same_v<E, error_ref_out_of_line>)
          record_first_failure(E::Code, code);
        else if constexpr (is_error_set_ref<E>)
          insert_failure(E::Set, code);
        else
        {
          if consteval
          {
            store_failure(code);
          }
          raise(code);
        }
      }

      // The integer stores then select their value instead of branching.
      static constexpr bool records_branch_free = std::is_same_v<E, error_set_ref<true>>;
      constexpr void        record(bool failed, error code) const
        requires records_branch_free
      {
        E::Set.record(failed, code);
      }
    };

    // Whether T is a call_policy, and no action.
    template <typename T>
    inline constexpr bool is_policy_v = false;
    template <policy_flag F, typename E>
    inline constexpr bool is_policy_v<call_policy<F, E>> = true;

    // The same without cvref.
    template <typename T>
    concept policy_like = is_policy_v<std::remove_cvref_t<T>>;

    // A call's policy: a flag, or a call_policy (make_policy<F>(ec)).
    template <typename T>
    concept one_shot_policy = flag_like<T> || policy_like<T>;

    // policy_of<call_policy<F, E>> is F, so a call's clamp or rounding relaxes the constraint it enables.
    template <policy_flag F, typename E>
    inline constexpr policy_flag policy_of_impl<call_policy<F, E>> = F;

    // A policy with a channel: a failure is recorded there too, besides the std::unexpected.
    template <typename Pol>
    inline constexpr bool reports_into_error = std::is_base_of_v<error_ref, std::remove_cvref_t<Pol>>
                                            || std::is_base_of_v<error_set_ref<true>, std::remove_cvref_t<Pol>>
                                            || std::is_base_of_v<error_set_ref<false>, std::remove_cvref_t<Pol>>;

    // The trailing argument of a store, x.with(clamp) or try_make(v, clamp | round_floor):
    // a flag, or make_policy<F>() where the flags are a value. (An error& has on_error(ec).)
    template <class Pol>
    concept store_flags = one_shot_policy<Pol> && !reports_into_error<Pol>;
    // An optional one, and its flags (none without).
    template <class... Pol>
    concept optional_flags = sizeof...(Pol) <= 1 && (store_flags<Pol> && ...);
    template <class... Pol>
    inline constexpr policy_flag flags_of = (policy_flag{0} | ... | policy_of<Pol>);

#define LIBQ_WHY_character                                                                                    \
  "libq: a character or a bool is no number - convert it to an integer first (c - '0', b ? 1 : 0)"
#define LIBQ_WHY_flag_argument                                                                                \
  "libq: a flag is an argument - write x.with(clamp), T::try_make(v, clamp), x.to<int>(round_floor), "        \
  "x.on_error(ec, clamp), parse<T>(text, clamp); flags held as a value: make_policy<F>()"
#define LIBQ_WHY_never                                                                                         \
  "libq: this can never succeed: no value of the source lies on the target's grid - widen the grid, refine its " \
  "notch, or store with clamp, wrap or a rounding mode"
  } // namespace detail

  template <policy_flag F = detail::none>
  [[nodiscard]] constexpr auto make_policy()
  {
    return detail::call_policy<F, detail::empty_ref>{};
  }

  template <policy_flag F = detail::none>
  [[nodiscard]] constexpr auto make_policy(error& ec)
  {
    return detail::call_policy<F, detail::error_ref>{ec};
  }
  template <policy_flag F = detail::none>
  [[nodiscard]] constexpr auto make_policy(error_set& s)
  {
    return detail::call_policy<F, detail::error_set_ref<true>>{s};
  }

  namespace detail
  {
    // A zero divisor: the error, also set in an error& policy.
    template <typename Result, typename P>
    constexpr std::expected<Result, error> report_or_unexpected(P&& policy, error code)
    {
      if constexpr (reports_into_error<P>)
        policy.report(code);
      return std::unexpected{code};
    }

    // A call's policy under the flags O, its channel kept.
    template <policy_flag O, class Pol>
    constexpr auto with_flags(Pol&& pol)
    {
      if constexpr (std::is_base_of_v<error_set_ref<true>, std::remove_cvref_t<Pol>>)
        return call_policy<O, error_set_ref<true>>{pol.Set};
      else if constexpr (std::is_base_of_v<error_set_ref<false>, std::remove_cvref_t<Pol>>)
        return call_policy<O, error_set_ref<false>>{pol.Set};
      else if constexpr (reports_into_error<Pol>)
        return call_policy<O, error_ref>{pol.Code};
      else
        return call_policy<O, empty_ref>{};
    }

    // The policy pol of a store into L with that store's flags (store_flags_of), its channel kept.
    template <class L, class Pol>
    constexpr auto store_policy(const Pol& pol)
    {
      constexpr policy_flag O{store_flags_of<L, Pol::Flags>};
      if constexpr (O == Pol::Flags)
        return pol;
      else
        return with_flags<O>(pol);
    }

    // The policy a compound assignment stores under: its channel records out of line, behind a branch.
    template <class Pol>
    constexpr auto compound_store_policy(const Pol& pol)
    {
      if constexpr (std::is_base_of_v<error_set_ref<true>, Pol>)
        return call_policy<Pol::Flags, error_set_ref<false>>{pol.Set};
      else if constexpr (std::is_base_of_v<error_ref, Pol>)
        return call_policy<Pol::Flags, error_ref_out_of_line>{pol.Code};
      else
        return pol;
    }
  } // namespace detail
} // namespace q

#endif // LIBQ_ID_DETAIL_CALL_POLICY_HPP
