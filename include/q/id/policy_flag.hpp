// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_POLICY_FLAG_HPP
#define LIBQ_ID_POLICY_FLAG_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/rounding.hpp>

#include <type_traits>
#include <utility>

namespace q
{
  // The policy flags of id<key{G, P}>: the rounding modes, clamp, wrap, checked and unsafe; has_flag;
  // the rounding precedence (rounding_of); and the hooks on_clamp, on_wrap, on_error with the flags they imply.
  using policy_flag = unsigned long long;

  namespace detail
  {
    // A flag is an object of its own type that converts to its bits,
    // so it is a template argument (id<key{G, round_floor}>), combines (clamp | round_floor stays a flag),
    // and is an argument of a call (div(a, b, round_floor)). A template takes its bits, a policy_flag.
    template <policy_flag V>
    struct flag
    {
      static constexpr policy_flag value = V;
      constexpr operator policy_flag() const noexcept { return V; }
    };
    template <policy_flag A, policy_flag B>
    constexpr flag<A | B> operator|(flag<A>, flag<B>) noexcept
    {
      return {};
    }
    template <class T>
    inline constexpr bool is_flag_v = false;
    template <policy_flag V>
    inline constexpr bool is_flag_v<flag<V>> = true;
    template <class T>
    concept flag_like = is_flag_v<std::remove_cvref_t<T>>;
  } // namespace detail

  // A store that the grids cannot prove is checked at run time unless `unsafe` appears, in the type or in the call.
  // The check reports through the store's channel; a store with no channel does not compile (call_policy.hpp).
  namespace detail
  {
    // No bits: the default of a template parameter that adds flags.
    inline constexpr flag<0ull> none{};
    // The permission to round: without it a value off the notch is an error. Every round_* mode carries it;
    // on its own it is round_toward_zero.
    inline constexpr flag<1ull << 4> snap{};
  } // namespace detail

  // `round_toward_zero`: the snap bit alone.
  inline constexpr detail::flag<detail::snap>               round_toward_zero{};
  inline constexpr detail::flag<(1ull << 5) | detail::snap> round_half_away{};
  // Each mode has a bit of its own, plus `snap`. A num takes one mode; in rounding_of the first match wins.
  inline constexpr detail::flag<(1ull << 6) | detail::snap> round_floor{};
  inline constexpr detail::flag<(1ull << 7) | detail::snap> round_ceil{};
  inline constexpr detail::flag<(1ull << 8) | detail::snap> round_half_even{};

  // The default policy's name. It has no bits, so id<key{G}> and id<key{G, checked}> are one type.
  inline constexpr detail::flag<0ull> checked{};

  // mutually exclusive
  inline constexpr detail::flag<1ull << 32> clamp{}; // saturate to boundary
  inline constexpr detail::flag<1ull << 33> wrap{};  // modular arithmetic

  // No flag picks the raw: storage follows the grid alone (grid.hpp raw_for, docs/advanced/storage.md).

  // The one opt-out of the run-time checks: storing a value out of range or dividing by zero is undefined.
  // Includes `snap`, so a value off the notch truncates.
  namespace detail
  {
    inline constexpr policy_flag unsafe_marker{1ull << 36};
    // Marks a cursor: it starts at Lower, and `end(t)` names its past-the-end value. Results never carry it.
    inline constexpr policy_flag cursor_marker{1ull << 50};
  } // namespace detail
  inline constexpr detail::flag<detail::unsafe_marker | detail::snap> unsafe{};

  namespace detail
  {
    // The bits of the four explicit rounding modes (each also carries snap).
    inline constexpr policy_flag mode_bits = (1ull << 5) | (1ull << 6) | (1ull << 7) | (1ull << 8);
    // Every bit a flag names: a policy holds no other.
    inline constexpr policy_flag known_bits = mode_bits | snap | clamp | wrap | unsafe_marker | cursor_marker;

    // How many explicit rounding modes a flag set names (a num takes one).
    [[nodiscard]] constexpr int rounding_modes(policy_flag f) noexcept
    {
      int n{0};
      for (policy_flag bit = 1ull << 5; bit <= (1ull << 8); bit <<= 1)
        n += (f & bit) != 0;
      return n;
    }

    // A call's flags over a type's: a rounding mode replaces the type's, clamp or wrap its range handling;
    // other flags join. T{v, clamp | round_ceil} rounds up on a round_floor type, and clamps on a wrap type.
    [[nodiscard]] constexpr policy_flag override_flags(policy_flag type, policy_flag call) noexcept
    {
      policy_flag replaced{0};
      if ((call & (mode_bits | snap)) != 0)
        replaced |= mode_bits | snap;
      if ((call & (clamp | wrap)) != 0)
        replaced |= clamp | wrap;
      return (type & ~replaced) | call;
    }

    // f with round_half_away unless it names a mode already.
    [[nodiscard]] constexpr policy_flag with_default_rounding(policy_flag f) noexcept
    {
      return (f & mode_bits) != 0 ? f : f | round_half_away;
    }
  } // namespace detail

  // Whether `set` has EVERY bit of `flag`. A bare `set & flag` would misfire: round_half_away carries `snap`.
  // `has_any_flag` tests for any overlap. `checked` has no bits: it is every policy without `unsafe`.
  [[nodiscard]] constexpr bool has_flag(policy_flag set, policy_flag flag) noexcept
  {
    return flag == checked ? (set & detail::unsafe_marker) == 0 : (set & flag) == flag;
  }

  namespace detail
  {
    [[nodiscard]] constexpr bool has_any_flag(policy_flag set, policy_flag flags) noexcept
    {
      return (set & flags) != none;
    }

    // Whether run-time checks run: under every policy without `unsafe`.
    [[nodiscard]] constexpr bool is_checked(policy_flag set) noexcept { return !has_flag(set, unsafe_marker); }

    // Whether an out-of-range value does anything under a flag set:
    // clamp and wrap store it, a checked range reports it.
    [[nodiscard]] constexpr bool range_handled(policy_flag set) noexcept
    {
      return has_any_flag(set, clamp | wrap) || is_checked(set);
    }

    // The rounding mode of a flag set, the ONE precedence that every rounding path uses:
    // a directed mode or half-even before round_half_away; `snap` alone, or no mode, truncates toward zero.

    [[nodiscard]] constexpr round_mode rounding_of(policy_flag f) noexcept
    {
      if (has_flag(f, round_floor))
        return round_mode::floor;
      if (has_flag(f, round_ceil))
        return round_mode::ceil;
      if (has_flag(f, round_half_even))
        return round_mode::half_even;
      if (has_flag(f, round_half_away))
        return round_mode::nearest;
      return round_mode::trunc;
    }

    // A store without a hook.
    struct no_action {};

    // The hooks. f gets the num by reference as its first argument, so it can replace the value the policy would store.
    template <typename F>
    struct on_clamp_t
    {
      [[no_unique_address]] F Fn;
    };
    template <typename F>
    struct on_wrap_t
    {
      [[no_unique_address]] F Fn;
    };
    template <typename F>
    struct on_error_t
    {
      [[no_unique_address]] F Fn;
    };

    // Factories behind x.on_clamp(f), x.on_wrap(f), x.on_error(f).
    template <typename F>
    [[nodiscard]] constexpr auto on_clamp(F&& fn)
    {
      return on_clamp_t<std::remove_cvref_t<F>>{std::forward<F>(fn)};
    }
    template <typename F>
    [[nodiscard]] constexpr auto on_wrap(F&& fn)
    {
      return on_wrap_t<std::remove_cvref_t<F>>{std::forward<F>(fn)};
    }
    template <typename F>
    [[nodiscard]] constexpr auto on_error(F&& fn)
    {
      return on_error_t<std::remove_cvref_t<F>>{std::forward<F>(fn)};
    }

    // Detects an action. The trait is primary, as the helpers below take it as a template-template parameter.
    template <template <typename> class Action, typename T>
    inline constexpr bool is_action = false;
    template <template <typename> class Action, typename F>
    inline constexpr bool is_action<Action, Action<F>> = true;

    template <typename T>
    using is_clamp_action = std::bool_constant<is_action<on_clamp_t, T>>;
    template <typename T>
    using is_wrap_action = std::bool_constant<is_action<on_wrap_t, T>>;
    template <typename T>
    using is_error_action = std::bool_constant<is_action<on_error_t, T>>;

    template <typename T>
    concept clamp_action = is_clamp_action<std::remove_cvref_t<T>>::value;
    template <typename T>
    concept wrap_action = is_wrap_action<std::remove_cvref_t<T>>::value;
    template <typename T>
    concept error_action = is_error_action<std::remove_cvref_t<T>>::value;
    // No clamp or wrap hook: a store takes the endpoint or folds without calling one.
    template <typename T>
    concept no_range_hook = !clamp_action<T> && !wrap_action<T>;

    // The flags an action requires.
    template <typename T>
    inline constexpr policy_flag implied_flags = none;
    template <typename F>
    inline constexpr policy_flag implied_flags<on_clamp_t<F>> = clamp;
    template <typename F>
    inline constexpr policy_flag implied_flags<on_wrap_t<F>> = wrap;
    template <typename F>
    inline constexpr policy_flag implied_flags<on_error_t<F>> = checked;
  } // namespace detail
} // namespace q

#endif // LIBQ_ID_POLICY_FLAG_HPP
