// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_INTROSPECTION_HPP
#define LIBQ_ID_DETAIL_INTROSPECTION_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/error.hpp>
#include <q/id/grid.hpp>
#include <q/id/key.hpp>
#include <q/id/policy_flag.hpp>

#include <bit>
#include <cstdint>
#include <limits>

// A num's template parameters as values (grid_of<B>, policy_of<B>, lower_of<B>, notch_of<B>, …
// and their 64-bit forms), the num_like and numeric concepts,
// and the plumbing every layer uses (plain_t, as_rational, raw_t).
// The storage shapes build on it in id/detail/storage.hpp.
namespace q
{
  namespace detail
  {
    template <class>
    inline constexpr bool is_num_v = false;
    template <key K>
      requires(num_key<K>)
    inline constexpr bool is_num_v<id<K>> = true;
  } // namespace detail

  template <typename B>
  concept num_like = detail::is_num_v<std::remove_cvref_t<B>>;

  // The public introspection of a num's template parameters.
  // Like std::numeric_limits they report what the grid is, used opaquely
  // (callers never name the rational return type).
  namespace detail
  {
    // The key of an id type: a num's, a quantity's, a point's.
    template <class T>
    struct key_of_id;
    template <key K>
    struct key_of_id<id<K>>
    {
      static constexpr key value = K;
    };
    template <class T>
    inline constexpr key key_v = key_of_id<std::remove_cvref_t<T>>::value;
  } // namespace detail

  // (A grid is numbers without a unit: of a quantity Q, grid_of<Q::rep>, or lower_of<Q> and upper_of<Q> with it.)
  template <num_like B>
  inline constexpr grid grid_of = detail::key_grid<detail::key_v<B>>;

  namespace detail
  {
    template <typename T>
    inline constexpr policy_flag policy_of_impl = none;
    template <key K>
    inline constexpr policy_flag policy_of_impl<id<K>> = key_policy<K>;
    template <policy_flag V>
    inline constexpr policy_flag policy_of_impl<flag<V>> = V;
  } // namespace detail

  // The policy flags of a num, a quantity or a point, of a one-shot call_policy<F, E> (id/detail/call_policy.hpp)
  // or of a named flag; none for anything else, such as an action.
  template <typename X>
  inline constexpr policy_flag policy_of = detail::policy_of_impl<std::remove_cvref_t<X>>;

  namespace detail
  {
    // The flags of a store into L under a call's flags F, the one rule of every store: F's rounding mode and its clamp
    // or wrap replace L's own (override_flags). (F may hold L's flags already, as a stored policy does.)
    template <class L, policy_flag F>
    inline constexpr policy_flag store_flags_of = override_flags(policy_of<L>, F);

    // B's grid under the flags F: the type a store under one-shot flags is checked against.
    template <num_like B, policy_flag F>
    using with_flags_t = id<key{grid_of<B>, F}>;
    // B's policy without a cursor's mark: the policy its values and its results carry.
    template <class B>
    inline constexpr policy_flag value_policy = policy_of<B> & ~cursor_marker;

    // The policy of an arithmetic result (and of the common type): the one both operands share,
    // where a default-policy point (0_q, std::cw<0>) is neutral, so (a + 0_q) / 2_q rounds as a / 2_q does.
    // Different policies give the default. A cursor's marker never carries over.
    template <num_like L, num_like R>
    inline constexpr policy_flag result_flags = []
    {
      constexpr auto neutral = []<class B>(std::type_identity<B>)
      {
        return grid_of<B>.Lower == grid_of<B>.Upper && policy_of<B> == 0;
      };
      constexpr policy_flag f{neutral(std::type_identity<L>{}) ? policy_of<R>
                            : neutral(std::type_identity<R>{}) ? policy_of<L>
                            : policy_of<L> == policy_of<R>     ? policy_of<L>
                            : policy_flag{0}};
      return f & ~cursor_marker;
    }();
  } // namespace detail

  template <typename T>
  inline constexpr interval interval_of = {0, 0};

  template <num_like B>
  inline constexpr interval interval_of<B> = grid_of<B>.interval();

  template <std::integral I>
  inline constexpr interval interval_of<I> = {std::numeric_limits<I>::lowest(), std::numeric_limits<I>::max()};

  // The limits and the notch: grid numbers of a num, quantities of a quantity, and of a point its limits as points
  // and its notch as a difference (units/detail/quantity.hpp and point.hpp specialise them).
  namespace detail
  {
    // A type with a unit: a quantity or a point.
    template <class>
    inline constexpr bool has_unit_v = false;
    template <key K>
      requires(!num_key<K>)
    inline constexpr bool has_unit_v<id<K>> = true;
    template <class B>
    concept has_limits = num_like<B> || has_unit_v<std::remove_cvref_t<B>>;
  } // namespace detail
  template <detail::has_limits B>
  inline constexpr grid_number lower_of = grid_of<B>.Lower;
  template <detail::has_limits B>
  inline constexpr grid_number upper_of = grid_of<B>.Upper;
  template <detail::has_limits B>
  inline constexpr grid_number notch_of = grid_of<B>.Notch;

  namespace detail
  {
    // B stores any value without a range failure: its policy is unchecked, clamps or wraps.
    template <num_like B>
    inline constexpr bool stores_any_value = !is_checked(policy_of<B>) || has_any_flag(policy_of<B>, clamp | wrap);

    // The largest magnitude of B's values: max(|Lower|, |Upper|).
    template <num_like B>
    inline constexpr grid_number abs_bound = abs(lower_of<B>) < abs(upper_of<B>) ? abs(upper_of<B>) : abs(lower_of<B>);

    // The same as 64-bit rationals, for the paths that work in 64 bits (the integer fast paths, the math engines).
    // A grid number past 64 bits fails the build here, never truncates.
    template <num_like B>
    inline constexpr rational lower64 = to_rational(lower_of<B>);
    template <num_like B>
    inline constexpr rational upper64 = to_rational(upper_of<B>);
    template <num_like B>
    inline constexpr rational notch64 = to_rational(notch_of<B>);

    // B's notch as P/Q in the int64 the integer fast paths compute in (Q > 0), and Q's shift when Q = 2^QShift
    // (else -1). Fits: P below 2^63 (Q always is); a fast path that reads P asserts it.
    struct notch_int64_t
    {
      std::int64_t P{0};
      std::int64_t Q{1};
      int          QShift{-1};
      bool         Fits{false};
    };
    template <num_like B>
    inline constexpr notch_int64_t notch_int64 = []
    {
      constexpr std::uint64_t p{notch64<B>.Num}, q{abs_den(notch64<B>.Den)};
      constexpr bool          fits{p <= static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())};
      return notch_int64_t{fits ? static_cast<std::int64_t>(p) : 0, static_cast<std::int64_t>(q),
                           std::has_single_bit(q) ? std::countr_zero(q) : -1, fits};
    }();

    // A num or a plain number (integer, floating point, rational), what a store takes; no character and no bool.
    template <typename N>
    concept numeric = num_like<N> || (plain_number<N> && !character_or_bool<N>);
  } // namespace detail

  // The internal plumbing: storage shape, raw and value conversion, dispatch.
  namespace detail
  {
    template <typename T>
    using plain_t = std::remove_cvref_t<T>;

    // The value and raw helpers, told apart. "Value" is the number a num denotes, "raw" how it is stored
    // (§2, "Storage encoding", in docs/internals.md):
    //   as_rational(x)         value → rational   an exact view of a scalar or a num
    //   as_double(b)           raw → double       a kind-aware decode; lossy off dyadic grids
    //   to_value(b)            raw → int64        the num's integer value (decodes an index)
    //   from_value(b, v)       int64 → raw        stores the integer value v into b (the inverse of to_value)
    //   raw_cast<B>(x)         x → raw_t<B>       a type cast only, no value arithmetic
    //   raw_int64(b)           raw → int64        widens the raw bits (not the value of an index raw)
    //   raw_from_offset<B>(o)  index → raw_t<B>   adds raw_lo (Lower for a value raw, 0 for an index)
    //   raw_of_slot<B>(o)      index → raw_t<B>   any storage, any width (id/detail/wide_value.hpp)

    // A uniform rational view of a scalar or a num (rational{v} or operator rational()).
    template <numeric N>
    [[nodiscard]] constexpr rational as_rational(N v)
    {
      if constexpr (plain_number<N>)
        return rational{v};
      else
        return v;
    }

    // From the grid, not B::raw_type: the storage traits are read inside B's own definition, where B is incomplete.
    template <num_like B>
    using raw_t = raw_for_t<grid_of<B>>;
  } // namespace detail
} // namespace q

#endif // LIBQ_ID_DETAIL_INTROSPECTION_HPP
