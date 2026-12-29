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

// A num's parameters as values (grid_of, policy_of, lower_of, notch_of, …), the num_like and numeric concepts, and
// the helpers every layer uses (plain_t, as_rational, raw_t). The storage shapes build on it (id/detail/storage.hpp).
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

  // The public queries.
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

  // The flags of a num, a quantity, a point, a call_policy or a flag; none for anything else.
  template <typename X>
  inline constexpr policy_flag policy_of = detail::policy_of_impl<std::remove_cvref_t<X>>;

  namespace detail
  {
    // The flags of a store into L under a call's flags F, the one rule of every store:
    // F's rounding mode and its clamp or wrap replace L's own (override_flags).
    template <class L, policy_flag F>
    inline constexpr policy_flag store_flags_of = override_flags(policy_of<L>, F);

    // B's grid under the flags F: the type a store under a call's flags is checked against.
    template <num_like B, policy_flag F>
    using with_flags_t = id<key{grid_of<B>, F}>;
    // B's policy without a cursor's mark, which its values and results carry.
    template <class B>
    inline constexpr policy_flag value_policy = policy_of<B> & ~cursor_marker;

    // The policy of a result, and of the common type: the one both operands share.
    // A point with the default policy (0_q) does not count; different policies give the default.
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

  // A type that carries numbers. This is all that the number headers know of a type with a unit: the units headers
  // describe a quantity, a point and a multivector by it, and nothing else of theirs is known here.
  namespace detail
  {
    //   number, number_of(x)      the one number that x carries (a multivector carries several, and has neither)
    //   rebind<N>, make(n)        the same type on the number N, and the value n of it
    //   difference(n)             n as the distance of two values (of points a quantity, else make(n))
    //   math_rank                 how the math functions take it (math/detail/functions.hpp), 0 where they do not
    //   map(x, f), twin<Flags>    without a number: f on each of them, and the type under a call's flags (store_twin)
    template <class T>
    struct carrier
    {
      static constexpr int math_rank = 0;
    };
    template <num_like T>
    struct carrier<T>
    {
      using number = T;
      template <class N>
      using rebind = N;
      static constexpr int math_rank = 1;
      static constexpr const T& number_of(const T& x) noexcept { return x; }
      template <class N>
      static constexpr N make(const N& n)
      {
        return n;
      }
    };
    template <class T>
    using carrier_of = carrier<std::remove_cvref_t<T>>;
    template <class T>
    concept carries_number = requires { typename carrier_of<T>::number; };
    template <carries_number T>
    using carried_number_t = typename carrier_of<T>::number;
    template <class T, class N>
    using on_number_t = typename carrier_of<T>::template rebind<N>;
  } // namespace detail

  // The limits and the notch: grid numbers of a num, quantities of a quantity;
  // of a point type the limits as points and the notch as a difference (id/detail/core.hpp).
  template <detail::carries_number B>
  inline constexpr grid_number lower_of = grid_of<B>.Lower;
  template <detail::carries_number B>
  inline constexpr grid_number upper_of = grid_of<B>.Upper;
  template <detail::carries_number B>
  inline constexpr grid_number notch_of = grid_of<B>.Notch;

  namespace detail
  {
    // B stores any value without a range failure: it is unchecked, clamps or wraps.
    template <num_like B>
    inline constexpr bool stores_any_value = !is_checked(policy_of<B>) || has_any_flag(policy_of<B>, clamp | wrap);

    // The largest magnitude of B's values: max(|Lower|, |Upper|).
    template <num_like B>
    inline constexpr grid_number abs_bound = abs(lower_of<B>) < abs(upper_of<B>) ? abs(upper_of<B>) : abs(lower_of<B>);

    // As 64-bit rationals, for the paths that work in 64 bits.
    // A grid number past them fails the build here, never truncates.
    template <num_like B>
    inline constexpr rational lower64 = to_rational(lower_of<B>);
    template <num_like B>
    inline constexpr rational upper64 = to_rational(upper_of<B>);
    template <num_like B>
    inline constexpr rational notch64 = to_rational(notch_of<B>);

    // B's notch as P/Q in int64 (Q > 0), and Q's shift when Q = 2^QShift (else -1). Fits:
    // P below 2^63, which a fast path that reads P asserts.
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

    // What a store takes: a num or a plain number, no character and no bool.
    template <typename N>
    concept numeric = num_like<N> || (plain_number<N> && !character_or_bool<N>);
  } // namespace detail

  namespace detail
  {
    template <typename T>
    using plain_t = std::remove_cvref_t<T>;

    // Value and raw helpers. The value is the number a num denotes, the raw how it is stored
    // (§2, "Storage encoding", in docs/internals.md):
    //   as_rational(x)         value → rational   exact
    //   as_double(b)           raw → double       rounded once
    //   to_value(b)            raw → int64        the num's integer value (decodes an index)
    //   from_value(b, v)       int64 → raw        stores the integer value v, the inverse
    //   raw_cast<B>(x)         x → raw_t<B>       only the type
    //   raw_int64(b)           raw → int64        the raw itself, widened
    //   raw_from_offset<B>(o)  index → raw_t<B>   adds raw_lo (Lower for a value raw, 0 for an index)
    //   raw_of_slot<B>(o)      index → raw_t<B>   any storage, any width (id/detail/wide_value.hpp)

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
