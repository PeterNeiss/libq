// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Internal: include <q/id.hpp> (the umbrella), not this directly.
// The core type q::id<q::key{G, P}>:
// construction and try_make, compound assignment, ++/--, the conversions (rational, double, to<T>),
// numerator()/denominator(), raw()/from_raw, the per-store overrides (with(clamp), on_error(ec))
// and hooks (on_wrap, on_clamp, on_error), parse(first, last), the _q literal and std::cw<V> operands.
// The umbrella adds the casts, arithmetic, range and cursor layers, which need this complete type.
#ifndef LIBQ_ID_DETAIL_CORE_HPP
#define LIBQ_ID_DETAIL_CORE_HPP

#include <q/id/detail/config.hpp>

#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/detail/lift.hpp>
#include <q/id/detail/constant.hpp>
#include <q/id/detail/call_policy.hpp>
#include <q/id/detail/policy_ref.hpp>
#include <q/id/detail/addition.hpp>
#include <q/id/detail/multiplication.hpp>
#include <q/id/detail/division.hpp>
#include <q/id/detail/assignment.hpp>
#include <q/id/predicates.hpp>

#include <bit>      // std::countr_zero, std::has_single_bit
#include <cstddef>  // std::ptrdiff_t
#include <optional>
#include <expected> // std::expected, std::unexpected
#include <iterator> // std::incrementable_traits, std::indirectly_readable_traits
#include <utility>  // std::pair

// The free-function arithmetic (arithmetic.hpp), casts (casts.hpp) and num_range (range.hpp)
// follow in the umbrella.
// The heavy lifting is delegated:
// addition/multiplication/division.hpp (per-operator code), assignment.hpp (narrowing, clamp, wrap),
// generic.hpp (num_assignable, over introspection.hpp and storage.hpp),
// call_policy.hpp and policy_ref.hpp (the proxies of b.with() and on_*).
namespace q
{
  namespace detail
  {
    // The T nearest x's exact value: cold, and by value,
    // so the exact value's wide local keeps no frame in the caller's hot path (to<float>).
    template <std::floating_point T, typename B>
    [[gnu::cold]] [[gnu::noinline]] constexpr T exact_float(B x)
    {
      return nearest_float<T>(exact_of(x));
    }
    // Selects num's raw constructor (from_raw).
    struct raw_tag {};

    // What *t yields for a cursor on G: G without its end point and no cursor, a value of T,
    // which assigns into T.
    template <class T>
    using cursor_value_t =
      id<key{grid{interval{grid_of<T>.Lower, grid_of<T>.Upper - grid_of<T>.Notch}, grid_of<T>.Notch}, value_policy<T>}>;

    // (index_integer, the builtin integers an index converts to: policy_ref.hpp.)

    // B converts implicitly to the builtin integer T:
    // B is an index (every value a non-negative integer, storage.hpp index_shaped,
    // and no cursor, whose end is one past the last index) and T holds its whole grid.
    template <class B, class T>
    inline constexpr bool index_converts = false;
    template <num_like B, index_integer T>
    inline constexpr bool index_converts<B, T> =
      index_shaped<grid_of<B>> && !has_flag(policy_of<B>, cursor_marker) && values_fit_int64<B>
      && !(lower_of<B> < grid_number{std::numeric_limits<T>::min()})
      && !(upper_of<B> > grid_number{std::numeric_limits<T>::max()});

    // The number a type steps over in cursor<T>, values<T> and end(t):
    // a num itself, or a quantity's number (units specializes it);
    // rebind<N> wraps a number N back into the type's kind, and make(n) is that value.
    template <class T>
    struct stepping {};
    template <num_like T>
    struct stepping<T>
    {
      using number = T;
      template <class N>
      using rebind = N;
      template <class N>
      static constexpr N make(const N& n)
      {
        return n;
      }
    };
    template <class T>
    concept steppable = requires { typename stepping<T>::number; };
    template <class T>
    using step_number_t = typename stepping<T>::number;
    template <class T, class N>
    using step_rebind_t = typename stepping<T>::template rebind<N>;

    // A store into a fresh B through store(b, policy) under B's flags F with an error& policy:
    // b, or the error it reported.
    template <class B, policy_flag F, class Store>
    constexpr std::expected<B, error> try_store(Store store)
    {
      error ec{};
      B b{};
      store(b, make_policy<F>(ec));
      if (ec != error{})
        return std::unexpected{ec};
      return b;
    }

    // The grids of the counts and exact parts a num reports at run time, as nums:
    // a grid number past 64 bits exists only at compile time,
    // a num holds any value of its grid in a raw sized from it.
    // index_grid: the notch indices 0 … step_count (a point's is the point 0).
    consteval grid index_grid(const grid& g)
    {
      const grid_int s{g.step_count()};
      if (s == grid_int{0})
        return grid{grid_number{0}};
      return grid{interval{grid_number{0}, grid_number{s}}, grid_number{1}};
    }

    // numerator_grid, denominator_grid: the parts of g's values in lowest terms.
    // Every denominator d is at most D = den_bound(g),
    // so a numerator v·d lies in [⌈Lower⌉, …] for Lower ≥ 0, else [⌈Lower·D⌉, …],
    // and up to ⌊Upper⌋ for Upper ≤ 0, else ⌊Upper·D⌋.
    // On an integer lattice (D = 1) that is g's interval. A point's parts are points.
    consteval grid denominator_grid(const grid& g)
    {
      if (g.Lower == g.Upper)
        return grid{grid_number{grid_denominator(g.Lower)}};
      const grid_int d{den_bound(g)};
      if (d == grid_int{1})
        return grid{grid_number{1}};
      return grid{interval{grid_number{1}, grid_number{d}}, grid_number{1}};
    }
    consteval grid numerator_grid(const grid& g)
    {
      const grid_number& lo{g.Lower};
      const grid_number& hi{g.Upper};
      if (lo == hi)
        return grid{grid_number{grid_numerator(lo)}};
      const grid_number d{den_bound(g)};
      const grid_number a{grid_round<round_mode::ceil>(lo >= 0 ? lo : lo * d)};
      const grid_number b{grid_round<round_mode::floor>(hi <= 0 ? hi : hi * d)};
      return grid{interval{a, b}, grid_number{1}};
    }

    // Whether I's raw is its value, an integer: a value raw, or an index raw counting from 0 in steps of 1.
    template <num_like I>
    inline constexpr bool raw_holds_value =
      integer_value_storage<I> || (index_storage<I> && !point_storage<I> && lower_of<I> == 0 && notch_of<I> == 1);

    // The num of N (a notch-1 integer grid) that holds the integer n, which the caller proves lies in N:
    // n itself on a value raw, n − Lower on an index raw. (Every caller returns a point result itself.)
    template <num_like N, typename I>
    constexpr N integer_num(const I& n) noexcept
    {
      static_assert(!point_storage<N>);
      if constexpr (value_storage<N>)
        return N::from_raw(raw_cast<N>(n), unsafe);
      else if constexpr (wide_integer<I>)
      {
        constexpr I lo{static_cast<I>(grid_numerator(lower_of<N>))};
        return N::from_raw(raw_cast<N>(n - lo), unsafe);
      }
      else
        return N::from_raw(raw_cast<N>(static_cast<std::uint64_t>(n) - static_cast<std::uint64_t>(lower_int64<N>)),
                           unsafe);
    }

    // Flags that are none or one rounding mode: what to<T>(…) takes.
    template <policy_flag F>
    concept rounding_only = F == none || F == round_toward_zero || F == round_half_away || F == round_floor
                         || F == round_ceil || F == round_half_even;

    // A value of T's twin under other flags (twin_with) as T, or an expected of it: the grid is one, the raw carries
    // over.
    template <num_like T, class V>
    constexpr auto twin_value(const V& v)
    {
      if constexpr (is_expected_v<V>)
        return v.transform([](const auto& x) { return twin_value<T>(x); });
      else
        return T::from_raw(v.raw(), unsafe);
    }

    // f on the numbers of a V that is no num, the units kept: apply(v, f). (Quantities: units/detail/quantity.hpp;
    // multivectors: units/geoalg.hpp.)
    template <class V>
    struct map_numbers;

    // T under a call's flags F over its own, for a result computed onto T: type, the same grid under those flags,
    // and back, that type's value (or an expected of it) as T. T may be the number of a result with a unit.
    template <class T, policy_flag F>
    struct store_twin;
    template <num_like T, policy_flag F>
    struct store_twin<T, F>
    {
      using type = with_flags_t<T, store_flags_of<T, F>>;
      template <class V>
      static constexpr auto back(const V& v)
      {
        if constexpr (is_expected_v<V>)
          return v.transform([](const auto& x) { return back(x); });
        else if constexpr (num_like<V>)
          return twin_value<T>(v);
        else
          return map_numbers<V>::apply(v, [](const auto& n) { return twin_value<T>(n); });
      }
    };

    // stored<T>(v): v stored into the num T under T's policy, past the constructors' gate:
    // the library's own store of a value whose fit it knows by other means
    // (a math result on its output grid, an index within range, raw memory read by an accessor).
    // A failure goes to T's policy, the error handler, as a precondition.
    template <num_like T, policy_flag F = policy_of<T>, typename V>
    [[nodiscard]] constexpr T stored(const V& v)
    {
      T r;
      assignment<T, V>::assign(r, v, make_policy<F>());
      return r;
    }
  } // namespace detail

  // num
  namespace detail
  {
    // Where a num keeps its raw.
    // A point (5_q, 0.1_q) holds its value in its type and stores nothing,
    // so its empty raw can sit in a public base:
    // that makes a point inside a structural type, a template argument (unit<"ftm", 1.8288_q * si::metre>).
    // Every other num keeps its raw private.
    template <class R>
    struct public_raw
    {
      [[no_unique_address]] R Raw;
    };
    template <class R, class Owner>
    class private_raw
    {
      friend Owner;
      [[no_unique_address]] R Raw;

    public:
      constexpr private_raw() = default;
      constexpr private_raw(R r) noexcept : Raw{r} {}
    };
    template <key K>
    using raw_holder = std::conditional_t<key_grid<K>.Lower == key_grid<K>.Upper,
                                          public_raw<raw_for_t<key_grid<K>>>,
                                          private_raw<raw_for_t<key_grid<K>>, id<K>>>;

    // Whether K's text reads and its grid is valid. A type that is fine (nearly every one) costs two checks of
    // values; only one that is not forms the static_asserts that say why, and their messages.
    template <key K>
    consteval bool well_formed()
    {
      if constexpr (!K.ok())
        static_assert(K.ok(), key_error<K>());
      else if constexpr (!key_grid<K>.valid())
        static_assert(grid::validate<key_grid<K>>());
      return true;
    }

    // The point V: its grid holds the value, so it stores nothing (a grid number past 64 bits works too).
    // The library's own computed points; code spells a literal 0.25_q, "2/3"_q, and a computed value std::cw<V>.
    template <auto V>
    inline constexpr auto point_v = id<key{grid{V}}>::from_raw({}, unsafe);
  } // namespace detail

  template <key Key>
  struct id : detail::raw_holder<Key>
  {
  private:
    // The grid and policy the key spells, as values (grid_of<T> and policy_of<T> outside).
    static constexpr grid        G{detail::key_grid<Key>};
    static constexpr policy_flag P{detail::key_policy<Key>};

  public:
    static_assert(detail::well_formed<Key>());
    static_assert(detail::key_spec<Key>.Unit.empty(),
                  "libq: a type with a unit is a quantity - include <q/units.hpp> before naming it");
    static_assert((P & ~detail::known_bits) == 0,
                  "libq: the policy holds bits no flag names - build it from the flags (clamp | round_floor)");
    static_assert(
      detail::rounding_modes(P) <= 1,
      "libq: the policy names two rounding modes - pick one (round_half_away, round_floor, round_ceil or "
      "round_half_even)");
    static_assert(!(P & clamp) || !(P & wrap), "clamp and wrap are mutually exclusive");

    using negated_type = id<key{-G, P & ~detail::cursor_marker}>; // −cursor is no cursor
    using raw_type     = detail::raw_for_t<G>;

  private:
    using holder = detail::raw_holder<Key>;
    using holder::Raw; // empty for a point grid

  public:
    // raw(): the access escape hatch, symmetric with from_raw.
    // The read overload works under every policy (read-only C interop: &std::as_const(b).raw()).
    // The mutable overload is gated to unsafe:
    // only a num that has opted out of every check can honestly hand out a writable storage handle;
    // writing an out-of-range raw elsewhere would make conversions lie, so it is a compile error.
    [[nodiscard]] constexpr const raw_type& raw() const noexcept { return Raw; }
    [[nodiscard]] constexpr raw_type& raw() noexcept
      requires(has_flag(P, unsafe))
    {
      return Raw;
    }

    // A default-constructed num is 0, or Lower on a grid without 0:
    // a value of the grid, as every other num holds.
    constexpr id()
      requires(!has_flag(P, detail::cursor_marker))
      : holder{detail::default_raw<id>} {}

    // A cursor starts at Lower: slot 0.
    constexpr id()
      requires(has_flag(P, detail::cursor_marker))
      : holder{detail::raw_from_offset<id>(std::uint64_t{0})} {}

  private:
    // from_raw's: the raw as given, without a default value first.
    constexpr id(detail::raw_tag, raw_type r) noexcept : holder{r} {}

    // The one store every constructor and assignment goes through, the same for every raw kind.
    template <detail::numeric A, typename Pol>
    constexpr void store_value(const A& value, Pol&& pol)
    {
      detail::assignment<id, A>::assign(*this, value, pol);
    }

    template <detail::numeric A>
    constexpr void store_value(const A& value)
    {
      store_value(value, make_policy<P>());
    }

  public:
    // (Raw starts at the default value: a store that fails leaves its target unchanged,
    // and a store that rounds a fine double starts from the destination's value,
    // which a constant expression may not read uninitialized. The optimizer drops the dead store.)
    // A store the grids prove (detail::store_proven) runs at run time.
    // A plain number they cannot prove (an int past the interval, a double, a rational) must be a constant:
    // the store is checked while compiling, and a run-time value does not compile;
    // store it with try_make, a policy with an error&, clamp, wrap or unsafe.
    // A num they cannot prove is deleted below (LIBQ_WHY_unproven).
    template <detail::numeric A>
      requires num_assignable<id, A, P> && detail::store_proven<id, A, P>
    constexpr id(A value) : holder{detail::default_raw<id>}
    {
      store_value(value);
    }
    template <detail::numeric A>
      requires num_assignable<id, A, P> && (!detail::store_proven<id, A, P>) && (!num_like<A>)
    consteval id(A value) : holder{detail::default_raw<id>}
    {
      store_value(value);
    }
    // A value computed while compiling, std::cw<V>: stored as its point is, T{std::cw<N>} as T{point}, while
    // compiling (the value is a constant). A one-shot flag may follow: T{std::cw<N>, clamp}.
    template <detail::constant_number C, class... Pol>
      requires(sizeof...(Pol) <= 1) && std::constructible_from<id, detail::point_of_t<C>, Pol...>
    consteval id(C, Pol&&... pol) : id(detail::point_of_t<C>{}, std::forward<Pol>(pol)...) {}

    // One-shot policy: a flag or make_policy<F>(ec) for this store.
    // Its rounding mode replaces the type's and its clamp or wrap the type's range handling
    // (detail::override_flags): T{v, clamp | round_ceil} saturates and rounds up whatever T declares.
    // The store runs on detail::twin_with<id, Pol>. If it reports an error (ec mode), the num keeps its default
    // value.
    template <detail::numeric A, detail::one_shot_policy Pol>
      requires detail::assignable_with<id, A, Pol> && detail::store_proven_with<id, A, Pol>
    constexpr id(A value, Pol&& pol) : holder{detail::default_raw<id>}
    {
      store_with(value, pol);
    }
    template <detail::numeric A, detail::one_shot_policy Pol>
      requires detail::assignable_with<id, A, Pol> && (!detail::store_proven_with<id, A, Pol>) && (!num_like<A>)
    consteval id(A value, Pol&& pol) : holder{detail::default_raw<id>}
    {
      store_with(value, pol);
    }
    template <num_like A, detail::one_shot_policy Pol>
      requires detail::assignable_with<id, A, Pol> && (!detail::store_proven_with<id, A, Pol>)
    id(A, Pol&&) = delete ("libq: the source's values may fall outside this grid, or off its notch, at run "
                               "time - store with clamp, wrap or a rounding mode, report with T::try_make(v) or "
                               "make_policy<F>(ec), or unsafe");

    // No error-code constructor:
    // a construction that can fail is try_make(value), which returns expected<num, error>.
    // This overload only turns id x(value, ec) into a readable error
    // (an error& would otherwise bind the Pol&& constructor above).
    template <detail::numeric A>
    id(A, error&) = delete ("id(value, error&) was removed: use `auto r = B::try_make(value);` "
                                "(expected<B, error>), or `b.on_error(ec) = value` to assign with an error code");

    // A std::expected is never stored implicitly:
    // check it and store *e, or use try_make(e), which passes its error on.
    // Construction, assignment and the compound assignments from an expected are deleted with that reason.
#define LIBQ_WHY_expected                                                                           \
  "libq: a std::expected is not stored implicitly - check it and store *e, or use T::try_make(e), " \
  "which passes its error on"
    template <detail::numeric A>
    id(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
    template <detail::numeric A>
    id& operator=(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
    template <detail::numeric A>
    id& operator+=(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
    template <detail::numeric A>
    id& operator-=(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
    template <detail::numeric A>
    id& operator*=(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
    template <detail::numeric A>
    id& operator/=(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
    template <detail::numeric A>
    id& operator%=(const std::expected<A, error>&) = delete (LIBQ_WHY_expected);
#undef LIBQ_WHY_expected

    // A character or a bool is no number: T{'5'} would store 53.
    template <detail::character_or_bool A, class... Pol>
    id(A, Pol&&...) = delete (LIBQ_WHY_character);
    template <detail::character_or_bool A>
    id& operator=(A) = delete (LIBQ_WHY_character);
    template <detail::character_or_bool A, class... Pol>
    static void try_make(A, Pol&&...) = delete (LIBQ_WHY_character);

    // A grid number, read at run time (residue r = N - 1;, where N - 1 is formed during compilation):
    // checked like any store, since its interval is not part of its type.
    // (Exactly a grid number: templates, so nothing converts to one.)
    template <std::same_as<grid_number> V>
    consteval id(const V& value) : holder{detail::default_raw<id>}
    {
      detail::assign_grid_number(*this, value, make_policy<P>());
    }
    template <std::same_as<grid_number> V, detail::one_shot_policy Pol>
      requires detail::reports_into_error<Pol>
    constexpr id(const V& value, Pol&& pol) : holder{detail::default_raw<id>}
    {
      store_with(value, pol);
    }
    template <std::same_as<grid_number> V, detail::one_shot_policy Pol>
      requires(!detail::reports_into_error<Pol>)
    consteval id(const V& value, Pol&& pol) : holder{detail::default_raw<id>}
    {
      store_with(value, pol);
    }
    // (x = N - 1 runs the constructor above, then the copy assignment.)

  private:
    // The one-shot store of the policy constructors: on detail::twin_with<id, Pol>, the same grid, so the raw
    // carries over.
    template <typename A, typename Pol>
    constexpr void store_with(const A& value, Pol& pol)
    {
      constexpr policy_flag O{detail::flags_with<id, Pol>};
      id<key{G, O}>         twin;
      if constexpr (std::same_as<A, grid_number>)
        detail::assign_grid_number(twin, value, detail::with_flags<O>(pol));
      else
        detail::assignment<id<key{G, O}>, A>::assign(twin, value, detail::with_flags<O>(pol));
      Raw = twin.raw();
    }

  public:
    // (A plain number the grids cannot prove assigns through the consteval constructor
    // and the copy assignment: a constant only.)
    template <detail::numeric B>
      requires num_assignable<id, B, P> && detail::store_proven<id, B, P>
    constexpr id& operator=(const B& other)
    {
      store_value(other);
      return *this;
    }

#define LIBQ_WHY_unproven                                                                                       \
  "libq: the source's values may fall outside this grid, or off its notch, at run time - store with clamp, "    \
  "wrap or a rounding mode (x.with(clamp) = v, T{v, clamp}), report with T::try_make(v), x.on_error(ec) = v " \
  "or x.on_error(f) = v, or opt out with unsafe"
    template <num_like A>
      requires num_assignable<id, A, P> && (!detail::store_proven<id, A, P>)
    id(A) = delete (LIBQ_WHY_unproven);
    template <num_like B>
      requires num_assignable<id, B, P> && (!detail::store_proven<id, B, P>)
    id& operator=(const B&) = delete (LIBQ_WHY_unproven);

    // A store that can never succeed is deleted, with the clause that fails:
    // a trait or requires probe sees it as ill-formed, and the error names the fix.
    // explain_assignable<To, From> prints the two grids.
#define LIBQ_WHY_disjoint                                                                       \
  "libq: the source's interval lies entirely outside this grid's, and the policy has no clamp " \
  "or wrap - widen the grid, or store with clamp or wrap (explain_assignable<To, From> prints both)"
#define LIBQ_WHY_notch                                                                                        \
  "libq: incompatible notches - the source's values miss this grid's notch; use x.with(round_toward_zero) " \
  "or a rounding policy (explain_assignable<To, From> prints both notches)"
    template <detail::numeric A>
      requires(!detail::assign_intervals_ok<id, A, P>)
    id(A) = delete (LIBQ_WHY_disjoint);
    template <detail::numeric A>
      requires(detail::assign_intervals_ok<id, A, P> && !detail::assign_notch_ok<id, A, P>)
    id(A) = delete (LIBQ_WHY_notch);
    template <detail::numeric B>
      requires(!detail::assign_intervals_ok<id, B, P>)
    id& operator=(const B&) = delete (LIBQ_WHY_disjoint);
    template <detail::numeric B>
      requires(detail::assign_intervals_ok<id, B, P> && !detail::assign_notch_ok<id, B, P>)
    id& operator=(const B&) = delete (LIBQ_WHY_notch);
#undef LIBQ_WHY_disjoint
#undef LIBQ_WHY_notch

    // Trusted construction from a storage-layout raw, no validation: the caller asserts r is a valid slot.
    // The entry point for tests, fast paths and same-grid raw transfer.
    [[nodiscard]] static constexpr id from_raw(raw_type r, decltype(unsafe)) noexcept
    {
      return id{detail::raw_tag{}, r};
    }
    // (Unchecked, so it says so.
    // A num is no raw either: an index would convert to its value and be read as one.)
    template <class X>
    static id from_raw(const X&) = delete ("from_raw is unchecked and says so: T::from_raw(r, unsafe) for a raw r "
                                               "(x.raw() of a num x); to store a value, T{v} or T::try_make(v)");
    template <num_like X>
    static id from_raw(const X&, decltype(unsafe)) = delete ("from_raw takes a raw, not a num: pass its raw "
                                                                 "(T::from_raw(x.raw(), unsafe)), or store it (T{x})");

    // Conversions:
    // - operator rational: implicit, lossless and exact.
    // - no operator double: a double is to<double>(), rounded once (static_cast<double>(x) names it).
    // - to<T>(): T where the grid proves the conversion total (no check is left),
    //   else expected<T, error> (overflow, rounding_error).
    // - to<T>(b): the free-function form, for generic code.
    // No implicit integer conversion:
    // it would narrow silently into a smaller builtin (int i = b;, unsigned char c = b;), the range escaping the type.
    // The exception is an index, a num whose every value is a non-negative integer
    // (id<"[0..479]">, id<"[3..11]">): it converts to each builtin integer that holds its whole grid,
    // which is what std::mdspan, std::array, std::span, std::vector and builtin arrays ask of an index
    // (m[i, j], a[i]).
    // Never narrowing, and never to bool, a character or a floating type:
    // those are deleted, as they would otherwise follow from the integer by a standard conversion.
    // (std::size_t is no template: a builtin subscript takes no other.)
    constexpr operator std::size_t() const noexcept
      requires(detail::index_converts<id, std::size_t>)
    {
      return static_cast<std::size_t>(detail::to_value(*this));
    }
    template <detail::index_integer T>
      requires(!std::same_as<T, std::size_t> && detail::index_converts<id, T>)
    constexpr operator T() const noexcept
    {
      return static_cast<T>(detail::to_value(*this));
    }
    template <class T>
      requires(std::is_arithmetic_v<T> && detail::index_converts<id, std::size_t>
               && !detail::index_converts<id, T>)
    operator T() const = delete ("libq: an index converts to the builtin integers that hold its whole grid - "
                                 "not to a smaller one, bool, a character or a floating type (x.to<T>(), x != 0)");

    // A floating point is read with to<double>(), which names its rounding.
    template <std::floating_point T>
      requires(!detail::index_converts<id, std::size_t>)
    explicit operator T() const = delete (
      "libq: read a floating point with x.to<double>() - the value rounded once");

    // Unavailable on a wide-index grid: its values outgrow the 64-bit rational
    // (compare it, or read it with to<T>()).
    constexpr operator detail::rational() const
      requires(detail::rational_readable<id>)
    {
      if constexpr (G.Lower == G.Upper)
        return G.Lower;
      else if constexpr (detail::value_storage<id>)
        return Raw;
      // A lattice the codec covers (a Q format among them) skips the generic path's three rational ops:
      // n/K reduced. It falls through to the rational path when a value times K could pass int64
      // (e.g. a Q16.16 × Q16.16 result).
      else if constexpr (detail::lattice_codec<id>.Ok)
        return detail::lattice_value(*this);
      else
      {
        // Raw·Notch can pass 64 bits on the way to a value that fits.
        const auto scaled{detail::try_mul(detail::rational{Raw}, detail::notch64<id>)};
        const auto value{scaled ? detail::try_add(*scaled, detail::lower64<id>) : scaled};
        if (value) [[likely]]
          return *value;
        if (const auto exact = detail::try_rational(detail::exact_of(*this)))
          return *exact;
        // (Not reached for a rational_readable grid; reported, as any overflow, rather than a bad_expected_access.)
        detail::raise(error::overflow, "value past the 64-bit rationals");
      }
    }

  private:
    // to<T>(Round) cannot fail: the grid lies within T's limits,
    // and every value is an integer or the call may round.
    template <std::integral T, policy_flag Round>
    static constexpr bool total_to =
      !(lower_of<id> < grid_number{std::numeric_limits<T>::min()})
      && !(upper_of<id> > grid_number{std::numeric_limits<T>::max()})
      && (detail::integer_lattice<id> || Round != detail::none || has_flag(P, detail::snap));

  public:
    // to<T>(): scalar extraction (rational::to<T>, extended to signed and floating point).
    // Like /, the type says whether it can fail:
    // a plain T where the grid proves the conversion total (total_to, and every floating T),
    // else std::expected<T, error> with error::overflow (out of T's range, a negative value into an unsigned T too)
    // or error::rounding_error.
    // Rounding needs permission, as for a store:
    // a fractional value rounds by Round, else by this type's rounding mode.
    // Bounds the grid already satisfies are not checked.
    template <std::integral T, class... Pol>
      requires detail::optional_flags<Pol...> && detail::rounding_only<detail::flags_of<Pol...>>
    [[nodiscard]] constexpr std::conditional_t<total_to<T, detail::flags_of<Pol...>>, T, std::expected<T, error>>
    to(Pol&&...) const
    {
      constexpr policy_flag Round{detail::flags_of<Pol...>};
      using lim = std::numeric_limits<T>;
      constexpr bool               check_lo{lower_of<id> < grid_number{lim::min()}};
      constexpr bool               check_hi{upper_of<id> > grid_number{lim::max()}};
      constexpr bool               rounds{Round != detail::none || has_flag(P, detail::snap)};
      constexpr detail::round_mode mode{detail::rounding_of(Round != detail::none ? Round : P)};
      if constexpr (detail::integer_lattice<id> && !check_lo && !check_hi && detail::values_fit_int64<id>)
        return static_cast<T>(detail::to_value(*this));
      else if constexpr (detail::integer_lattice<id> && detail::values_fit_int64<id>)
      {
        // An integer in int64: two compares at most.
        // (A limit that is checked lies inside the grid's interval, so it fits int64.)
        const std::int64_t v{detail::to_value(*this)};
        if constexpr (check_lo)
          if (v < static_cast<std::int64_t>(lim::min()))
            return std::unexpected{error::overflow};
        if constexpr (check_hi)
          if (v > static_cast<std::int64_t>(lim::max()))
            return std::unexpected{error::overflow};
        return static_cast<T>(v);
      }
      else if constexpr (detail::wide_valued<id>) // round first: -0.5 → unsigned is 0 when truncating
      {
        const auto f{detail::exact_of(*this)};
        const auto q{detail::rounded_div_exact<mode>(f.Num, f.Den)};
        if constexpr (!rounds && !detail::integer_lattice<id>)
          if (!q.Exact)
            return std::unexpected{error::rounding_error};
        const auto t{q.Quot};
        if constexpr (check_lo)
          if (t < decltype(t){lim::min()})
            return std::unexpected{error::overflow};
        if constexpr (check_hi)
          if (t > decltype(t){lim::max()})
            return std::unexpected{error::overflow};
        return static_cast<T>(t);
      }
      else if constexpr (detail::lattice_codec<id>.Ok)
      {
        // A lattice (a Q format among them): the value is (slot·S + M)/K, one division by the constant K
        // (no fraction to reduce).
        constexpr std::int64_t K{detail::lattice_codec<id>.K};
        const std::int64_t     n{detail::lattice_numerator(*this)};
        std::int64_t           t{n / K};
        if (const std::int64_t r{n % K}; r != 0)
        {
          if constexpr (!rounds)
            return std::unexpected{error::rounding_error};
          const std::uint64_t ar{static_cast<std::uint64_t>(r < 0 ? -r : r)};
          if (detail::rounds_away(mode,
                                  r < 0,
                                  detail::classify_remainder(mode, ar, static_cast<std::uint64_t>(K)),
                                  (t & 1) != 0))
            t += r < 0 ? -1 : 1;
        }
        if constexpr (check_lo)
          if (t < static_cast<std::int64_t>(lim::min()))
            return std::unexpected{error::overflow};
        if constexpr (check_hi)
          if (t > static_cast<std::int64_t>(lim::max()))
            return std::unexpected{error::overflow};
        return static_cast<T>(t);
      }
      else
      {
        const auto v{detail::as_rational(*this)};
        const auto t{detail::round_to_integral(v, mode)};
        if constexpr (!rounds && !detail::integer_lattice<id>)
          if (t != v)
            return std::unexpected{error::rounding_error};
        if constexpr (check_lo)
          if (t < detail::rational{lim::min()})
            return std::unexpected{error::overflow};
        if constexpr (check_hi)
          if (t > detail::rational{lim::max()})
            return std::unexpected{error::overflow};
        if constexpr (detail::wide_builtin<T>) // a value to 2^64 − 1: past int64
          return static_cast<T>(t);
        else
          return static_cast<T>(detail::signed_numerator(t));
      }
    }

    // Rounded once to T's digits: a floating point wider than double (long double) from the exact value;
    // a narrower one (float) through the double, unless that double is a tie between two Ts.
    // Total: a plain T.
    template <std::floating_point T>
    [[nodiscard]] constexpr T to() const
    {
      if constexpr (detail::wide_float<T>)
        return detail::nearest_float<T>(detail::exact_of(*this));
      else if constexpr (sizeof(T) < sizeof(double) && detail::double_exact<G>)
        return static_cast<T>(detail::as_double(*this)); // the double is exact: one rounding
      else if constexpr (sizeof(T) < sizeof(double))
      {
        const double d{detail::as_double(*this)};
        if (detail::narrow_midpoint<T>(d)) [[unlikely]]
          return detail::exact_float<T>(*this);
        return static_cast<T>(d);
      }
      else
        return static_cast<T>(detail::as_double(*this));
    }
    template <class T, policy_flag Round>
    void to() const = delete (LIBQ_WHY_flag_argument);

  public:
    // numerator(), denominator(): the exact value in lowest terms
    // (the sign on the numerator, the denominator positive),
    // each a num on the integers that holds every such part of this grid's values
    // (numerator_grid, denominator_grid): 3 and 16 for 0.1875 on {{0, 1}, per<16>}.
    // On an integer lattice the numerator is the value and the denominator the point 1.
    // Read a builtin with .to<T>().
    [[nodiscard]] constexpr auto numerator() const
    {
      using N = id<key{detail::numerator_grid(G)}>;
      if constexpr (detail::point_storage<N>)
        return N::from_raw({}, unsafe);
      else if constexpr (detail::numerator_grid(G) == G)
        return N::from_raw(Raw, unsafe); // the value itself, on the same grid
      else if constexpr (detail::fraction_fits_int64<id>)
        return detail::integer_num<N>(fraction().first);
      else
        return detail::integer_num<N>(detail::reduced_exact(*this).Num);
    }
    [[nodiscard]] constexpr auto denominator() const
    {
      using D = id<key{detail::denominator_grid(G)}>;
      if constexpr (detail::point_storage<D>)
        return D::from_raw({}, unsafe);
      else if constexpr (detail::fraction_fits_int64<id>)
        return detail::integer_num<D>(fraction().second);
      else
        return detail::integer_num<D>(detail::reduced_exact(*this).Den);
    }

    // step(): the notch index (value − Lower)/Notch, 0 … step_count_of<T>, as a step_t<T>:
    // run-time counting on any grid, past 2^64 points too.
    // Its raw has this raw's type, so on an index raw it is a copy; on a value raw, one subtraction.
    // T::from_step(i) goes back.
    [[nodiscard]] constexpr auto step() const noexcept
      requires(!detail::continuous_grid(G))
    {
      using I = id<key{detail::index_grid(G)}>;
      if constexpr (detail::point_storage<id>)
        return I::from_raw({}, unsafe);
      else if constexpr (detail::index_storage<id>)
      {
        static_assert(std::same_as<typename I::raw_type, raw_type>);
        return I::from_raw(Raw, unsafe);
      }
      else
        return I::from_raw(detail::raw_cast<I>(detail::raw_offset<id>(Raw)), unsafe);
    }

#define LIBQ_WHY_step_of "libq: step() counts notches - a continuous grid has none to count"
    auto step() const
      requires(G.Notch == 0 && G.Lower != G.Upper)
    = delete (LIBQ_WHY_step_of);
#undef LIBQ_WHY_step_of

  private:
    // Lower + i·Notch, exactly, as a num (a point counts in steps of 1, so only index 0 lands on it).
    template <num_like I>
    static constexpr auto step_value(const I& i)
    {
      constexpr grid_number unit_value{G.Notch != 0 ? G.Notch : grid_number{1}};
      return detail::point_v<G.Lower> + i * detail::point_v<unit_value>;
    }
    // A builtin index as the num on its type's range.
    template <std::integral T>
    static constexpr auto as_step_num(T n)
    {
      return detail::lifted_t<T>{n};
    }

  public:
    // from_step(i): the value with notch index i, Lower + i·Notch, step()'s inverse.
    // i is a num on the integers (or a builtin integer).
    // Plain when every value of i is an index of T (0 … step_count_of<T>), a raw copy;
    // else a store checked by T's policy, or by a one-shot policy
    // (clamp saturates at the ends, wrap folds onto the indices).
    template <num_like I>
      requires detail::integer_lattice<I> && (!detail::continuous_grid(G))
    // (A step that may fall outside 0 … step_count: a std::expected.)
    [[nodiscard]] static constexpr auto from_step(const I& i)
    {
      constexpr bool within{lower_of<I> >= 0 && upper_of<I> <= G.step_count()};
      if constexpr (!within)
        return try_make(step_value(i));
      else if constexpr (detail::point_storage<id>)
        return from_raw({}, unsafe);
      else if constexpr (detail::index_storage<id> && detail::raw_holds_value<I>)
        return from_raw(detail::raw_cast<id>(i.raw()), unsafe);
      else if constexpr (!detail::wide_index_storage<id> && detail::values_fit_int64<I>)
        return from_raw(detail::raw_from_offset<id>(detail::to_value(i)), unsafe);
      else
        return detail::stored<id>(step_value(i));
    }
    template <num_like I, detail::one_shot_policy Pol>
      requires detail::integer_lattice<I> && (!detail::continuous_grid(G))
    [[nodiscard]] static constexpr auto from_step(const I& i, Pol&& pol)
    {
      using V = decltype(step_value(i));
      if constexpr (detail::store_proven_with<id, V, Pol>)
        return id{step_value(i), std::forward<Pol>(pol)};
      else
        return detail::try_store<id, detail::flags_with<id, Pol>>(
          [&](id& r, auto&& ec_pol) { r = id{step_value(i), ec_pol}; });
    }
#define LIBQ_WHY_from_index \
  "libq: from_step(i) takes a notch index - a num on the integers (step_t<T>, 3_q) or a builtin integer"
    template <num_like I>
      requires(!detail::integer_lattice<I>)
    static id from_step(const I&) = delete (LIBQ_WHY_from_index);
    template <num_like I, typename Pol>
      requires(!detail::integer_lattice<I>)
    static id from_step(const I&, Pol&&) = delete (LIBQ_WHY_from_index);
#undef LIBQ_WHY_from_index
    template <std::integral T>
      requires(!detail::continuous_grid(G))
    [[nodiscard]] static constexpr auto from_step(T i)
    {
      // A builtin step: compare it with the step count, then it is the slot.
      if constexpr (!detail::point_storage<id> && !detail::wide_index_storage<id>
                    && detail::values_fit_int64<id>
                    && std::same_as<decltype(from_step(as_step_num(i))), std::expected<id, error>>)
      {
        if (std::cmp_less(i, 0) || std::cmp_greater(i, detail::max_index_of<id>)) [[unlikely]]
          return std::expected<id, error>{std::unexpect, error::overflow};
        return std::expected<id, error>{from_raw(detail::raw_from_offset<id>(static_cast<std::uint64_t>(i)),
                                                     unsafe)};
      }
      else
        return from_step(as_step_num(i));
    }
    template <std::integral T, detail::one_shot_policy Pol>
      requires(!detail::continuous_grid(G))
    [[nodiscard]] static constexpr auto from_step(T i, Pol&& pol)
    {
      return from_step(as_step_num(i), std::forward<Pol>(pol));
    }

  private:
    // The reduced exact value as {numerator, positive denominator}.
    // Integer grids need no division; the others reduce as operator rational does.
    constexpr std::pair<std::int64_t, std::int64_t> fraction() const
      requires detail::fraction_fits_int64<id>
    {
      if constexpr (detail::integer_storage<id> && detail::integer_lattice<id>)
        return {detail::to_value(*this), 1};
      else
      {
        auto r{detail::as_rational(*this)};
        return {signed_numerator(r), static_cast<std::int64_t>(detail::abs_den(r.Den))};
      }
    }

  public:
    // The integer reductions (floor, ceil, round, trunc) and abs are free functions in q::math:
    // q::math::floor(b) (the output deduced) or q::math::floor<Out>(b).
    // There is deliberately no member alias: one spelling, in <q/math.hpp>.

    // +x is x, as for a builtin number (and a quantity's +q).
    [[nodiscard]] constexpr id operator+() const noexcept { return *this; }

    [[nodiscard]] constexpr negated_type operator-() const
    {
      negated_type neg;
      if constexpr (detail::point_storage<id>)
        neg = negated_type::from_raw({}, unsafe); // −point is a point: no raw
      else if constexpr (!detail::notched<id>) // continuous: the raw is the value
        neg = negated_type::from_raw(-(Raw), unsafe);
      else
      {
        // Integer raws: the negated value index is −J (wide_value.hpp), in int64 when the bounds allow,
        // else by wrapping. Index storage on both sides counts the slot from the opposite end instead.
        using W = detail::index_work_t<negated_type, id, G.Notch, id, G.Notch>;
        if constexpr (detail::index_storage<id> && detail::index_storage<negated_type>)
        {
          constexpr W count{static_cast<W>(G.step_count())};
          neg = negated_type::from_raw(static_cast<detail::raw_t<negated_type>>(count - static_cast<W>(Raw)), unsafe);
        }
        else
          neg = detail::from_value_index<negated_type>(W{0} - detail::value_index<W>(*this));
      }
      return neg;
    }

    // with(clamp): the flags of one operation, over the type's own.
    // On an lvalue it returns a policy_ref holding *this by reference,
    // so b.with(clamp) = x writes back into b (and it is cheap for the common immediate use).
    // On an rvalue receiver it returns a policy_buffer that owns the moved-in value,
    // so a snapped temporary survives being returned or stored (return (a*b).with(round_toward_zero);):
    // no dangling.
    template <typename Self, detail::store_flags Pol>
    [[nodiscard]] constexpr auto with(this Self&& self, Pol&&)
    {
      auto pol{make_policy<policy_of<Pol>>()};
      if constexpr (std::is_lvalue_reference_v<Self>)
        return detail::policy_ref<id, decltype(pol)>{self, pol, {}};
      else
        return detail::policy_buffer<id, decltype(pol)>{std::move(self), pol, {}};
    }
    template <policy_flag F>
    void with() const = delete (LIBQ_WHY_flag_argument);

    // on_error(ec): a failure of this operation sets ec (the first one is kept) and leaves the value;
    // on_error(set) adds the failure's code to an error_set; a flag may follow, on_error(ec, round_floor).
    template <class... Pol>
      requires detail::optional_flags<Pol...>
    [[nodiscard]] constexpr auto on_error(error& ec, Pol&&...)
    {
      auto pol{make_policy<detail::flags_of<Pol...>>(ec)};
      return detail::policy_ref<id, decltype(pol)>{*this, pol, {}};
    }
    template <class... Pol>
      requires detail::optional_flags<Pol...>
    [[nodiscard]] constexpr auto on_error(error_set& set, Pol&&...)
    {
      auto pol{make_policy<detail::flags_of<Pol...>>(set)};
      return detail::policy_ref<id, decltype(pol)>{*this, pol, {}};
    }
    template <policy_flag F, class E>
    void on_error(E&) = delete (LIBQ_WHY_flag_argument);

  private:
    // The shared builder of the single-action hooks below:
    // it merges the tag's implied policy flag, then returns a policy_ref bound to *this carrying the tagged action.
    // Each on_* hook is a thin wrapper that fixes the tag.
    template <template <class> class Tag, typename A>
    [[nodiscard]] constexpr auto make_action_ref(A&& action)
    {
      using tag = Tag<std::remove_cvref_t<A>>;
      auto pol{make_policy<detail::implied_flags<tag>>()};
      return detail::policy_ref<id, decltype(pol), tag>{*this, pol, tag{std::forward<A>(action)}};
    }

  public:
    template <typename A>
    [[nodiscard]] constexpr auto on_wrap(A&& a)
    {
      return make_action_ref<detail::on_wrap_t>(std::forward<A>(a));
    }
    template <typename A>
    [[nodiscard]] constexpr auto on_clamp(A&& a)
    {
      return make_action_ref<detail::on_clamp_t>(std::forward<A>(a));
    }
    // on_error(f): f(x, error, message) hears of a failure (the error& form above records it instead).
    template <typename A>
      requires(!std::same_as<std::remove_cvref_t<A>, error> && !std::same_as<std::remove_cvref_t<A>, error_set>)
    [[nodiscard]] constexpr auto on_error(A&& a)
    {
      return make_action_ref<detail::on_error_t>(std::forward<A>(a));
    }

  private:
    // Raw-space fast paths of += and -=.
    // Each adds a delta to the raw: a compile-time constant (point rhs), or ±rhs raw plus a constant bias.
    // With equal notches, raw(v_l ± v_r) = raw_l ± (raw_r + bias):
    // the bias is Lower/Notch of an index-raw rhs (its raw is Lower-relative), else 0.
    // - point_delta<R>: rhs is one whole number of notches, the delta.
    // - raw_add_ok<R>: rhs raw adds or subtracts with that bias.
    // The add runs in raw_work_t, sized from the raw and delta ranges:
    // int64 for every grid within int64, a wide_int beyond, never overflowing.
    template <num_like R>
    static constexpr bool point_delta_ok =
      detail::notched<id> && detail::point_grid<R> && detail::grid_divides_evenly(lower_of<R>, notch_of<id>);

    // (R anchored: its Lower is a whole number of notches, the bias; then both raws are integers.)
    template <num_like R>
    static constexpr bool raw_add_ok =
      detail::notched<id> && notch_of<id> == notch_of<R> && !detail::point_storage<R> && detail::anchored<R>;

    template <num_like R>
    static constexpr detail::grid_int point_delta = detail::exact_quotient(lower_of<R>, notch_of<id>);
    template <num_like R>
    static constexpr detail::grid_int add_bias = []
    {
      if constexpr (detail::index_storage<R>)
        return detail::slot_base<R>;
      else
        return detail::grid_int{0};
    }();

    // Work type of a raw-space add whose delta lies in [Dlo, Dhi]:
    // it holds every raw of this grid, the delta, the new raw (in [raw_lo + Dlo, raw_hi + Dhi]),
    // the wrap range raw_hi − raw_lo + 1 and the new raw's offset from raw_lo (wrap divides it),
    // so the add cannot overflow. int64 for every grid within int64.
    template <detail::grid_int Dlo, detail::grid_int Dhi>
    static constexpr int raw_work_bits = []
    {
      using W = detail::grid_int;
      constexpr W lo{detail::raw_lo_exact<id>}, hi{detail::raw_hi_exact<id>};
      return detail::signed_value_bits({lo, hi, Dlo, Dhi, lo + Dlo, hi + Dhi, hi - lo + W{1}, hi - lo + Dhi});
    }();
    template <detail::grid_int Dlo, detail::grid_int Dhi>
    using raw_work_t = detail::work_int_t<raw_work_bits<Dlo, Dhi>>;

    // Work type of the raw delta ±(rhs.raw() + bias) itself: it holds R's raws, their negations and the bias,
    // so neither step overflows before the delta (in raw_work_t's range) is formed.
    template <num_like R>
    using delta_work_t = detail::work_int_t<detail::signed_value_bits({detail::raw_lo_exact<R>,
                                                                       detail::raw_hi_exact<R>,
                                                                       -detail::raw_lo_exact<R>,
                                                                       -detail::raw_hi_exact<R>,
                                                                       add_bias<R>,
                                                                       -add_bias<R>,
                                                                       detail::raw_lo_exact<R> + add_bias<R>,
                                                                       detail::raw_hi_exact<R> + add_bias<R>,
                                                                       -detail::raw_lo_exact<R> - add_bias<R>,
                                                                       -detail::raw_hi_exact<R> - add_bias<R>})>;

    // A compound op's constraint: its binary op's result (an expected's value) assigns to this type,
    // so requires { x op= y; } is honest.
    template <typename Result>
    static constexpr bool compound_assignable = num_assignable<id, detail::unwrap_t<Result>, P>;
    // ... and the grids prove the store back (detail::store_proven):
    // the result's values fit this grid, or the policy clamps, wraps or is unsafe.
    template <typename Result>
    static constexpr bool compound_proven = detail::store_proven<id, detail::unwrap_t<Result>, P>;
    // A divisor whose grid holds 0 under a checked policy:
    // /= and %= need a channel for it (on_error(ec) or an on_error hook), or unsafe on either operand.
    template <num_like R>
    static constexpr bool zero_divisor_possible =
      detail::is_checked(P | policy_of<R>) && grid_of<R>.representable(grid_number{0});

    template <num_like R>
    using sum_t = decltype(std::declval<const id&>() + std::declval<const R&>());
    template <num_like R>
    using difference_t = decltype(std::declval<const id&>() - std::declval<const R&>());
    template <num_like R>
    using product_t = decltype(std::declval<const id&>() * std::declval<const R&>());
    template <num_like R>
    using quotient_t = decltype(std::declval<const id&>() / std::declval<const R&>());
    template <num_like R>
    using remainder_t = decltype(mod(std::declval<const id&>(), std::declval<const R&>(), make_policy<P>()));

  public:
    template <num_like R>
      requires(point_delta_ok<R> || raw_add_ok<R> || compound_assignable<sum_t<R>>) && compound_proven<sum_t<R>>
    constexpr id& operator+=(const R& rhs)
    {
      // A point rhs (1_q, std::cw<v>, ++) whose value is a whole number of this grid's notches:
      // the raw delta is a compile-time constant and the raw encoding cancels every Lower term
      // (raw(v+d) = raw(v) + d/Notch for index and value raws alike), so this compiles to one integer add.
      if constexpr (point_delta_ok<R>)
        return add_point<R>();
      else if constexpr (raw_add_ok<R>)
        return add_raw<false>(rhs);
      else
        return assign_op_result(*this + rhs);
    }

  private:
    // Whether a raw delta in [lo, hi] moves a raw at most one period past either limit:
    // a wrap is then one add or subtract, not a modulo.
    static consteval bool one_period(const detail::grid_int& lo, const detail::grid_int& hi)
    {
      const detail::grid_int period{detail::raw_hi_exact<id> - detail::raw_lo_exact<id> + detail::grid_int{1}};
      return !(lo < -period) && !(period < hi);
    }

    // Store a raw computed by the raw-space fast paths of += and -=, in their work type W.
    // Under clamp, wrap or checked an out-of-range raw is clamped, wrapped or reported.
    // Near: the delta is within one period (one_period).
    template <detail::raw_integer W, bool Near = false>
    constexpr id& store_raw(W new_raw)
    {
      constexpr W lo{static_cast<W>(detail::raw_lo_exact<id>)};
      constexpr W hi{static_cast<W>(detail::raw_hi_exact<id>)};
      if constexpr (detail::range_handled(P))
        if (new_raw < lo || new_raw > hi)
        {
          if constexpr (P & clamp)
            new_raw = new_raw < lo ? lo : hi;
          else if constexpr ((P & wrap) && Near)
            new_raw = new_raw < lo ? new_raw + (hi - lo + W{1}) : new_raw - (hi - lo + W{1});
          else if constexpr (P & wrap)
            new_raw = lo + detail::floor_divmod(new_raw - lo, hi - lo + W{1}).Rem;
          else
          {
            make_policy<P>().report(error::overflow);
            return *this;
          }
        }
      Raw = static_cast<raw_type>(new_raw);
      return *this;
    }

    // The raw-space fast paths of += and -= (and of a cursor's ++ and --):
    // a point S adds its constant delta; an equal-notch rhs adds or (Minus) subtracts its raw plus the bias.
    template <num_like S>
    constexpr id& add_point()
    {
      using W = raw_work_t<point_delta<S>, point_delta<S>>;
      constexpr W delta{static_cast<W>(point_delta<S>)};
      return store_raw<W, one_period(point_delta<S>, point_delta<S>)>(static_cast<W>(Raw) + delta);
    }
    template <bool Minus, num_like R>
    constexpr id& add_raw(const R& rhs)
    {
      // The delta's range: R's raws plus the bias, negated for Minus.
      constexpr detail::grid_int plus_lo{detail::raw_lo_exact<R> + add_bias<R>};
      constexpr detail::grid_int plus_hi{detail::raw_hi_exact<R> + add_bias<R>};
      constexpr detail::grid_int lo{Minus ? -plus_hi : plus_lo}, hi{Minus ? -plus_lo : plus_hi};
      using W = raw_work_t<lo, hi>;
      using D = delta_work_t<R>;
      constexpr D bias{static_cast<D>(add_bias<R>)};
      const D     delta{static_cast<D>(rhs.raw()) + bias};
      return store_raw<W, one_period(lo, hi)>(static_cast<W>(Raw) + static_cast<W>(Minus ? -delta : delta));
    }

    // Compound assignment helpers: each operator body keeps to its own arithmetic shape.
    // An expected result (/ and % by a grid that holds 0) holds a value here:
    // its only error is the zero divisor, which /= and %= report first.
    template <typename Result>
    constexpr id& assign_op_result(const Result& r)
    {
      if constexpr (detail::expected_like<Result>)
        *this = *r;
      else
        *this = r;
      return *this;
    }

  public:
    // A rational has no grid, like an int or a double:
    // a compound assign takes a num (x += 0.5_q, x += "1/3"_q), as the binary operators do
    // (arithmetic.hpp deletes num ⋈ rational the same way).
#define LIBQ_NO_RATIONAL_ASSIGN(op)                         \
  template <std::same_as<detail::rational> A>               \
  id& operator op(const A&) = delete (LIBQ_WHY_rational);
    LIBQ_NO_RATIONAL_ASSIGN(+=)
    LIBQ_NO_RATIONAL_ASSIGN(-=)
    LIBQ_NO_RATIONAL_ASSIGN(*=)
    LIBQ_NO_RATIONAL_ASSIGN(/=)
    LIBQ_NO_RATIONAL_ASSIGN(%=)
#undef LIBQ_NO_RATIONAL_ASSIGN

    template <num_like R>
      requires(raw_add_ok<R> || compound_assignable<difference_t<R>>) && compound_proven<difference_t<R>>
    constexpr id& operator-=(const R& rhs)
    {
      if constexpr (raw_add_ok<R>)
        return add_raw<true>(rhs);
      else
        return *this += (-rhs);
    }

    template <num_like R>
      requires compound_assignable<product_t<R>> && compound_proven<product_t<R>>
    constexpr id& operator*=(const R& rhs)
    {
      return assign_op_result(*this * rhs);
    }

    // The outer zero check is semantic, not redundant:
    // the binary a / b yields an error value on a zero divisor (expected vocabulary),
    // so the compound form's report comes from here. (Measured perf-neutral to remove.)
    // (Under unsafe on either operand a zero divisor is a precondition: /= 0 leaves the value.)
    template <num_like R>
      requires compound_assignable<quotient_t<R>> && compound_proven<quotient_t<R>> && (!zero_divisor_possible<R>)
    constexpr id& operator/=(const R& rhs)
    {
      if (rhs == 0)
        return *this;
      // (A store into this type: its rounding mode divides on the native grids;
      // any other quotient is exact, and the store rounds it once onto this type's own lattice.)
      if constexpr (has_flag(P, detail::snap) && detail::division<id, R, P>::native_div)
        return assign_op_result(div(*this, rhs, make_policy<P>()));
      else
        return assign_op_result(*this / rhs);
    }

    template <num_like R>
      requires compound_assignable<remainder_t<R>> && compound_proven<remainder_t<R>> && (!zero_divisor_possible<R>)
    constexpr id& operator%=(const R& rhs)
    {
      if (rhs == 0)
        return *this;
      return assign_op_result(mod(*this, rhs, make_policy<P>()));
    }

    // A compound assignment the grids cannot prove is deleted with the fix.
    template <num_like R>
      requires(point_delta_ok<R> || raw_add_ok<R> || compound_assignable<sum_t<R>>) && (!compound_proven<sum_t<R>>)
    id& operator+=(const R&) = delete (LIBQ_WHY_unproven);
    template <num_like R>
      requires(raw_add_ok<R> || compound_assignable<difference_t<R>>) && (!compound_proven<difference_t<R>>)
    id& operator-=(const R&) = delete (LIBQ_WHY_unproven);
    template <num_like R>
      requires compound_assignable<product_t<R>> && (!compound_proven<product_t<R>>)
    id& operator*=(const R&) = delete (LIBQ_WHY_unproven);
    template <num_like R>
      requires compound_assignable<quotient_t<R>> && (!compound_proven<quotient_t<R>>)
    id& operator/=(const R&) = delete (LIBQ_WHY_unproven);
    template <num_like R>
      requires compound_assignable<remainder_t<R>> && (!compound_proven<remainder_t<R>>)
    id& operator%=(const R&) = delete (LIBQ_WHY_unproven);
#define LIBQ_WHY_zero                                                                                         \
  "libq: the divisor's grid holds 0 - report it with x.on_error(ec) /= d (or a hook, x.on_error(f)), divide " \
  "with div(x, d) (a std::expected), or give the divisor a grid without 0"
    template <num_like R>
      requires compound_assignable<quotient_t<R>> && compound_proven<quotient_t<R>> && zero_divisor_possible<R>
    id& operator/=(const R&) = delete (LIBQ_WHY_zero);
    template <num_like R>
      requires compound_assignable<remainder_t<R>> && compound_proven<remainder_t<R>> && zero_divisor_possible<R>
    id& operator%=(const R&) = delete (LIBQ_WHY_zero);
#undef LIBQ_WHY_zero

    // ++ and -- move one notch: they add the point num of ±Notch through the num_like +=
    // (which has the raw-level integer fast path) instead of the rational round-trip
    // (~30× the instructions on an integer grid).
    // On a notch-1 grid that is ±1; on a cursor, one step.
    // ++ and -- store like +=: on a checked grid without clamp or wrap the step may leave the interval,
    // so they are deleted there (step with x.on_error(ec) += 1_q, or iterate with a cursor).
    // A cursor steps one past its last value to its end;
    // stepping past the end is a precondition, reported to the error handler.
  private:
    // (Templates: a type that never steps does not form the point's type.)
    enum class step_way { up, down };
    template <step_way W>
    using step_point = id<key{grid{W == step_way::up ? G.Notch : -G.Notch}}>;
    static constexpr bool is_cursor = has_flag(P, detail::cursor_marker);
    template <step_way W>
    static constexpr bool step_proven = is_cursor || compound_proven<sum_t<step_point<W>>>;

  public:
    constexpr id& operator++()
      requires(G.Notch != 0 && step_proven<step_way::up>)
    {
      if constexpr (is_cursor)
        return add_point<step_point<step_way::up>>();
      else
        return *this += detail::point_v<G.Notch>;
    }
    constexpr id operator++(int)
      requires(G.Notch != 0 && step_proven<step_way::up>)
    {
      id t{*this};
      ++*this;
      return t;
    }
    constexpr id& operator--()
      requires(G.Notch != 0 && step_proven<step_way::down>)
    {
      if constexpr (is_cursor)
        return add_point<step_point<step_way::down>>();
      else
        return *this += detail::point_v<-G.Notch>;
    }
    constexpr id operator--(int)
      requires(G.Notch != 0 && step_proven<step_way::down>)
    {
      id t{*this};
      --*this;
      return t;
    }
    // The steps deleted with the reason: up and down are the conditions of ++ and --.
#define LIBQ_STEPS_DELETED(up, down, why)            \
  id& operator++() requires(up) = delete (why);      \
  id  operator++(int) requires(up) = delete (why);   \
  id& operator--() requires(down) = delete (why);    \
  id  operator--(int) requires(down) = delete (why);
    LIBQ_STEPS_DELETED(G.Notch != 0 && !step_proven<step_way::up>, G.Notch != 0 && !step_proven<step_way::down>,
                         "libq: ++ and -- may step out of this grid - use a clamp or wrap type, x.on_error(ec) += "
                         "1_q, x.on_error(f) += 1_q, or iterate with a cursor")
    LIBQ_STEPS_DELETED(G.Notch == 0, G.Notch == 0,
                         "libq: ++ and -- step one notch - a grid without a notch has none to step")
#undef LIBQ_STEPS_DELETED
#undef LIBQ_WHY_unproven

    // *t: a cursor's value without the end, so a cursor is its own iterator and end(t) its sentinel.
    // At the end it reports out of range.
    [[nodiscard]] constexpr auto operator*() const
      requires(has_flag(P, detail::cursor_marker))
    {
      // Past the end is a precondition: the policy reports it to the handler.
      using value_t = detail::cursor_value_t<id>;
      value_t v;
      detail::assignment<value_t, id>::assign(v, *this, make_policy<policy_of<value_t>>());
      return v;
    }

    // try_make(value), try_make(value, clamp): the constructors' store under this type's policy, or the call's flags
    // over it, with the failure as the error. An expected value passes its error on, so fallible steps chain.
    template <detail::numeric A, class... Pol>
      requires detail::optional_flags<Pol...> && num_assignable<id, A, detail::flags_of<Pol...>>
    [[nodiscard]] static constexpr std::expected<id, error> try_make(A value, Pol&&...)
    {
      return detail::try_store<id, detail::store_flags_of<id, detail::flags_of<Pol...>>>(
        [&](id& r, auto&& pol) { r.store_value(value, pol); });
    }
    template <detail::numeric A, class... Pol>
      requires detail::optional_flags<Pol...> && num_assignable<id, A, detail::flags_of<Pol...>>
    [[nodiscard]] static constexpr std::expected<id, error> try_make(const std::expected<A, error>& value, Pol&&...)
    {
      return value.and_then([](const A& a) { return try_make(a, make_policy<detail::flags_of<Pol...>>()); });
    }
    template <std::same_as<grid_number> V, class... Pol>
      requires detail::optional_flags<Pol...>
    [[nodiscard]] static constexpr std::expected<id, error> try_make(const V& value, Pol&&...)
    {
      return detail::try_store<id, detail::store_flags_of<id, detail::flags_of<Pol...>>>(
        [&](id& r, auto&& pol) { detail::assign_grid_number(r, value, pol); });
    }
    template <policy_flag F, class A>
    static void try_make(const A&) = delete (LIBQ_WHY_flag_argument);
  };

  // to<T>(b): the free-function form, for generic code that would otherwise need the .template disambiguator.
  // Same semantics as the member.
  template <typename T, num_like B, class... Pol>
    requires requires(const B& b, Pol&&... pol) { b.template to<T>(pol...); }
  [[nodiscard]] constexpr auto to(const B& b, Pol&&... pol)
  {
    return b.template to<T>(pol...);
  }

  // parse<B>(first, last), parse<B>(first, last, clamp): text → B, exactly (no double round-trip).
  // The whole range must be one number: an optional sign,
  // then the literal grammar (1'000, 1.25, 1.5e2, 0xff, 0b1010, 0x1.8p3) or a fraction N/D.
  // Malformed text is error::invalid_format; the value then goes through B::try_make,
  // so B's policy, or the call's flags over it, round, clamp or wrap it and report overflow or rounding_error.
  // parse_exact<B> accepts only a value B holds exactly:
  // off the grid is rounding_error and out of range overflow, whatever B's policy.
  // (io.hpp adds std::string_view overloads and operator>>.)
  namespace detail
  {
    // An exact value read from text, stored into B: by B's policy and the call's flags F (parse),
    // or only where B holds it exactly (parse_exact: out of range is overflow, off the grid rounding_error).
    template <num_like B, policy_flag F, bool Exact, std::size_t K>
    constexpr std::expected<B, error> store_text_value(const wide_rational<K>& w)
    {
      if constexpr (Exact)
      {
        if (w < exact_of<K>(lower_of<B>) || exact_of<K>(upper_of<B>) < w)
          return std::unexpected{error::overflow};
        if constexpr (notched<B>)
        {
          if (!exact_index<B, round_mode::trunc>(w).Exact)
            return std::unexpected{error::rounding_error};
        }
        else if constexpr (grid_of<B>.MaxDenominator != 0)
        {
          // A continuous grid holds denominators up to its bound only.
          if (static_cast<wide_sint<K>>(grid_numerator(grid_of<B>.MaxDenominator)) < reduced(w).Den)
            return std::unexpected{error::rounding_error};
        }
      }
      return try_store<B, store_flags_of<B, F>>(
        [&](B& b, auto&& pol) { assign_exact<rational>(b, w, pol, no_action{}); });
    }

    // parse past the 64-bit rational (a long decimal, a wide grid's value, 1e-200), and parse_exact's fraction:
    // the text parsed exactly, or past that width as a tiny or huge value's stand-in
    // (never on the grid: rounding_error, or overflow outside it, for parse_exact).
    // Out of line: the common parse stays small.
    template <num_like B, policy_flag F, bool Exact = false>
    [[gnu::cold]] [[gnu::noinline]] constexpr std::expected<B, error> parse_wide(const char* first, const char* last)
    {
      constexpr std::size_t K{std::max(exact_limbs<B>, parse_limbs)};
      auto w{parse_exact<K>(first, last)};
      if (!w && w.error() == error::overflow)
        if (const auto t = stand_in<B, K, !Exact && has_flag(store_flags_of<B, F>, wrap)>(first, last))
          w = *t;
      if (!w)
        return std::unexpected{w.error()};
      return store_text_value<B, F, Exact>(*w);
    }
    // The full grammar (separators, exponents, bases, N/D):
    // out of line, so the plain decimals' path keeps no frame for it.
    template <num_like B, policy_flag F>
    [[gnu::noinline]] constexpr std::expected<B, error> parse_grammar(const char* first, const char* last)
    {
      if (fraction_text(first, last))
        return parse_wide<B, F>(first, last);
      const auto v{parse_text(first, last)};
      if (!v && v.error() == error::overflow) [[unlikely]]
        return parse_wide<B, F>(first, last);
      if (!v)
        return std::unexpected{v.error()};
      return B::try_make(*v, make_policy<F>());
    }

    // A rational read from text, stored as parse stores it (by B's policy and F), or as parse_exact does (only where
    // B holds it exactly: out of range is overflow, off the grid rounding_error).
    template <num_like B, policy_flag F, bool Exact>
    constexpr std::expected<B, error> store_text_rational(const rational& v)
    {
      if constexpr (Exact)
      {
        if (conversion_overflows<B>(v))
          return std::unexpected{error::overflow};
        if (conversion_rounds<B>(v))
          return std::unexpected{error::rounding_error};
        return B::try_make(v, snap); // on the grid: nothing rounds
      }
      else
        return B::try_make(v, make_policy<F>());
    }
  } // namespace detail

  template <num_like B, class... Pol>
    requires detail::optional_flags<Pol...>
  [[nodiscard]] constexpr std::expected<B, error> parse(const char* first, const char* last, Pol&&...)
  {
    constexpr policy_flag F{detail::flags_of<Pol...>};
    // Plain decimal text, [-+]digits[.digits] with at most 18 digits:
    // read in one pass; an integer stores as one, a decimal as n/10^d.
    if constexpr (!detail::wide_valued<B>
                  && requires(std::int64_t v, detail::rational r)
                     {
                       B::try_make(v, make_policy<F>());
                       B::try_make(r, make_policy<F>());
                     })
      if (const auto d = detail::plain_decimal(first, last); d.Ok) [[likely]]
      {
        if (d.Decimals == 0)
          return B::try_make(d.Value, make_policy<F>());
        if constexpr (detail::lattice_codec<B>.MaxDen != 0)
          if (static_cast<std::uint64_t>(detail::power_of_ten(d.Decimals)) <= detail::lattice_codec<B>.MaxDen)
          {
            // n/10^d unreduced:
            // a lattice's store rounds it as the reduced fraction would (one division of the offset).
            const std::uint64_t mag{d.Value < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(d.Value)
                                                : static_cast<std::uint64_t>(d.Value)};
            const std::int64_t  den{detail::power_of_ten(d.Decimals)};
            return B::try_make(detail::rational_from_parts(mag, d.Value < 0 ? -den : den), make_policy<F>());
          }
        return B::try_make(detail::decimal_rational(d.Value, d.Decimals), make_policy<F>());
      }
    return detail::parse_grammar<B, F>(first, last);
  }

  template <num_like B>
  [[nodiscard]] constexpr std::expected<B, error> parse_exact(const char* first, const char* last)
  {
    if (!detail::fraction_text(first, last))
    {
      const auto v{detail::parse_text(first, last)};
      if (v)
        return detail::store_text_rational<B, detail::none, true>(*v);
      if (v.error() != error::overflow)
        return std::unexpected{v.error()};
    }
    // A fraction, or a value past the 64-bit rational: exactly.
    return detail::parse_wide<B, detail::none, true>(first, last);
  }

  // step_t<T>, step_count_of<T>: a grid's counts as nums, for run time
  // (a grid number past 64 bits exists only at compile time).
  // - step_t<T>: id<key{grid{0, step_count}}>, what t.step() returns and T::from_step(i) takes back,
  //   with the same raw type as T's index.
  // - step_count_of<T>: (Upper − Lower)/Notch as a point of 0 bytes, the largest index,
  //   one less than the number of values.
  // T may be a quantity or a point: its number's steps.
  template <detail::steppable T>
    requires(!detail::continuous_grid(grid_of<detail::step_number_t<T>>))
  using step_t = id<key{detail::index_grid(grid_of<detail::step_number_t<T>>)}>;

  template <detail::steppable T>
    requires(!detail::continuous_grid(grid_of<detail::step_number_t<T>>))
  inline constexpr auto step_count_of =
    detail::point_v<grid_number{grid_of<detail::step_number_t<T>>.step_count()}>;

  // The _q literal: a compile-time point id<key{grid{V}}> from a numeric literal.
  //   5_q           id<"[5]">          integer
  //   1.25_q        id<"[5/4]">        decimal
  //   1.5e2_q       id<"[150]">        decimal scientific
  //   0xff_q        id<"[255]">        hex integer
  //   0b1010_q      id<"[10]">         binary integer
  //   0x1p15_q      id<"[32768]">      hex with a 2^N exponent (Q-format)
  //   0x1p-15_q     id<"[1/32768]">    1/2^15, a grid notch
  //   0x1.8p3_q     id<"[12]">         hex float
  //   1'000_q       id<"[1000]">       digit separator
  //   "2/3"_q       id<"[2/3]">        a fraction (the string form below)
  // The parse is exact (no double round-trip) and of any size, as _g reads it (id/detail/grid_rational.hpp):
  // 18446744073709551616_q is the point 2^64. -1.5_q parses as -(1.5_q).
  // A value the code computes is std::cw<V> (id/detail/constant.hpp).
  inline namespace literals
  {
    template <char... Chars>
    constexpr auto operator""_q()
    {
      return detail::point_v<detail::parse_grid_literal<Chars...>()>;
    }

    // A value with its type: "42 [1..100)"_q is 42 of type id<"[1..99]">, the number (as an id's text reads one:
    // "-1/3", "0.25", "1e9", "0x1p-4") stored while compiling under the type's policy, as T{point} stores it:
    // "200 [0..99] clamp"_q is 99, "0.3 [0..1] 1/4 round_half_away"_q is 1/4, and a value the type cannot hold
    // does not compile. Without a type, "2/3"_q is the point 2/3, and "42"_q the point 42_q.
    // (A type with a unit is a quantity's: units/detail/quantity.hpp has that literal.)
    template <detail::value_text T>
      requires(detail::num_key<T.Key>)
    consteval auto operator""_q()
    {
      static_assert(T.NumberOk, detail::value_text_error(T.Key));
      if constexpr (!T.Typed)
        return detail::point_v<T.Value>;
      else if constexpr (!T.Key.ok())
        return id<T.Key>{}; // the type fails with where its text went wrong, and nothing else
      else
        return id<T.Key>{detail::point_v<T.Value>};
    }
  } // namespace literals

} // namespace q

// A cursor is a bidirectional iterator: it steps by ++/--, *t reads its value, and end(t) is its sentinel.
// Not random access: t - u is arithmetic, a num, not a distance.
// Plain nums get no traits, so they stay numbers.
namespace q::detail
{
  // A cursor's key: a num key whose policy carries the cursor's mark.
  template <key K>
  concept cursor_key = num_key<K> && has_flag(key_policy<K>, cursor_marker);
} // namespace q::detail

template <q::key K>
  requires q::detail::cursor_key<K>
struct std::incrementable_traits<q::id<K>>
{
  using difference_type = std::ptrdiff_t;
};

template <q::key K>
  requires q::detail::cursor_key<K>
struct std::indirectly_readable_traits<q::id<K>>
{
  using value_type = q::detail::cursor_value_t<q::id<K>>;
};

#endif // LIBQ_ID_DETAIL_CORE_HPP
