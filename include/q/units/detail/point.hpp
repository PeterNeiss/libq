// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Points, id<"[-40..125] [deg_C] @ice_point">: quantities counted from an origin, their exact shifts and comparisons.
// Internal: include <q/units.hpp> or <q/units/core.hpp>.
#ifndef LIBQ_UNITS_DETAIL_POINT_HPP
#define LIBQ_UNITS_DETAIL_POINT_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/quantity.hpp>

namespace q
{

  // A point: id<K> for a key with an origin, a quantity of the key's reference counted from it (@ice_point;
  // @0, origin_def::none, the implicit zero of the dimension). A change of origin shifts the grid by the exact offset,
  // a change of unit rescales it.
  //   auto t = point<si::degree_Celsius>(id<"[-40..60]">{20});   // 20 ℃, id<"[-40..60] [deg_C] @ice_point">
  //   t.quantity_from(si::absolute_zero)                         // 293.15 K, counted in ℃
  //   t.point_in(si::kelvin)                                     // the point 293.15 K
  template <key K>
    requires detail::origin_key<K>
  struct id<K>;

  namespace detail
  {
    template <class T>
    inline constexpr bool is_quantity_point_v = false;
    template <key K>
      requires origin_key<K>
    inline constexpr bool is_quantity_point_v<id<K>> = true;
  } // namespace detail

  template <class T>
  concept point_like = detail::is_quantity_point_v<std::remove_cvref_t<T>>;

  namespace detail
  {
    // A quantity or a point: what a text reads into and prints from.
    template <class T>
    concept quantity_or_point = quantity_like<T> || point_like<T>;
  } // namespace detail

  // The key of a point of a quantity on R from origin O, its number Rep, for a type computed from them:
  // id<point_key<si::degree_Celsius, si::ice_point, id<"[-40..125]">>> is id<"[-40..125] [deg_C] @ice_point">.
  template <reference R, origin_ref O, num_like Rep>
  inline constexpr key point_key = detail::quantity_key_of<R, Rep, O, true>();

  namespace detail
  {
    // What takes a quantity's number in unit U from origin From to origin To: (offset(From) − offset(To)) / mag(U).
    template <origin_ref From, origin_ref To, unit_value U>
    consteval grid_number origin_shift()
    {
      static_assert(same(absolute_of(From), absolute_of(To)), "units: points of different absolute origins");
      constexpr magnitude m{magnitude_of(U)};
      static_assert(m.Pi == 0, "units: an origin shift in a unit with a pi magnitude has no exact grid");
      return (offset_of(From) - offset_of(To)) / m.Ratio;
    }

    // Whether shift<C> forms on V: num's v + C exists.
    template <grid_number C, class V>
    concept shift_forms = C == grid_number{0} || requires(const V& v) { v + detail::point_v<C>; };

    template <grid_number C, num_like V>
    constexpr auto shift(const V& v)
    {
      if constexpr (C == grid_number{0})
        return v;
      else
        return v + detail::point_v<C>;
    }

    template <origin_ref O, class Q>
    constexpr auto make_point(Q&& q)
    {
      using T = q::detail::unwrap_t<Q>;
      return lift_to<id<point_key<T::reference, O, typename T::rep>>>(std::forward<Q>(q));
    }

    // p's quantity counted from the origin O of a point type.
    template <origin_ref O, class P>
    using quantity_from_t = decltype(std::declval<const P&>().quantity_from(origin_t<O>{}));

    // A point's one-shot store, p.with(clamp) or p.on_error(ec): the action ref of the quantity it holds. = takes
    // a point (counted from this one's origin, exactly), += and -= a quantity; each returns the point.
    template <class P, class Ref>
    struct point_action_ref
    {
      static constexpr origin_ref O{P::origin};
      P&                          Self;
      Ref                         QuantityRef;

      template <point_like P2>
        requires requires(Ref& r, const quantity_from_t<O, P2>& q) { r = q; }
      constexpr P& operator=(const P2& p)
      {
        QuantityRef = p.quantity_from(origin_t<O>{});
        return Self;
      }
      template <quantity_like QR>
        requires requires(Ref& r, const QR& q) { r += q; }
      constexpr P& operator+=(const QR& q)
      {
        QuantityRef += q;
        return Self;
      }
      template <quantity_like QR>
        requires requires(Ref& r, const QR& q) { r -= q; }
      constexpr P& operator-=(const QR& q)
      {
        QuantityRef -= q;
        return Self;
      }
    };
    template <class P, class Ref>
    constexpr auto make_point_ref(P& p, Ref&& r)
    {
      return point_action_ref<P, std::remove_cvref_t<Ref>>{p, std::forward<Ref>(r)};
    }
  } // namespace detail

  template <key K>
    requires detail::origin_key<K>
  struct id<K>
    : public detail::member_holder<K, detail::point_quantity_t<K>>
  {
  private:
    static constexpr q::reference R{detail::key_reference<K>};
    static constexpr origin_ref     O{detail::key_origin<K>};
    using Rep    = detail::key_rep<K>;
    using Q      = detail::point_quantity_t<K>;
    using holder = detail::member_holder<K, Q>;
    using holder::Value; // the quantity from the origin

    static_assert(!R.unit().Scale.Ratio.negative() && !R.unit().Scale.Ratio.is_zero(), LIBQ_UNITS_WHY_SIGN);

  public:
    using quantity_type = Q;
    using rep           = Rep;
    static constexpr q::reference reference = R;
    static constexpr origin_ref     origin    = O;

    constexpr id() = default;
    constexpr explicit id(const Q& q) : holder(q) {}

    // From a number in the point's own unit, counted from its origin, stored as its quantity Q{v, u} stores it:
    // celsius{21.5, si::degree_Celsius}, celsius{v, si::degree_Celsius, clamp}.
    // (A plain number the grids cannot prove is stored only while compiling, as by Q's constructor.)
    template <class V, class Tag, class... Pol>
      requires(sizeof...(Pol) <= 1) && detail::is_reference_tag_v<std::remove_cvref_t<Tag>>
           && detail::own_unit_v<Q, Tag> && std::constructible_from<Q, V, Tag, Pol...>
           && (!q::detail::constant_number<V>)
    constexpr id(V&& v, Tag u, Pol&&... pol)
      : holder(Q(std::forward<V>(v), u, std::forward<Pol>(pol)...)) {}
    // A value computed while compiling, std::cw<v>: P{std::cw<v>, u} as P{point, u}, while compiling.
    template <q::detail::constant_number C, class Tag, class... Pol>
      requires(sizeof...(Pol) <= 1) && std::constructible_from<id, q::detail::point_of_t<C>, Tag, Pol...>
    consteval id(C, Tag u, Pol&&... pol) : id(q::detail::point_of_t<C>{}, u, std::forward<Pol>(pol)...) {}
    // A number in another unit names no origin (20 in K from the ice point, or 20 K?).
    template <class V, class Tag, class... Pol>
      requires(sizeof...(Pol) <= 1) && detail::is_reference_tag_v<std::remove_cvref_t<Tag>>
           && (!detail::own_unit_v<Q, Tag>)
    id(V&&, Tag, Pol&&...) = delete ("units: a point from a number takes the point's own unit - write point<u>(v) "
                                     "and convert it with point_in or point_for");

    // From a point of another origin (of the same absolute one) or unit: shifted, then rescaled, exactly;
    // implicit as the quantities are.
    template <q::point_like P2>
      requires(detail::same(detail::absolute_of(P2::origin), detail::absolute_of(O)))
            && detail::implicit_v<P2::reference, R>
            && std::constructible_from<Q, decltype(std::declval<const P2&>().quantity_from(origin_t<O>{}))>
    constexpr explicit(!std::convertible_to<decltype(std::declval<const P2&>().quantity_from(origin_t<O>{})), Q>)
      id(const P2& p)
      : holder(Q(p.quantity_from(origin_t<O>{}))) {}
    // The same store under a flag or make_policy<F>(ec): P{p, clamp | round_floor}.
    template <q::point_like P2, q::detail::one_shot_policy Pol>
      requires std::constructible_from<Q, detail::quantity_from_t<O, P2>, Pol>
    constexpr id(const P2& p, Pol&& pol)
      : holder(Q(p.quantity_from(origin_t<O>{}), std::forward<Pol>(pol))) {}
    template <q::point_like P2>
      requires(!std::constructible_from<Q, detail::quantity_from_t<O, P2>>)
            && std::constructible_from<Q, detail::quantity_from_t<O, P2>, decltype(clamp | round_floor)>
    id(const P2&) = delete ("units: the point, in this unit and from this origin, may fall off this type's grid - "
                            "store it with P{p, round_half_away} or P{p, clamp}, or check it with exact_cast<P>(p)");

    // A number in the point's own unit, stored as Q::try_make stores it: P::try_make(21.5, si::degree_Celsius),
    // with flags P::try_make(v, u, clamp). A std::expected point.
    template <class V, class Tag, class... Pol>
      requires detail::optional_flags<Pol...> && detail::is_reference_tag_v<std::remove_cvref_t<Tag>>
            && detail::own_unit_v<Q, Tag> && requires(const V& v, Tag u, Pol&&... pol) { Q::try_make(v, u, pol...); }
    [[nodiscard]] static constexpr std::expected<id, error> try_make(const V& v, Tag u, Pol&&... pol)
    {
      return detail::lift_to<id>(Q::try_make(v, u, pol...));
    }
    template <num_like V, class Tag, class... Pol>
      requires detail::optional_flags<Pol...> && detail::is_reference_tag_v<std::remove_cvref_t<Tag>>
            && detail::own_unit_v<Q, Tag> && (!requires(const V& v, Tag u, Pol&&... pol) { Q::try_make(v, u, pol...); })
    static void try_make(const V&, Tag, Pol&&...) = delete (LIBQ_WHY_never);
    template <class V, class Tag, class... Pol>
      requires(sizeof...(Pol) <= 1) && detail::is_reference_tag_v<std::remove_cvref_t<Tag>>
           && (!detail::own_unit_v<Q, Tag>)
    static void try_make(const V&, Tag, Pol&&...) = delete (
      "units: a point from a number takes the point's own unit - write point<u>(v) and check it with exact_cast<P>(p)");
    template <class V>
    static void try_make(const V&) = delete ("units: a number alone has no unit - write P::try_make(v, u)");

    // A store with a hook, as on a quantity: p.on_wrap(f) += d. f gets the point, then the carry (a count of periods),
    // the overshoot (a quantity) or the error.
    template <class F>
    [[nodiscard]] constexpr auto on_wrap(F&& f)
    {
      return detail::make_point_ref(*this, Value.on_wrap(detail::on_quantity(*this, std::forward<F>(f))));
    }
    template <class F>
    [[nodiscard]] constexpr auto on_clamp(F&& f)
    {
      return detail::make_point_ref(*this, Value.on_clamp(detail::on_quantity(*this, std::forward<F>(f))));
    }
    template <class F>
      requires(!std::same_as<std::remove_cvref_t<F>, error> && !std::same_as<std::remove_cvref_t<F>, error_set>)
    [[nodiscard]] constexpr auto on_error(F&& f)
    {
      return detail::make_point_ref(*this, Value.on_error(detail::on_quantity(*this, std::forward<F>(f))));
    }
    // A store that reports into an error& or an error_set, with flags for it: p.on_error(ec, round_floor) = p2.
    template <class E, class... Pol>
      requires(std::same_as<E, error> || std::same_as<E, error_set>) && detail::optional_flags<Pol...>
    [[nodiscard]] constexpr auto on_error(E& e, Pol&&... pol)
    {
      return detail::make_point_ref(*this, Value.on_error(e, pol...));
    }
    // A store under the type's policy plus the flags: p.with(clamp) = p2, p.with(wrap) += d.
    template <detail::store_flags Pol>
    [[nodiscard]] constexpr auto with(Pol&& pol) &
    {
      return detail::make_point_ref(*this, Value.with(pol));
    }

    // The count of notches above Lower, and back, as on the quantity.
    [[nodiscard]] constexpr auto step() const noexcept
      requires requires(const Q& q) { q.step(); }
    {
      return Value.step();
    }
    template <class I, class... Pol>
      requires(sizeof...(Pol) <= 1) && requires(const I& i, Pol&&... pol) { Q::from_step(i, pol...); }
    [[nodiscard]] static constexpr auto from_step(const I& i, Pol&&... pol)
    {
      return detail::lift_to<id>(Q::from_step(i, std::forward<Pol>(pol)...));
    }

    // One notch up or down, and a cursor's value, as on the quantity.
    constexpr id& operator++()
      requires requires(Q& q) { ++q; }
    {
      ++Value;
      return *this;
    }
    constexpr id& operator--()
      requires requires(Q& q) { --q; }
    {
      --Value;
      return *this;
    }
    constexpr id operator++(int)
      requires requires(Q& q) { ++q; }
    {
      id old{*this};
      ++Value;
      return old;
    }
    constexpr id operator--(int)
      requires requires(Q& q) { --q; }
    {
      id old{*this};
      --Value;
      return old;
    }
    [[nodiscard]] constexpr auto operator*() const
      requires requires(const Q& q) { *q; }
    {
      return detail::make_point<O>(*Value);
    }

    // The quantity from this point's origin, or from another one.
    [[nodiscard]] constexpr const Q& quantity_from_origin() const noexcept { return Value; }
    template <origin_ref O2>
      requires(detail::same(detail::absolute_of(O2), detail::absolute_of(O)) && magnitude_of(R.unit()).Pi == 0
               && detail::shift_forms<detail::origin_shift<O, O2, R.unit()>(), Rep>)
    [[nodiscard]] constexpr auto quantity_from(origin_t<O2>) const
    {
      constexpr grid_number c{detail::origin_shift<O, O2, R.unit()>()};
      return detail::quantity_access::make<
        id<quantity_key<R, std::remove_cvref_t<decltype(detail::shift<c>(q::detail::value_of(Value)))>>>>(
        detail::shift<c>(q::detail::value_of(Value)));
    }
    template <origin_ref O2>
      requires(!detail::same(detail::absolute_of(O2), detail::absolute_of(O)))
    void quantity_from(origin_t<O2>) const = delete ("units: points of different absolute origins");
    template <origin_ref O2>
      requires(detail::same(detail::absolute_of(O2), detail::absolute_of(O)) && magnitude_of(R.unit()).Pi != 0)
    void quantity_from(origin_t<O2>) const
      = delete ("units: an origin shift in a unit with a pi magnitude has no exact grid");
    // The quantity from the absolute origin of the dimension (absolute zero, or the implicit zero):
    // 293.15 K for 20 ℃, counted in ℃.
    [[nodiscard]] constexpr auto quantity_from_zero() const
      requires requires(const id& p) { p.quantity_from(origin_t<detail::absolute_of(O)>{}); }
    {
      return quantity_from(origin_t<detail::absolute_of(O)>{});
    }
    // The same point counted from another origin.
    template <origin_ref O2>
      requires requires(const id& p, origin_t<O2> o) { p.quantity_from(o); }
    [[nodiscard]] constexpr auto point_for(origin_t<O2> o) const
    {
      return detail::make_point<O2>(quantity_from(o));
    }
    // The same point in unit U, counted from U's own origin: 350 ℉ → 530/3 ℃, 20 ℃ → 293.15 K.
    template <q::unit_key U>
      requires requires(const id& p, unit_t<U> u)
               {
                 p.quantity_from(origin_t<detail::origin_of_unit(unit_t<U>::value)>{}).in(u);
               }
    [[nodiscard]] constexpr auto point_in(unit_t<U> u) const
    {
      constexpr origin_ref to{detail::origin_of_unit(unit_t<U>::value)};
      return detail::make_point<to>(quantity_from(origin_t<to>{}).in(u));
    }
    // (in would keep this point's origin, so 20 ℃ would read 20 K.)
    template <q::unit_key U>
    void in(unit_t<U>) const = delete ("units: a point in another unit is p.point_in(u), counted from u's origin "
                                       "(20 degrees Celsius are 293.15 K); to keep this origin, convert to a point "
                                       "type that names it");

    template <q::quantity_like QR2>
      requires requires(Q& a, const QR2& b) { a += b; }
    constexpr id& operator+=(const QR2& q)
    {
      Value += q;
      return *this;
    }
    template <q::quantity_like QR2>
      requires requires(Q& a, const QR2& b) { a -= b; }
    constexpr id& operator-=(const QR2& q)
    {
      Value -= q;
      return *this;
    }
  };

  // A value with its quantity or point type: "42 [1..100) [km/h]"_q is 42 km/h of type id<"[1..99] [km/h]">,
  // "21.5 [-40..125] 1/10 [deg_C] @ice_point"_q is 21.5 ℃: the number in the type's unit (counted from its origin),
  // stored while compiling as Q{point, unit} stores it. "42 [km/h]"_q is 42 km/h on the one value 42.
  // (Without a unit, the literal is a num's: id/detail/core.hpp.)
  inline namespace literals
  {
    template <detail::value_text T>
      requires(detail::quantity_id_key<T.Key> || detail::origin_key<T.Key>)
    consteval auto operator""_q()
    {
      return id<T.Key>{q::detail::point_v<T.Value>, detail::reference_type<detail::key_reference<T.Key>>{}};
    }
  } // namespace literals

  // value_cast on a point: its quantity from the origin cast, the origin kept.
  // (The point of a cast quantity, or an expected one: the cast's error passed on.)
  template <num_like Rep2, point_like P, class... Pol>
    requires requires(const typename P::quantity_type& q, const Pol&... pol) { value_cast<Rep2>(q, pol...); }
  [[nodiscard]] constexpr auto value_cast(const P& p, const Pol&... pol)
  {
    constexpr origin_ref O{P::origin};
    return detail::make_point<O>(value_cast<Rep2>(p.quantity_from_origin(), pol...));
  }
  template <auto U, num_like Rep2, point_like P, class... Pol>
    requires requires(const typename P::quantity_type& q, const Pol&... pol) { value_cast<U, Rep2>(q, pol...); }
  [[nodiscard]] constexpr auto value_cast(const P& p, const Pol&... pol)
  {
    constexpr origin_ref O{P::origin};
    return detail::make_point<O>(value_cast<U, Rep2>(p.quantity_from_origin(), pol...));
  }

  // value_cast<P>(p) and exact_cast<P>(p): into the point type P, p counted from P's origin in P's unit exactly first,
  // then stored by the number's policy, or exactly. P where that cannot fail, else a std::expected.
  template <point_like P, point_like P2, class... Pol>
    requires requires(const detail::quantity_from_t<P::origin, P2>& q, const Pol&... pol) {
      value_cast<typename P::quantity_type>(q, pol...);
    }
  [[nodiscard]] constexpr auto value_cast(const P2& p, const Pol&... pol)
  {
    return detail::lift_to<P>(value_cast<typename P::quantity_type>(p.quantity_from(origin_t<P::origin>{}), pol...));
  }
  template <point_like P, point_like P2>
    requires requires(const detail::quantity_from_t<P::origin, P2>& q) { exact_cast<typename P::quantity_type>(q); }
  [[nodiscard]] constexpr auto exact_cast(const P2& p)
  {
    return detail::lift_to<P>(exact_cast<typename P::quantity_type>(p.quantity_from(origin_t<P::origin>{})));
  }
  template <point_like P, point_like P2>
    requires detail::castable_from<typename P::quantity_type, detail::quantity_from_t<P::origin, P2>>
          && (!requires(const detail::quantity_from_t<P::origin, P2>& q) { exact_cast<typename P::quantity_type>(q); })
  void exact_cast(const P2&) = delete (LIBQ_WHY_never);

  // min, max, midpoint and lerp of two points: b counted from a's origin, as a - b counts it,
  // then the quantities' function in their common unit. A point at a's origin.
#define LIBQ_UNITS_POINT_FN(fn)                                                                                   \
  template <point_like P, point_like P2>                                                                          \
    requires requires(const typename P::quantity_type& a, const detail::quantity_from_t<P::origin, P2>& b) {      \
      fn(a, b);                                                                                                   \
    }                                                                                                             \
  [[nodiscard]] constexpr auto fn(const P& a, const P2& b)                                                        \
  {                                                                                                               \
    return detail::make_point<P::origin>(fn(a.quantity_from_origin(), b.quantity_from(origin_t<P::origin>{})));   \
  }
  LIBQ_UNITS_POINT_FN(min)
  LIBQ_UNITS_POINT_FN(max)
  LIBQ_UNITS_POINT_FN(midpoint)
#undef LIBQ_UNITS_POINT_FN
  template <point_like P, point_like P2, num_like T>
    requires requires(const typename P::quantity_type& a, const detail::quantity_from_t<P::origin, P2>& b, T t) {
      lerp(a, b, t);
    }
  [[nodiscard]] constexpr auto lerp(const P& a, const P2& b, const T& t)
  {
    return detail::make_point<P::origin>(
      lerp(a.quantity_from_origin(), b.quantity_from(origin_t<P::origin>{}), t));
  }

  // conversion_overflows<P>(v, u) and the others: a number in P's own unit, against P's grid.
#define LIBQ_UNITS_POINT_CONVERSION_TEST(fn)                                                \
  template <point_like P, q::detail::numeric A, class Tag>                                  \
    requires detail::own_unit_v<typename P::quantity_type, Tag>                             \
          && requires(A v, Tag u) { fn<typename P::quantity_type>(v, u); }                  \
  [[nodiscard]] constexpr bool fn(A value, Tag u) noexcept                                  \
  {                                                                                         \
    return fn<typename P::quantity_type>(value, u);                                         \
  }
  LIBQ_UNITS_POINT_CONVERSION_TEST(conversion_overflows)
  LIBQ_UNITS_POINT_CONVERSION_TEST(conversion_rounds)
  LIBQ_UNITS_POINT_CONVERSION_TEST(conversion_loses)
#undef LIBQ_UNITS_POINT_CONVERSION_TEST

  // cursor<P, Step>, values<P> and end(p) step over the number of P's quantity, as points at P's origin.
  namespace detail
  {
    template <class P>
      requires is_quantity_point_v<P>
    struct stepping<P>
    {
      using number = typename P::rep;
      template <class N>
      using rebind = id<point_key<P::reference, P::origin, N>>;
      template <class N>
      static constexpr rebind<N> make(const N& n)
      {
        return rebind<N>{stepping<typename P::quantity_type>::make(n)};
      }
    };
  } // namespace detail

  // The limits of a point type are points at its origin, its notch is a difference:
  // upper_of<id<"[-40..60] [deg_C] @ice_point">> is the point 60 ℃.
  template <detail::has_limits P>
    requires point_like<P>
  inline constexpr auto lower_of<P> =
    detail::make_point<std::remove_cvref_t<P>::origin>(lower_of<typename std::remove_cvref_t<P>::quantity_type>);
  template <detail::has_limits P>
    requires point_like<P>
  inline constexpr auto upper_of<P> =
    detail::make_point<std::remove_cvref_t<P>::origin>(upper_of<typename std::remove_cvref_t<P>::quantity_type>);
  template <detail::has_limits P>
    requires point_like<P>
  inline constexpr auto notch_of<P> = notch_of<typename std::remove_cvref_t<P>::quantity_type>;

  // point<si::degree_Celsius>(v): a point at the unit's default origin (the implicit zero for a unit without one).
  template <auto U, num_like V>
  [[nodiscard]] constexpr auto point(const V& v)
  {
    return id<point_key<reference_of(U), detail::origin_of_unit(decltype(U)::value), V>>{
      detail::quantity_access::make<id<quantity_key<reference_of(U), V>>>(v)};
  }
  // delta<si::degree_Celsius>(v): a difference, a plain quantity.
  template <auto U, num_like V>
  [[nodiscard]] constexpr auto delta(const V& v)
  {
    return v * U;
  }

  // origin + quantity: si::absolute_zero + 300_q * si::kelvin.
  template <origin_ref O, quantity_like QR>
  [[nodiscard]] constexpr auto operator+(origin_t<O>, const QR& q)
  {
    constexpr q::reference R{QR::reference};
    using V = typename QR::rep;
    return id<point_key<R, O, V>>{q};
  }
  template <quantity_like QR, origin_ref O>
  [[nodiscard]] constexpr auto operator+(const QR& q, origin_t<O> o)
  {
    return o + q;
  }

  // point ± quantity: a point at the same origin, in the point's unit when the quantity converts to it exactly
  // (5 K onto a ℃ point stays ℃), else in the common unit.
  namespace detail
  {
    template <unit_value U, quantity_like QR2>
    constexpr auto in_point_unit(const QR2& q)
    {
      if constexpr (requires { q.template in<U>(); })
        return q.template in<U>();
      else
        return q;
    }
  } // namespace detail
  template <quantity_like QR2, point_like P>
    requires requires(const typename P::quantity_type& a, const QR2& b) {
      a + detail::in_point_unit<P::reference.unit()>(b);
    }
  [[nodiscard]] constexpr auto operator+(const P& p, const QR2& q)
  {
    constexpr q::reference R{P::reference};
    constexpr origin_ref O{P::origin};
    return detail::make_point<O>(p.quantity_from_origin() + detail::in_point_unit<R.unit()>(q));
  }
  template <quantity_like QR2, point_like P>
    requires requires(const QR2& a, const typename P::quantity_type& b) {
      detail::in_point_unit<P::reference.unit()>(a) + b;
    }
  [[nodiscard]] constexpr auto operator+(const QR2& q, const P& p)
  {
    constexpr q::reference R{P::reference};
    constexpr origin_ref O{P::origin};
    return detail::make_point<O>(detail::in_point_unit<R.unit()>(q) + p.quantity_from_origin());
  }
  template <quantity_like QR2, point_like P>
    requires requires(const typename P::quantity_type& a, const QR2& b) {
      a - detail::in_point_unit<P::reference.unit()>(b);
    }
  [[nodiscard]] constexpr auto operator-(const P& p, const QR2& q)
  {
    constexpr q::reference R{P::reference};
    constexpr origin_ref O{P::origin};
    return detail::make_point<O>(p.quantity_from_origin() - detail::in_point_unit<R.unit()>(q));
  }
  // Two points: the second counted from the first's origin; point − point is a quantity.
#define LIBQ_UNITS_POINT_OP(ret, op)                                                                                   \
  template <point_like P, point_like P2>                                                                               \
    requires requires(const P& a, const P2& b) { a.quantity_from_origin() op b.quantity_from(origin_t<P::origin>{}); } \
  [[nodiscard]] constexpr ret operator op(const P& a, const P2& b)                                                     \
  {                                                                                                                    \
    return a.quantity_from_origin() op b.quantity_from(origin_t<P::origin>{});                                         \
  }
  LIBQ_UNITS_POINT_OP(auto, -)
  LIBQ_UNITS_POINT_OP(bool, ==)
  LIBQ_UNITS_POINT_OP(auto, <=>)
#undef LIBQ_UNITS_POINT_OP
} // namespace q

// std::hash and std::numeric_limits of a point: its quantity's. The limits are points;
// the steps between values (epsilon, round_error) are quantities.
template <q::point_like P>
struct std::hash<P>
{
  constexpr std::size_t operator()(const P& p) const noexcept
  {
    return std::hash<typename P::quantity_type>{}(p.quantity_from_origin());
  }
};

template <q::point_like P>
struct std::numeric_limits<P> : std::numeric_limits<typename P::quantity_type>
{
private:
  using N = std::numeric_limits<typename P::quantity_type>;

public:
  static constexpr P min() noexcept { return P{N::min()}; }
  static constexpr P max() noexcept { return P{N::max()}; }
  static constexpr P lowest() noexcept { return P{N::lowest()}; }
};

#endif // LIBQ_UNITS_DETAIL_POINT_HPP
