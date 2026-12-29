// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// id<quantity_key<R, Rep>>: construction, arithmetic, casts and num's algorithms on quantities.
// Internal: include <q/units.hpp> or <q/units/core.hpp>. Defines LIBQ_UNITS_WHY_SIGN and LIBQ_UNITS_WHY_GEOALG,
// which units/core.hpp undefines.
#ifndef LIBQ_UNITS_DETAIL_QUANTITY_HPP
#define LIBQ_UNITS_DETAIL_QUANTITY_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/algebra.hpp>
#include <q/units/detail/unit_key.hpp>

// A unit whose spelling carries a sign (units/core.hpp undefines it).
#define LIBQ_UNITS_WHY_SIGN                                                                                   \
  "units: this unit carries a sign (e2 * e1 is -(e1 * e2)) - write the unit in another order and negate the " \
  "number"

namespace q
{
  // A quantity: id<K> for a key with a unit (and no origin).
  namespace detail
  {
    template <key K>
      requires quantity_id_key<K>
    inline constexpr bool is_quantity_v<id<K>> = true;
  } // namespace detail

  template <class T>
  concept quantity_like = detail::is_quantity_v<std::remove_cvref_t<T>>;

  namespace detail
  {
    // The key of a quantity on R, its number Rep: id<"[0..100] [km/h]"> (units/detail/unit_key.hpp writes
    // and reads its text). A reference whose text names another one where the type is formed
    // (a symbol of your own the catalog reads, a symbol several units in q::units share) has no type.
    template <reference R, num_like Rep, origin_ref O = &origin_def::none, bool Point = false>
    consteval key quantity_key_of()
    {
      if constexpr (R.unit().Scale.Ratio.negative() || R.unit().Scale.Ratio.is_zero())
        constexpr_error<LIBQ_UNITS_WHY_SIGN>();
      else if constexpr (!reference_has_text<R, O, Point>())
        constexpr_error<"units: this quantity's unit or kind has no text that names it here - give a unit of your "
                        "own a symbol of its own (a symbol the catalog reads names the catalog's unit), and a kind "
                        "or an origin a name of its own">();
      return key_of(grid_of<Rep>, policy_of<Rep>, quantity_name_for(R, O, Point).Name);
    }
    // A key's number: the num with the key's grid and policy.
    template <key K>
    using key_rep = id<key_of(key_grid<K>, key_policy<K>)>;
    // The type of a quantity (or point) Q on the number N: its key's text, read already, with N's grid and policy.
    template <class Q, num_like N>
    using with_rep_t = id<key_of(grid_of<N>, policy_of<N>, quantity_name_of(key_spec<key_v<Q>>))>;
    // A point's quantity: its key without the origin.
    template <key K>
    using point_quantity_t = id<key_of(key_grid<K>, key_policy<K>, quantity_name_of(key_spec<K>, false))>;

    // Whether Rep{n} (Rep{n, pol}) stores at run time, as the constructor a num chooses: a num,
    // a number the grids prove, or a policy that reports. Else only while compiling (a consteval store of a constant).
    // A quantity's constructors split the same way (constexpr and consteval), so that a function one level above them
    // (a point's constructor, a wrapper of one's own) becomes consteval one level only: GCC 16 links a two-level
    // escalation through num's consteval store only now and then (it calls a function it never emits).
    template <class Rep, class N, class... Pol>
    consteval bool runtime_store()
    {
      using A = std::remove_cvref_t<N>;
      if constexpr (sizeof...(Pol) == 0)
        return num_like<A> || store_proven<Rep, A>;
      else
        return num_like<A> || store_proven_with<Rep, A, Pol...[0]>;
    }
  } // namespace detail

  // The key of a quantity on R with the number Rep, for a type computed from them:
  // id<quantity_key<si::metre, id<"[0..100]">>> is id<"[0..100] [m]">.
  template <reference R, num_like Rep>
  inline constexpr key quantity_key = detail::quantity_key_of<R, Rep>();

  namespace detail
  {
    // The library's own way into a quantity: one of type Q from a number in Q's unit, and the number back.
    // (The public API names the unit both ways: Q{v, u}, q.numerical_value_in(u).)
    struct quantity_access
    {
      template <class Q, class V>
      static constexpr Q make(V&& v)
      {
        return Q{typename Q::from_number{}, std::forward<V>(v)};
      }
      // (A constant has no bits. In a tuple, GCC 16 does not read such a member in constant evaluation.)
      template <quantity_like QR>
      static constexpr const typename QR::rep& number(const QR& q) noexcept
      {
        if constexpr (std::is_empty_v<typename QR::rep> && std::is_default_constructible_v<typename QR::rep>)
        {
          static constexpr typename QR::rep constant{};
          return constant;
        }
        else
          return q.Value;
      }
    };
    // q's number in its own unit R.
    template <quantity_like QR>
    constexpr const typename QR::rep& value_of(const QR& q) noexcept
    {
      return quantity_access::number(q);
    }
  } // namespace detail

  // A sum of quantities of different blades (units/geoalg.hpp). The empty one is the zero of any dimension:
  // a product that vanishes, ε·ε with ε² = 0. It is the scalar 0 as well, so it compares with a number.
  template <class... Parts>
  class multivector;
  template <>
  class multivector<>
  {
  public:
    friend constexpr bool operator==(const multivector&, const multivector&) = default;
    template <class N>
      requires num_like<N> || (std::is_arithmetic_v<N> && !std::same_as<N, bool>)
    friend constexpr bool operator==(const multivector&, const N& n)
    {
      return n == 0;
    }
  };

  namespace detail
  {
    // A multivector part T (a num, or a quantity of a blade) from a number in its unit, with one-shot policies.
    template <class T, class N, class... Pol>
    constexpr T part_of_number(N&& n, const Pol&... pol)
    {
      if constexpr (!quantity_like<T>)
        return T(std::forward<N>(n), pol...);
      else if constexpr (sizeof...(Pol) == 0)
        return quantity_access::make<T>(std::forward<N>(n));
      else
        return T(std::forward<N>(n), reference_type<T::reference>{}, pol...);
    }

    // An exact conversion factor from unit From to unit To: it holds no π.
    template <unit_value From, unit_value To>
    inline constexpr bool exact_rescale_v = exact_factor_v<conversion_factor<From, To>>;

    // A quantity of From converts implicitly to To: an exact factor, one dimension, and a kind that converts.
    // A quantity of its own reference skips the test, in a branch:
    // in an && chain every operand's consteval calls run when the expression is formed, whatever the first decides.
    template <reference From, reference To>
    consteval bool implicit_conversion()
    {
      if constexpr (From == To)
        return true;
      else
        return exact_rescale_v<From.unit(), To.unit()> && dimension_of<From.unit()>() == dimension_of<To.unit()>()
            && kind_converts(From, To);
    }
    template <reference From, reference To>
    inline constexpr bool implicit_v = implicit_conversion<From, To>();
    // A quantity of From on V that converts implicitly to To; one of R that converts to unit U (q.in<U>()).
    template <reference From, reference To, class V>
    concept implicit_rescalable = implicit_v<From, To> && rescalable<From.unit(), To.unit(), V>;
    template <reference R, unit_value U, class V>
    concept in_rescalable = in_error_of<R.unit(), U>() == in_error::none && rescalable<R.unit(), U, V>;
    // The same of a quantity type Q: its number, in To's unit.
    template <class Q, reference To>
    concept rescalable_into = implicit_rescalable<Q::reference, To, typename Q::rep>;

    // A dimensionless quantity that is a plain number: no distinct kind (an angle), and an exact factor to unit one.
    // (A branch: every quantity type forms number_like_v<R>, and the factor to one exists only for dimension one.)
    template <reference R>
    consteval bool number_like()
    {
      if constexpr (!(dimension_of<R.unit()>() == dim_one))
        return false;
      else
        return exact_factor_v<conversion_factor<R.unit(), unit_value{}>>
            && (!has(R.kind()) || !kind_root(R.kind())->Distinct);
    }
    template <reference R>
    inline constexpr bool number_like_v = number_like<R>();

    // Its number's type; void for any other quantity (never forming the rescale,
    // whose pi check would fire for an angle in degrees).
    template <reference R, class V, bool = number_like_v<R>>
    struct number_type
    {
      using type = void;
    };
    template <reference R, class V>
    struct number_type<R, V, true>
    {
      using type = decltype(rescale<conversion_factor<R.unit(), unit_value{}>>(std::declval<const V&>()));
    };
    template <reference R, class V>
    using number_t = typename number_type<R, V>::type;

    template <reference From, reference To, num_like V>
    using rescaled_t = decltype(rescale<conversion_factor<From.unit(), To.unit()>>(std::declval<const V&>()));
    template <class Q, reference To>
    using rescaled_into_t = rescaled_t<Q::reference, To, typename Q::rep>;

    // q's number in unit U: exact, its grid rescaled.
    template <unit_value U, quantity_like QR>
    constexpr auto number_in_unit(const QR& q)
    {
      constexpr q::reference R{QR::reference};
      return rescale<conversion_factor<R.unit(), U>>(value_of(q));
    }

    // A one-shot store's source (Q{x, clamp}, exact_cast<Q>(x)): a quantity, converted to Q's unit exactly first.
    template <class Q, class X>
    constexpr auto number_in(const X& x)
    {
      return number_in_unit<Q::reference.unit()>(x);
    }
    template <class Q, class X>
    concept castable_quantity =
      quantity_like<X> && implicit_v<X::reference, Q::reference>
      && exact_rescale_v<X::reference.unit(), Q::reference.unit()>;
    template <class Q, class X>
    concept castable_from = quantity_like<Q> && castable_quantity<Q, X>;
    // A number: a num, a built-in, a rational or a grid number.
    template <class V>
    concept number_value =
      q::detail::numeric<std::remove_cvref_t<V>> || std::same_as<std::remove_cvref_t<V>, q::grid_number>;
    // A bare number where a quantity is wanted: the deleted overloads' test.
    template <class Q, class X>
    concept bare_number_for =
      quantity_like<Q> && !quantity_like<X> && (number_value<X> || q::detail::constant_number<X>);

    // Q{v, u}: v a number in the unit of the tag u (a unit, or kind[unit]) that names a value of Q.
    // In Q's own unit any number Rep stores. In another unit a num is rescaled exactly first;
    // a plain number (60, 1.5) is stored into Rep's twin in that unit (Rep's grid and policy, in u:
    // minutes on integers are seconds on a notch of 60), by every rule of a store, and the twin converts exactly.
    using q::detail::is_expected_v;

    // A tag's reference and unit (Tag may carry cvref).
    template <class Tag>
    inline constexpr reference reference_of_tag = reference_of(std::remove_cvref_t<Tag>{});
    template <class Tag>
    inline constexpr unit_value tag_unit = reference_of_tag<Tag>.unit();
    template <class Q, class Tag>
    concept unit_tag_of = is_reference_tag_v<std::remove_cvref_t<Tag>>
                       && implicit_v<reference_of_tag<Tag>, std::remove_cvref_t<Q>::reference>;
    template <class Q, class Tag>
    inline constexpr bool own_unit_v = tag_unit<Tag> == Q::reference.unit();
    template <class Q, class V, class Tag>
    concept number_in_tag =
      unit_tag_of<Q, Tag> && !quantity_like<V>
      && ((own_unit_v<Q, Tag> && number_value<V>)
          || (!own_unit_v<Q, Tag> && num_like<std::remove_cvref_t<V>>
              && implicit_rescalable<reference_of_tag<Tag>, Q::reference, std::remove_cvref_t<V>>));
    // v as a number in Q's unit.
    template <class Q, class Tag, class V>
    constexpr decltype(auto) number_from_tag(V&& v)
    {
      if constexpr (own_unit_v<Q, Tag>)
        return std::forward<V>(v);
      else
        return rescale<conversion_factor<tag_unit<Tag>, Q::reference.unit()>>(v);
    }
    template <class Q, class V, class Tag>
    using number_from_tag_t = decltype(number_from_tag<Q, Tag>(std::declval<V>()));
    // A plain number in another unit than Q's.
    template <class Q, class V, class Tag>
    concept raw_in_other_unit =
      unit_tag_of<Q, Tag> && !own_unit_v<Q, Tag> && number_value<V> && !num_like<std::remove_cvref_t<V>>;
    // Rep's twin in the unit of Tag (unit_tag_of: the factor holds no pi).
    template <class Q, class Tag>
    concept twin_forms = rescalable<Q::reference.unit(), tag_unit<Tag>, typename Q::rep>;
    template <class Q, class Tag>
    using twin_t =
      decltype(rescale<conversion_factor<Q::reference.unit(), tag_unit<Tag>>>(std::declval<const typename Q::rep&>()));
    template <class Q, class V, class Tag>
    concept raw_in_twin = raw_in_other_unit<Q, V, Tag> && twin_forms<Q, Tag>;
    // The twin's value as Q's number: the same value on the same grid, or an expected of it (try_make).
    template <class Q, class Tag, class T>
    constexpr auto from_twin(const T& t)
    {
      using Rep = typename Q::rep;
      if constexpr (is_expected_v<T>)
        return t.transform([](const auto& x) { return from_twin<Q, Tag>(x); });
      else
        return Rep(number_from_tag<Q, Tag>(t));
    }
    // Q{v, u} and Q{v, u, pol} that store at run time (Runtime) or only while compiling (runtime_store): v in Q's unit,
    // or a num in another (tag_store); a plain number in another unit, onto Rep's twin there (twin_store).
    template <class Q, class V, class Tag, bool Runtime, class... Pol>
    concept tag_store =
      number_in_tag<Q, V, Tag> && std::constructible_from<typename Q::rep, number_from_tag_t<Q, V, Tag>, Pol...>
      && runtime_store<typename Q::rep, number_from_tag_t<Q, V, Tag>, Pol...>() == Runtime;
    template <class Q, class V, class Tag, bool Runtime, class... Pol>
    concept twin_store = raw_in_twin<Q, V, Tag> && std::constructible_from<twin_t<Q, Tag>, V, Pol...>
                      && runtime_store<twin_t<Q, Tag>, V, Pol...>() == Runtime;
    // A unit of another quantity than Q's.
    template <class Q, class Tag>
    concept foreign_unit_tag = is_reference_tag_v<std::remove_cvref_t<Tag>> && !unit_tag_of<Q, Tag>;

    // Q from v, or an expected Q from an expected v (its error passed on).
    // A quantity Q takes v as its number, in its unit.
    template <class Q, class V>
    constexpr auto lift_to(V&& v)
    {
      if constexpr (is_expected_v<std::remove_cvref_t<V>>)
        return std::forward<V>(v).transform([](auto&& x) { return lift_to<Q>(std::forward<decltype(x)>(x)); });
      else if constexpr (quantity_like<Q> && !quantity_like<V>)
        return quantity_access::make<Q>(std::forward<V>(v));
      else
        return Q{std::forward<V>(v)};
    }

    // R with the sign of its scale dropped (see below).
    template <reference R>
    consteval reference unsigned_reference()
    {
      unit_value u{R.unit()};
      u.Scale.Ratio = abs(u.Scale.Ratio);
      return R.with_unit(u);
    }

    // A quantity of reference R on a number that num's arithmetic returned: a num, or an expected of one
    // (division by a grid holding 0). A product of blades can leave a sign in R's scale (e₂e₁ = -e₁e₂):
    // it goes to the number. A zero scale is a product that vanishes: the zero multivector.
    template <reference R, class V>
    constexpr auto make_quantity(V&& v)
    {
      if constexpr (R.unit().Scale.Ratio.is_zero())
        return multivector<>{};
      else if constexpr (R.unit().Scale.Ratio.negative())
      {
        constexpr reference P{unsigned_reference<R>()};
        if constexpr (is_expected_v<std::remove_cvref_t<V>>)
          return make_quantity<P>(std::forward<V>(v).transform([](const auto& x) { return -x; }));
        else
          return make_quantity<P>(-v);
      }
      else
        return lift_to<id<quantity_key<R, q::detail::unwrap_t<V>>>>(std::forward<V>(v));
    }

    // q.on_wrap(f) and the other hooks: the num's policy_ref on q's number, with stores taking quantities (rescaled
    // exactly, as +=) and f called on the quantity. The other arguments (carry, overshoot, error) are the num's.
    template <class F, class Q>
    constexpr auto on_quantity(Q& q, F&& f)
    {
      return [&q, f = std::forward<F>(f)](auto&, auto&&... a) mutable -> decltype(auto)
      {
        return f(q, std::forward<decltype(a)>(a)...);
      };
    }

    // q.on_clamp(f): f(q, overshoot), the num's overshoot as a quantity in q's unit and kind.
    template <class F, class Q>
    constexpr auto on_quantity_clamp(Q& q, F&& f)
    {
      return [&q, f = std::forward<F>(f)](auto&, auto&& over) mutable -> decltype(auto)
      {
        return f(q, make_quantity<Q::reference>(std::forward<decltype(over)>(over)));
      };
    }

    // The op of a store back into Rep that Rep deletes because the grids cannot prove it
    // (its on_error(ec) form, which reports, compiles).
#define LIBQ_UNITS_ASSIGN_OP(name, op)                 \
  struct name                                          \
  {                                                    \
    template <class N, class V>                        \
    constexpr void operator()(N&& n, const V& v) const \
      requires requires { n op v; }                    \
    {                                                  \
      n op v;                                          \
    }                                                  \
  };
    LIBQ_UNITS_ASSIGN_OP(plus_assign, +=)
    LIBQ_UNITS_ASSIGN_OP(minus_assign, -=)
    LIBQ_UNITS_ASSIGN_OP(times_assign, *=)
    LIBQ_UNITS_ASSIGN_OP(divide_assign, /=)
    LIBQ_UNITS_ASSIGN_OP(modulo_assign, %=)
#undef LIBQ_UNITS_ASSIGN_OP
    template <class Rep, class V, class Op>
    concept needs_channel = !std::invocable<Op, Rep&, const V&>
                         && requires(Rep& n, error& ec)
                            {
                              requires std::invocable<Op, decltype(n.on_error(ec)), const V&>;
                            };
    template <class Rep>
    concept step_needs_channel = num_like<Rep> && notch_of<Rep> != 0 && !requires(Rep& n) { ++n; };

    // The compound ops of a quantity and of its action ref (the quantity undefines the macro):
    // the number target (of type Num) op= the other quantity's number in this unit (+=, -=, %=),
    // or a num or a builtin integer (*=, /=), as on a num (q.on_error(ec) *= 2); then self.
#define LIBQ_UNITS_COMPOUND(Self, Num, target, self)                                \
  template <::q::quantity_like QR2>                                                 \
    requires detail::rescalable_into<QR2, R>                                        \
          && requires(Num& n, const detail::rescaled_into_t<QR2, R>& v) { n += v; } \
  constexpr Self& operator+=(const QR2& q)                                          \
  {                                                                                 \
    target += detail::number_in_unit<R.unit()>(q);                                  \
    return self;                                                                    \
  }                                                                                 \
  template <::q::quantity_like QR2>                                                 \
    requires detail::rescalable_into<QR2, R>                                        \
          && requires(Num& n, const detail::rescaled_into_t<QR2, R>& v) { n -= v; } \
  constexpr Self& operator-=(const QR2& q)                                          \
  {                                                                                 \
    target -= detail::number_in_unit<R.unit()>(q);                                  \
    return self;                                                                    \
  }                                                                                 \
  template <::q::quantity_like QR2>                                                 \
    requires detail::rescalable_into<QR2, R>                                        \
          && requires(Num& n, const detail::rescaled_into_t<QR2, R>& v) { n %= v; } \
  constexpr Self& operator%=(const QR2& q)                                          \
  {                                                                                 \
    target %= detail::number_in_unit<R.unit()>(q);                                  \
    return self;                                                                    \
  }                                                                                 \
  template <num_like V>                                                             \
    requires requires(Num& n, const V& v) { n *= v; }                               \
  constexpr Self& operator*=(const V& v)                                            \
  {                                                                                 \
    target *= v;                                                                    \
    return self;                                                                    \
  }                                                                                 \
  template <::q::detail::step_integer N>                                            \
    requires requires(Num& n, N k) { n *= k; }                                      \
  constexpr Self& operator*=(N k)                                                   \
  {                                                                                 \
    target *= k;                                                                    \
    return self;                                                                    \
  }                                                                                 \
  template <num_like V>                                                             \
    requires requires(Num& n, const V& v) { n /= v; }                               \
  constexpr Self& operator/=(const V& v)                                            \
  {                                                                                 \
    target /= v;                                                                    \
    return self;                                                                    \
  }

    template <class Q, class Ref>
    struct quantity_action_ref
    {
      static constexpr reference R{Q::reference};
      Q&                         Self;
      Ref                        NumRef;

      template <quantity_like QR2>
        requires rescalable_into<QR2, R> && requires(Ref& r, const rescaled_into_t<QR2, R>& v) { r = v; }
      constexpr Q& operator=(const QR2& q)
      {
        NumRef = number_in_unit<R.unit()>(q);
        return Self;
      }
      template <quantity_like QR2>
        requires rescalable_into<QR2, R> && q::detail::proxy_reports_v<Ref>
              && (!requires(Ref& r, const rescaled_into_t<QR2, R>& v) { r = v; })
      Q& operator=(const QR2&) = delete (LIBQ_WHY_never);
      LIBQ_UNITS_COMPOUND(Q, Ref, NumRef, Self)
    };
    template <class Q, class Ref>
    constexpr auto make_action_ref(Q& q, Ref&& r)
    {
      return quantity_action_ref<Q, std::remove_cvref_t<Ref>>{q, std::forward<Ref>(r)};
    }

    // Where a quantity keeps its number (and a point its quantity). A point number (5_q, 1.8288_q)
    // holds no data, so it can sit in a public base: a quantity of one is then a structural type,
    // a template argument (unit<"ftm", 1.8288_q * si::metre>). Any other number stays private.
    template <class T>
    struct public_member
    {
      [[no_unique_address]] T Value;
      constexpr public_member() = default;
      constexpr explicit public_member(const T& v) : Value(v) {}
    };
    template <class T, class Owner>
    class private_member
    {
      friend Owner;
      T Value;

    public:
      constexpr private_member() = default;
      // (The owner builds the value: a consteval store stays in its constructor.)
      constexpr explicit private_member(const T& v) : Value(v) {}
    };
    template <key K, class T>
    using member_holder =
      std::conditional_t<key_grid<K>.Lower == key_grid<K>.Upper, public_member<T>, private_member<T, id<K>>>;
  } // namespace detail

  // A quantity, id<"[0..100] [km/h]">: a number Rep (a num, the key's grid and policy)
  // of the reference R (the key's unit and kind).
  template <key K>
    requires detail::quantity_id_key<K>
  struct id<K> : public detail::member_holder<K, detail::key_rep<K>>
  {
  private:
    static constexpr q::reference R{detail::key_reference<K>};
    using Rep = detail::key_rep<K>;

    static_assert(!R.unit().Scale.Ratio.negative() && !R.unit().Scale.Ratio.is_zero(), LIBQ_UNITS_WHY_SIGN);
    using holder = detail::member_holder<K, Rep>;
    using holder::Value;

  public:
    using rep = Rep;
    static constexpr q::reference  reference = R;
    static constexpr q::unit_value unit      = R.unit();
    static constexpr q::dimension  dimension = dimension_of<R.unit()>();
    // The kind as a value: its tag for a named kind (isq::height), else the expression of its recipe.
    // Compare with ==: q.kind == isq::length.
    static constexpr auto kind = []
    {
      if constexpr (detail::has(R.kind()))
        return kind_t<R.kind()>{};
      else
        return detail::kind_expr{R.derived(), dimension_of<R.unit()>()};
    }();

    constexpr id() = default;

    // From a number and its unit, stored under Rep's policy: id<"[0..100] [m]">{42, si::metre} is 42 m.
    // A num in another unit of the same quantity converts exactly first: Q{n, si::kilo(si::metre)}. A flag or
    // make_policy<F>(ec) goes over the policy for this store, as for a num: Q{v, si::metre, clamp}, Q{q, round_floor}.
    // (Each store twice: constexpr where it runs at run time,
    // consteval where only a constant can make it, detail::runtime_store.)
    template <class V, class Tag, q::detail::one_shot_policy... Pol>
      requires(sizeof...(Pol) <= 1) && detail::tag_store<id, V, Tag, true, Pol...>
    constexpr id(V&& v, Tag, Pol&&... pol)
      : holder(Rep(detail::number_from_tag<id, Tag>(std::forward<V>(v)), std::forward<Pol>(pol)...)) {}
    template <class V, class Tag, q::detail::one_shot_policy... Pol>
      requires(sizeof...(Pol) <= 1) && detail::tag_store<id, V, Tag, false, Pol...>
    consteval id(V&& v, Tag, Pol&&... pol)
      : holder(Rep(detail::number_from_tag<id, Tag>(std::forward<V>(v)), std::forward<Pol>(pol)...)) {}
    // A value computed while compiling, std::cw<v>: Q{std::cw<v>, u} as Q{point, u}, while compiling.
    template <q::detail::constant_number C, class Tag, class... Pol>
      requires(sizeof...(Pol) <= 1) && std::constructible_from<id, q::detail::point_of_t<C>, Tag, Pol...>
    consteval id(C, Tag u, Pol&&... pol) : id(q::detail::point_of_t<C>{}, u, std::forward<Pol>(pol)...) {}
    // x a quantity, converted to R's unit exactly first.
    template <class X, q::detail::one_shot_policy Pol>
      requires detail::castable_from<id, X>
            && std::constructible_from<Rep, decltype(detail::number_in<id>(std::declval<const X&>())), Pol>
    constexpr id(const X& x, Pol&& pol)
      : holder(Rep(detail::number_in<id>(x), std::forward<Pol>(pol))) {}

    // A number alone names no unit.
    template <class V>
      requires detail::bare_number_for<id, V>
    id(V&&) = delete ("units: a number alone has no unit - write Q{42, si::metre}, or "
                                  "42_q * si::metre");
    template <class V, q::detail::one_shot_policy Pol>
      requires detail::bare_number_for<id, V>
    id(V&&, Pol&&) = delete ("units: a number alone has no unit - write Q{v, si::metre, clamp}");
    // A plain number in another unit of the quantity: minutes{90, si::second} is stored once,
    // onto Rep's grid in seconds, and converts exactly.
    template <class V, class Tag, q::detail::one_shot_policy... Pol>
      requires(sizeof...(Pol) <= 1) && detail::twin_store<id, V, Tag, true, Pol...>
    constexpr id(V&& v, Tag, Pol&&... pol)
      : holder(detail::from_twin<id, Tag>(detail::twin_t<id, Tag>(std::forward<V>(v), std::forward<Pol>(pol)...))) {}
    template <class V, class Tag, q::detail::one_shot_policy... Pol>
      requires(sizeof...(Pol) <= 1) && detail::twin_store<id, V, Tag, false, Pol...>
    consteval id(V&& v, Tag, Pol&&... pol)
      : holder(detail::from_twin<id, Tag>(detail::twin_t<id, Tag>(std::forward<V>(v), std::forward<Pol>(pol)...))) {}
    template <class V, class Tag, class... Pol>
      requires detail::foreign_unit_tag<id, Tag>
    id(V&&, Tag, Pol&&...) = delete ("units: Q{v, u} - u is a unit of another quantity than Q's");

    // From another quantity: implicit when the kind converts implicitly and the number, in R's unit,
    // converts implicitly into Rep.
    template <q::quantity_like QR2>
      requires detail::rescalable_into<QR2, R> && std::constructible_from<Rep, detail::rescaled_into_t<QR2, R>>
    constexpr explicit(!std::convertible_to<detail::rescaled_into_t<QR2, R>, Rep>)
      id(const QR2& q)
      : holder(Rep(detail::number_in_unit<R.unit()>(q))) {}
    // Any other quantity names why it does not convert.
    template <q::quantity_like QR2>
      requires detail::rescalable_into<QR2, R> && (!std::constructible_from<Rep, detail::rescaled_into_t<QR2, R>>)
    id(const QR2&) = delete ("units: the number, in this unit, may fall off this quantity's grid - store it with "
                             "Q{q, round_half_away} or Q{q, clamp}, or check it with exact_cast<Q>(q)");
    template <q::quantity_like QR2>
      requires(detail::in_error_of<QR2::reference.unit(), R.unit()>() == detail::in_error::dimension)
    id(const QR2&) = delete ("units: a quantity of another dimension");
    template <q::quantity_like QR2>
      requires(detail::in_error_of<QR2::reference.unit(), R.unit()>() == detail::in_error::pi)
    id(const QR2&) = delete (LIBQ_UNITS_WHY_PI);
    template <q::quantity_like QR2>
      requires(detail::in_error_of<QR2::reference.unit(), R.unit()>() == detail::in_error::none
               && !detail::kind_converts(QR2::reference, R))
    id(const QR2&) = delete ("units: a quantity of another kind - read it as this kind with kind_cast<K>(q)");

    void numerical_value() const = delete ("units: a number alone has no unit - read q.numerical_value_in(si::metre)");

    // The same quantity in unit U: exact, the number's grid rescaled.
    template <q::unit_value U>
      requires detail::in_rescalable<R, U, Rep>
    [[nodiscard]] constexpr auto in() const
    {
      constexpr q::reference to{R.kind(), R.kind_of(), R.derived(), U};
      return detail::make_quantity<to>(detail::rescale<detail::conversion_factor<R.unit(), U>>(Value));
    }
    template <q::unit_key U>
      requires detail::in_rescalable<R, q::unit_t<U>::value, Rep>
    [[nodiscard]] constexpr auto in(q::unit_t<U>) const
    {
      return in<q::unit_t<U>::value>();
    }
    // The number in unit U: q.numerical_value_in(si::metre).
    template <q::unit_key U>
      requires detail::in_rescalable<R, q::unit_t<U>::value, Rep>
    [[nodiscard]] constexpr auto numerical_value_in(q::unit_t<U>) const
    {
      if constexpr (q::unit_t<U>::value == R.unit())
        return Value;
      else
        return detail::value_of(in<q::unit_t<U>::value>());
    }
    template <q::unit_value U>
      requires(detail::in_error_of<R.unit(), U>() == detail::in_error::dimension)
    void in() const = delete ("units: in() - the unit has another dimension");
    template <q::unit_key U>
      requires(detail::in_error_of<R.unit(), q::unit_t<U>::value>() == detail::in_error::dimension)
    void in(q::unit_t<U>) const = delete ("units: in() - the unit has another dimension");
    template <q::unit_value U>
      requires(detail::in_error_of<R.unit(), U>() == detail::in_error::pi)
    void in() const = delete (LIBQ_UNITS_WHY_PI);
    template <q::unit_key U>
      requires(detail::in_error_of<R.unit(), q::unit_t<U>::value>() == detail::in_error::pi)
    void in(q::unit_t<U>) const = delete (LIBQ_UNITS_WHY_PI);

    // A dimensionless quantity is a number: its value in unit one (km/m is ×1000, % is ×1/100), into any num
    // that takes it, implicitly when that number converts implicitly. An angle (a distinct kind) stays a quantity;
    // numerical_value_in(u) reads its number.
    template <num_like T>
      requires detail::number_like_v<R> && std::constructible_from<T, detail::number_t<R, Rep>>
    constexpr explicit(!std::convertible_to<detail::number_t<R, Rep>, T>) operator T() const
    {
      return T(detail::rescale<detail::conversion_factor<R.unit(), q::unit_value{}>>(Value));
    }
    template <num_like T>
      requires(dimension_of(R.unit()) == dim_one && !detail::number_like_v<R>)
    operator T() const = delete ("units: an angle (a distinct kind) or a pi-scaled ratio is no plain "
                                 "number - read numerical_value_in(si::radian), or value_cast it first");

    // A dimensionless quantity's number as a built-in, as num's to<T>(): its value in unit one (5 % is 1/20),
    // under the same rule as the conversion above.
    template <typename T, class... Pol>
      requires detail::number_like_v<R>
            && requires(const detail::number_t<R, Rep>& n, Pol&&... pol) { q::to<T>(n, pol...); }
    [[nodiscard]] constexpr auto to(Pol&&... pol) const
    {
      return q::to<T>(detail::rescale<detail::conversion_factor<R.unit(), q::unit_value{}>>(Value), pol...);
    }

    [[nodiscard]] constexpr auto operator+() const { return detail::make_quantity<R>(+Value); }
    [[nodiscard]] constexpr auto operator-() const { return detail::make_quantity<R>(-Value); }

    // Compound assignment keeps the type: the number is stored back under Rep's policy (checked by default);
    // a builtin integer scales the number as on a num (q *= 2).
    LIBQ_UNITS_COMPOUND(id, Rep, Value, *this)
#undef LIBQ_UNITS_COMPOUND

    // A compound assignment whose result the grids cannot prove to fit Rep is deleted with the fix, as on a num.
#define LIBQ_UNITS_WHY_unproven                                                                       \
  "units: the result may fall outside this quantity's number at run time - store with clamp or wrap " \
  "(q.with(clamp) += d), report with q.on_error(ec) += d or q.on_error(f) += d, or opt out with unsafe"
    template <q::quantity_like QR2>
      requires detail::rescalable_into<QR2, R>
            && detail::needs_channel<Rep, detail::rescaled_into_t<QR2, R>, detail::plus_assign>
    id& operator+=(const QR2&) = delete (LIBQ_UNITS_WHY_unproven);
    template <q::quantity_like QR2>
      requires detail::rescalable_into<QR2, R>
            && detail::needs_channel<Rep, detail::rescaled_into_t<QR2, R>, detail::minus_assign>
    id& operator-=(const QR2&) = delete (LIBQ_UNITS_WHY_unproven);
    template <num_like V>
      requires detail::needs_channel<Rep, V, detail::times_assign>
    id& operator*=(const V&) = delete (LIBQ_UNITS_WHY_unproven);
    template <num_like V>
      requires detail::needs_channel<Rep, V, detail::divide_assign>
    id& operator/=(const V&) = delete (LIBQ_UNITS_WHY_unproven);
#undef LIBQ_UNITS_WHY_unproven
    template <q::quantity_like QR2>
      requires detail::rescalable_into<QR2, R>
            && detail::needs_channel<Rep, detail::rescaled_into_t<QR2, R>, detail::modulo_assign>
    id& operator%=(const QR2&) = delete (
      "units: the divisor's grid holds 0, or the remainder may miss this quantity's number - report it with "
      "q.on_error(ec) %= d, or give the divisor a grid without 0");

    // One notch of the number up or down, as on a num, under Rep's policy.
    constexpr id& operator++()
      requires requires(Rep& n) { ++n; }
    {
      ++Value;
      return *this;
    }
    constexpr id& operator--()
      requires requires(Rep& n) { --n; }
    {
      --Value;
      return *this;
    }
    constexpr id operator++(int)
      requires requires(Rep& n) { ++n; }
    {
      id old{*this};
      ++Value;
      return old;
    }
    constexpr id operator--(int)
      requires requires(Rep& n) { --n; }
    {
      id old{*this};
      --Value;
      return old;
    }
#define LIBQ_UNITS_WHY_step                                                                                        \
  "units: ++ and -- may step out of this quantity's number - use a clamp or wrap number, q.on_error(ec) += step, " \
  "or iterate with a cursor"
    id& operator++() requires detail::step_needs_channel<Rep> = delete (LIBQ_UNITS_WHY_step);
    id& operator--() requires detail::step_needs_channel<Rep> = delete (LIBQ_UNITS_WHY_step);
    id  operator++(int) requires detail::step_needs_channel<Rep> = delete (LIBQ_UNITS_WHY_step);
    id  operator--(int) requires detail::step_needs_channel<Rep> = delete (LIBQ_UNITS_WHY_step);
#undef LIBQ_UNITS_WHY_step

    // step(), from_step(i): the number's count of notches above Lower, and back, as on a num:
    // Q where every i is a step of Q, else a std::expected<Q, error>; a flag may follow (from_step(i, clamp)).
    [[nodiscard]] constexpr auto step() const noexcept
      requires requires(const Rep& n) { n.step(); }
    {
      return Value.step();
    }
    template <class I, class... Pol>
      requires(sizeof...(Pol) <= 1) && requires(const I& i, Pol&&... pol) { Rep::from_step(i, pol...); }
    [[nodiscard]] static constexpr auto from_step(const I& i, Pol&&... pol)
    {
      return detail::lift_to<id>(Rep::from_step(i, std::forward<Pol>(pol)...));
    }

    // *t of a quantity cursor (cursor<Q, Step>):
    // its value as a quantity of Q's grid without the end, as on a num cursor.
    [[nodiscard]] constexpr auto operator*() const
      requires requires(const Rep& n) { *n; }
    {
      return detail::make_quantity<R>(*Value);
    }

    // A store with a hook, as on a num: q.on_wrap(f) += d calls f(q, carry) when the sum wraps. Stores take quantities;
    // f gets the quantity, then the carry (a count of periods), the overshoot (a quantity) or the error.
    template <class F>
    [[nodiscard]] constexpr auto on_wrap(F&& f)
    {
      return detail::make_action_ref(*this, Value.on_wrap(detail::on_quantity(*this, std::forward<F>(f))));
    }
    template <class F>
    [[nodiscard]] constexpr auto on_clamp(F&& f)
    {
      return detail::make_action_ref(*this, Value.on_clamp(detail::on_quantity_clamp(*this, std::forward<F>(f))));
    }
    template <class F>
      requires(!std::same_as<std::remove_cvref_t<F>, error>)
    [[nodiscard]] constexpr auto on_error(F&& f)
    {
      return detail::make_action_ref(*this, Value.on_error(detail::on_quantity(*this, std::forward<F>(f))));
    }

    // A store under other flags, as num's with(clamp): its =, += and -= take quantities, *= and /= numbers.
    // on_error(ec) sets ec on a failure; a flag may follow, on_error(ec, round_floor).
    template <q::detail::store_flags Pol>
    [[nodiscard]] constexpr auto with(Pol&& pol) &
    {
      return detail::make_action_ref(*this, Value.with(pol));
    }
    template <class E, class... Pol>
      requires(std::same_as<E, error> || std::same_as<E, error_set>) && q::detail::optional_flags<Pol...>
    [[nodiscard]] constexpr auto on_error(E& e, Pol&&... pol)
    {
      return detail::make_action_ref(*this, Value.on_error(e, pol...));
    }
    template <policy_flag F>
    void with() const = delete (LIBQ_WHY_flag_argument);
    template <policy_flag F, class E>
    void on_error(E&) = delete (LIBQ_WHY_flag_argument);

    // Rep's try_make of a number and its unit, with flags for the store:
    // Q::try_make(12.5, si::metre, clamp), an expected quantity.
    template <class V, class Tag, class... Pol>
      requires q::detail::optional_flags<Pol...> && detail::number_in_tag<id, V, Tag>
            && requires(const V& v, Pol&&... pol) { Rep::try_make(detail::number_from_tag<id, Tag>(v), pol...); }
    [[nodiscard]] static constexpr auto try_make(const V& v, Tag, Pol&&... pol)
    {
      return detail::make_quantity<R>(Rep::try_make(detail::number_from_tag<id, Tag>(v), pol...));
    }
    template <class V, class Tag, class... Pol>
      requires q::detail::optional_flags<Pol...> && detail::raw_in_twin<id, V, Tag>
            && requires(const V& v, Pol&&... pol) { detail::twin_t<id, Tag>::try_make(v, pol...); }
    [[nodiscard]] static constexpr auto try_make(const V& v, Tag, Pol&&... pol)
    {
      return detail::make_quantity<R>(detail::from_twin<id, Tag>(detail::twin_t<id, Tag>::try_make(v, pol...)));
    }
    template <num_like V, class Tag, class... Pol>
      requires q::detail::optional_flags<Pol...> && detail::number_in_tag<id, V, Tag>
            && (!requires(const V& v, Pol&&... pol) { Rep::try_make(detail::number_from_tag<id, Tag>(v), pol...); })
    static void try_make(const V&, Tag, Pol&&...) = delete (LIBQ_WHY_never);
    template <class V>
    static void try_make(const V&) = delete ("units: a number alone has no unit - write Q::try_make(v, si::metre)");
    template <policy_flag F, class V, class Tag>
    static void try_make(const V&, Tag) = delete (LIBQ_WHY_flag_argument);

  private:
    friend struct detail::quantity_access;
    struct from_number {};
    template <class V>
    constexpr id(from_number, V&& v) : holder(Rep(std::forward<V>(v))) {}
  };

  // A quantity chains through num's expected-lift operators:
  // a division by a grid holding 0 and the rest of the expression stay one std::expected.
} // namespace q
namespace q::detail
{
  template <class Q>
    requires is_quantity_v<Q>
  inline constexpr bool lift_operand_v<Q> = true;

  // f on a quantity's number, and Q on its number's twin under a call's flags (id/detail/core.hpp).
  template <class Q>
    requires is_quantity_v<Q>
  struct map_numbers<Q>
  {
    template <class F>
    static constexpr auto apply(const Q& q, F f)
    {
      return make_quantity<Q::reference>(f(value_of(q)));
    }
  };
  template <class Q, policy_flag F>
    requires is_quantity_v<Q>
  struct store_twin<Q, F>
  {
    using number = store_twin<typename Q::rep, F>;
    using type   = with_rep_t<Q, typename number::type>;
    template <class V>
    static constexpr auto back(const V& v)
    {
      if constexpr (is_expected_v<V>)
        return v.transform([](const auto& x) { return back(x); });
      else
        return quantity_access::make<Q>(number::back(value_of(v)));
    }
  };

  // cursor<Q, Step>, values<Q> and end(t) step over Q's number in Q's unit.
  template <class Q>
    requires is_quantity_v<Q>
  struct stepping<Q>
  {
    using number = typename Q::rep;
    template <class N>
    using rebind = with_rep_t<Q, N>;
    template <class N>
    static constexpr rebind<N> make(const N& n)
    {
      return q::detail::quantity_access::make<rebind<N>>(n);
    }
  };
} // namespace q::detail
namespace q
{

  // Construction: number * unit, number * kind[unit]. A raw scalar has no grid.
  // (reference_of(Tag{}): a tag's reference is its type's; the object, a function parameter, is no constant.)
  template <num_like V, detail::reference_tag Tag>
  [[nodiscard]] constexpr auto operator*(const V& v, Tag)
  {
    return detail::make_quantity<reference_of(Tag{})>(v);
  }
  template <class N, detail::reference_tag Tag>
    requires std::is_arithmetic_v<N>
  void operator*(N, Tag)
    = delete ("units: a raw number has no grid - write 42_q * unit, or Q{42, unit} into a quantity type Q");
  // number / unit: 5 / s.
  template <num_like V, unit_key U>
  [[nodiscard]] constexpr auto operator/(const V& v, unit_t<U>)
  {
    return detail::make_quantity<reference_of(detail::unit_pow(unit_t<U>::value, -1))>(v);
  }

  // A magnitude scales a quantity's unit, not its number: pi * q is q in [π·unit],
  // exact and free (value_cast to a plain unit rounds π once, units/math.hpp). q / pi likewise.
  // A magnitude times a number: the number in the scaled unit one ([π]), so pi * 2_q * si::second is 2 in [π s].
  namespace detail
  {
    template <magnitude M, quantity_like QR>
    constexpr auto scaled_quantity(const QR& q)
    {
      constexpr q::reference R{QR::reference.with_unit(unit_scaled(QR::reference.unit(), M))};
      return quantity_access::make<id<quantity_key<R, typename QR::rep>>>(value_of(q));
    }
    template <magnitude M, num_like V>
    constexpr auto scaled_number(const V& v)
    {
      return quantity_access::make<id<quantity_key<reference_of(unit_scaled(unit_value{}, M)), V>>>(v);
    }
  } // namespace detail
  template <magnitude M, quantity_like QR>
  [[nodiscard]] constexpr auto operator*(detail::mag_t<M>, const QR& q)
  {
    return detail::scaled_quantity<M>(q);
  }
  template <quantity_like QR, magnitude M>
  [[nodiscard]] constexpr auto operator*(const QR& q, detail::mag_t<M>)
  {
    return detail::scaled_quantity<M>(q);
  }
  template <quantity_like QR, magnitude M>
  [[nodiscard]] constexpr auto operator/(const QR& q, detail::mag_t<M>)
  {
    return detail::scaled_quantity<magnitude{} / M>(q);
  }
  template <magnitude M, num_like V>
  [[nodiscard]] constexpr auto operator*(detail::mag_t<M>, const V& v)
  {
    return detail::scaled_number<M>(v);
  }
  template <num_like V, magnitude M>
  [[nodiscard]] constexpr auto operator*(const V& v, detail::mag_t<M>)
  {
    return detail::scaled_number<M>(v);
  }

  namespace detail
  {
    template <reference A, reference B>
    consteval reference sum_reference()
    {
      static_assert(dimension_of<A.unit()>() == dimension_of<B.unit()>(),
                    "units: adding or comparing quantities of different dimensions");
      constexpr kind_result s{common_kind(A, B)};
      static_assert(s.Ok, "units: adding or comparing quantities of different kinds");
      static constexpr reference sum = s.R.with_unit(common_unit(A.unit(), B.unit())); // (once)
      return sum;
    }

    // Why a sum or comparison of A and B is a unit error, if it is:
    // other dimensions or kinds, or no common unit. Each reason is a deleted overload with its message.
    // Dimensions that differ only in basis vectors are a blade error: their sum is a multivector (units/geoalg.hpp).
    enum class sum_error : unsigned char { none, dimensions, blades, kinds, pi };

    template <reference A, reference B>
    consteval sum_error sum_error_of()
    {
      static constexpr sum_error why = [] // (once for each pair, as dimension_of<U>)
      {
        constexpr dimension da{dimension_of<A.unit()>()}, db{dimension_of<B.unit()>()};
        if (da != db)
          return same_outside_blade(da, db) ? sum_error::blades : sum_error::dimensions;
        if (!common_kind(A, B).Ok)
          return sum_error::kinds;
        if (magnitude_of<A.unit()>().Pi != magnitude_of<B.unit()>().Pi)
          return sum_error::pi;
        return sum_error::none;
      }();
      return why;
    }
    template <reference A, reference B>
    consteval bool sum_diagnosed()
    {
      return sum_error_of<A, B>() != sum_error::none;
    }
    // Two quantities of different blades: units/geoalg.hpp adds them,
    // its overloads more constrained than the deleted ones here.
    template <class QA, class QB, sum_error E>
    concept sum_error_is = sum_error_of<QA::reference, QB::reference>() == E;
    template <class QA, class QB>
    concept blade_sum = sum_error_is<QA, QB, sum_error::blades>;
    // A number and a quantity of a blade without a unit (3 + 4 i).
    template <class Q>
    concept number_blade_sum = has_basis(dimension_of(Q::reference.unit()))
                            && same_outside_blade(dimension_of(Q::reference.unit()), dim_one);

    // Whether the quantities QA and QB have a common unit (no sum diagnostic) and both numbers rescale to it.
    template <class QA, class QB>
    concept common_rescalable =
      (!sum_diagnosed<QA::reference, QB::reference>())
      && rescalable<QA::reference.unit(), sum_reference<QA::reference, QB::reference>().unit(), typename QA::rep>
      && rescalable<QB::reference.unit(), sum_reference<QA::reference, QB::reference>().unit(), typename QB::rep>;
    // QA's number in QA and QB's common unit.
    template <class QA, class QB>
    using common_number_t = rescaled_t<QA::reference, sum_reference<QA::reference, QB::reference>(), typename QA::rep>;

    // The quantities QA and QB add (subtract, compare, …: Op) in their common unit.
    template <class QA, class QB, char Op>
    concept summable = common_rescalable<QA, QB> && number_op<common_number_t<QA, QB>, common_number_t<QB, QA>, Op>;

    template <reference A, reference B, int Sign>
    consteval reference product_reference()
    {
      const unit_value u{unit_mul(A.unit(), B.unit(), Sign)};
      return kind_product(A, B, Sign, u);
    }

    // q's number in the common unit of A and B: the unit of their sum.
    template <reference A, reference B, quantity_like QR>
    constexpr auto in_common_unit(const QR& q)
    {
      return number_in_unit<sum_reference<A, B>().unit()>(q);
    }
    // f of a's and b's numbers in their common unit; common_quantity: as a quantity of their sum's reference.
    template <class QA, class QB, class F>
    constexpr auto in_common(const QA& a, const QB& b, F f)
    {
      constexpr reference A{QA::reference}, B{QB::reference};
      return f(in_common_unit<A, B>(a), in_common_unit<A, B>(b));
    }
    template <class QA, class QB, class F>
    constexpr auto common_quantity(const QA& a, const QB& b, F f)
    {
      return make_quantity<sum_reference<QA::reference, QB::reference>()>(in_common(a, b, f));
    }
  } // namespace detail

  // (== returns a bool, named: the rewritten != asks for it before the body is deduced.)
#define LIBQ_UNITS_SUM_OP(ret, op, Op, as)                                        \
  template <quantity_like QA, quantity_like QB>                                   \
    requires detail::summable<QA, QB, Op>                                         \
  [[nodiscard]] constexpr ret operator op(const QA& a, const QB& b)               \
  {                                                                               \
    return detail::as(a, b, [](const auto& x, const auto& y) { return x op y; }); \
  }
  LIBQ_UNITS_SUM_OP(auto, +, '+', common_quantity)
  LIBQ_UNITS_SUM_OP(auto, -, '-', common_quantity)
  LIBQ_UNITS_SUM_OP(auto, %, '%', common_quantity)
  LIBQ_UNITS_SUM_OP(bool, ==, '=', in_common)
  LIBQ_UNITS_SUM_OP(auto, <=>, '<', in_common)
#undef LIBQ_UNITS_SUM_OP

  // A unit compares as one of itself, under the rule of two quantities: len == si::metre is len == 1 m,
  // q * inverse(q) == one; a plain number only with a dimensionless unit (one == 1, below).
  // −u is the quantity −1 u: i * i == -one.
  template <class X, detail::reference_tag Tag>
    requires(!detail::is_reference_tag_v<X>) && requires(const X& x, Tag t) { x == 1_q * t; }
  [[nodiscard]] constexpr bool operator==(const X& x, Tag t)
  {
    return x == 1_q * t;
  }
  template <class X, detail::reference_tag Tag>
    requires(!detail::is_reference_tag_v<X>) && requires(const X& x, Tag t) { x <=> 1_q * t; }
  [[nodiscard]] constexpr auto operator<=>(const X& x, Tag t)
  {
    return x <=> 1_q * t;
  }
  template <detail::reference_tag Tag>
  [[nodiscard]] constexpr auto operator-(Tag t)
  {
    return -1_q * t;
  }

  // Two units (or kind[unit] references) compare as one of each, under the same rule:
  // km == mag<1000> * m, i * j == k, si::metre < km. Not units whose points count from different zeros (℃ and K);
  // a unit without an origin of its own is a step and compares with either. (std::same_as tells the same unit.)
  namespace detail
  {
    template <class A, class B, sum_error E>
    concept tag_error_is = sum_error_of<reference_of_tag<A>, reference_of_tag<B>>() == E;
    template <class A, class B>
    concept tag_origins_differ = has(origin_of_unit(tag_unit<A>)) && has(origin_of_unit(tag_unit<B>))
                              && !same_place(origin_of_unit(tag_unit<A>), origin_of_unit(tag_unit<B>));
  } // namespace detail
  template <detail::reference_tag A, detail::reference_tag B>
    requires(!detail::tag_origins_differ<A, B>) && requires(A a, B b) { 1_q * a == 1_q * b; }
  consteval bool operator==(A a, B b)
  {
    return 1_q * a == 1_q * b;
  }
  template <detail::reference_tag A, detail::reference_tag B>
    requires(!detail::tag_origins_differ<A, B>) && requires(A a, B b) { 1_q * a <=> 1_q * b; }
  consteval auto operator<=>(A a, B b)
  {
    return 1_q * a <=> 1_q * b;
  }
#define LIBQ_UNITS_TAG_DELETED(ret, op)                                                                      \
  template <detail::reference_tag A, detail::reference_tag B>                                                \
    requires detail::tag_error_is<A, B, detail::sum_error::dimensions>                                       \
  ret op(A, B) = delete ("units: comparing units of different dimensions");                                  \
  template <detail::reference_tag A, detail::reference_tag B>                                                \
    requires detail::tag_error_is<A, B, detail::sum_error::kinds>                                            \
  ret op(A, B) = delete ("units: comparing units of different kinds");                                       \
  template <detail::reference_tag A, detail::reference_tag B>                                                \
    requires detail::tag_error_is<A, B, detail::sum_error::pi>                                               \
  ret op(A, B) = delete ("units: no common unit of a pi multiple and a rational one - compare quantities "   \
                         "after a value_cast");                                                              \
  template <detail::reference_tag A, detail::reference_tag B>                                                \
    requires detail::tag_error_is<A, B, detail::sum_error::none> && detail::tag_origins_differ<A, B>         \
  ret op(A, B) = delete ("units: comparing units of different origins: their points count from different "   \
                         "zeros (℃ from the ice point, K from absolute zero) - compare one step of each as " \
                         "quantities, 1_q * si::degree_Celsius == 1_q * si::kelvin, or cast a point to the " \
                         "other's scale, p.point_in(si::kelvin) == q");
  LIBQ_UNITS_TAG_DELETED(bool, operator==)
  LIBQ_UNITS_TAG_DELETED(std::strong_ordering, operator<=>)
#undef LIBQ_UNITS_TAG_DELETED
  // (Two blades compare with <q/units/geoalg.hpp>, as their quantities do; they have no order.)
  template <detail::reference_tag A, detail::reference_tag B>
    requires detail::tag_error_is<A, B, detail::sum_error::blades>
  std::strong_ordering operator<=>(A, B) = delete ("units: units of different blades have no order");

  // The same in arithmetic: x + u is x + 1 u, and so are x - u, u ± x, u ± v, x += u, x -= u, x % u, divmod(x, u)
  // and u * x for a quantity, a point or a multivector x (a number times a unit stays the way to make a quantity):
  // jar += international::pound, divmod(t, si::hour), 3_q + x * x, e1 * v.
  // An expected's own operators apply these to its value.
  namespace detail
  {
    template <class X, class Tag>
    concept unit_operand = is_reference_tag_v<Tag> && !is_reference_tag_v<X> && !is_expected_v<X>;
  } // namespace detail
#define LIBQ_UNITS_UNIT_OP(op)                                                               \
  template <class X, detail::reference_tag Tag>                                              \
    requires detail::unit_operand<X, Tag> && requires(const X& x, Tag t) { x op (1_q * t); } \
  [[nodiscard]] constexpr auto operator op(const X& x, Tag t)                                \
  {                                                                                          \
    return x op (1_q * t);                                                                   \
  }
#define LIBQ_UNITS_UNIT_OP_LEFT(op)                                                        \
  template <detail::reference_tag Tag, class X>                                            \
    requires detail::unit_operand<X, Tag> && requires(Tag t, const X& x) { 1_q * t op x; } \
  [[nodiscard]] constexpr auto operator op(Tag t, const X& x)                              \
  {                                                                                        \
    return 1_q * t op x;                                                                   \
  }                                                                                        \
  template <detail::reference_tag A, detail::reference_tag B>                              \
    requires requires(A a, B b) { 1_q * a op 1_q * b; }                                    \
  [[nodiscard]] constexpr auto operator op(A a, B b)                                       \
  {                                                                                        \
    return 1_q * a op 1_q * b;                                                             \
  }
  LIBQ_UNITS_UNIT_OP(+)
  LIBQ_UNITS_UNIT_OP(-)
  LIBQ_UNITS_UNIT_OP(%)
  LIBQ_UNITS_UNIT_OP_LEFT(+)
  LIBQ_UNITS_UNIT_OP_LEFT(-)
#undef LIBQ_UNITS_UNIT_OP_LEFT
#undef LIBQ_UNITS_UNIT_OP
  template <class X, detail::reference_tag Tag>
    requires requires(X&& x, Tag t) { std::forward<X>(x) += 1_q * t; }
  constexpr decltype(auto) operator+=(X&& x, Tag t) // an action ref too: q.on_wrap(f) += u
  {
    return std::forward<X>(x) += 1_q * t;
  }
  template <class X, detail::reference_tag Tag>
    requires requires(X&& x, Tag t) { std::forward<X>(x) -= 1_q * t; }
  constexpr decltype(auto) operator-=(X&& x, Tag t)
  {
    return std::forward<X>(x) -= 1_q * t;
  }
  template <class X, detail::reference_tag Tag>
    requires requires(X&& x, Tag t) { std::forward<X>(x) %= 1_q * t; }
  constexpr decltype(auto) operator%=(X&& x, Tag t)
  {
    return std::forward<X>(x) %= 1_q * t;
  }
  template <detail::reference_tag Tag, class X>
    requires detail::unit_operand<X, Tag> && (!num_like<X>) && requires(Tag t, const X& x) { 1_q * t * x; }
  [[nodiscard]] constexpr auto operator*(Tag t, const X& x)
  {
    return 1_q * t * x;
  }

  // min, max and midpoint of two quantities of one kind, in their common unit as + takes it;
  // the number is num's min, max or midpoint (exact).
  template <quantity_like QA, quantity_like QB>
    requires detail::summable<QA, QB, '<'>
  [[nodiscard]] constexpr auto min(const QA& a, const QB& b)
  {
    return detail::common_quantity(a, b, [](const auto& x, const auto& y) { return q::min(x, y); });
  }
  template <quantity_like QA, quantity_like QB>
    requires detail::summable<QA, QB, '<'>
  [[nodiscard]] constexpr auto max(const QA& a, const QB& b)
  {
    return detail::common_quantity(a, b, [](const auto& x, const auto& y) { return q::max(x, y); });
  }
  template <quantity_like QA, quantity_like QB>
    requires detail::summable<QA, QB, '+'>
  [[nodiscard]] constexpr auto midpoint(const QA& a, const QB& b)
  {
    return detail::common_quantity(a, b, [](const auto& x, const auto& y) { return q::midpoint(x, y); });
  }

  // A dimensionless quantity that is a plain number (5 %, 2 one, i * i: no kind, no pi, no blade) meets numbers.
  // A comparison needs no grid: any number a num compares with, against the quantity's value in unit one
  // (5 % == 0.05_q, 5 % < 1). Arithmetic takes the number's grid, so the number is a num, in unit one,
  // and the rule of two quantities applies: 5 % + 1_q is 105 %, and so are -, %, min, max, midpoint, q += n and q -= n.
  // A builtin integer has no grid: 5 % + 1 is ill-formed, as x + 1 is on a num.
  namespace detail
  {
    template <class Q>
    concept number_quantity = quantity_like<Q> && number_like_v<Q::reference>;
    // A number quantity or its action ref: q.with(clamp) += 1_q.
    template <class X>
    inline constexpr bool number_target_v = number_quantity<X>;
    template <class Q, class Ref>
    inline constexpr bool number_target_v<quantity_action_ref<Q, Ref>> = number_quantity<Q>;
    template <class N>
    concept compared_number = num_like<N> || exact_scalar<N> || constant_number<N>;
    // x's number as a num: a num itself, or a dimensionless quantity's (in unit one).
    template <class X>
    constexpr auto number_of(const X& x)
    {
      if constexpr (num_like<X>)
        return x;
      else
      {
        static_assert(quantity_like<X> && number_like_v<X::reference>,
                      "units: the argument must be a number - a num or a dimensionless quantity");
        return rescale<conversion_factor<X::reference.unit(), unit_value{}>>(value_of(x));
      }
    }
  } // namespace detail

  template <detail::number_quantity Q, detail::compared_number N>
    requires requires(const Q& q, const N& n) { detail::number_of(q) == n; }
  [[nodiscard]] constexpr bool operator==(const Q& q, const N& n)
  {
    return detail::number_of(q) == n;
  }
  template <detail::number_quantity Q, detail::compared_number N>
    requires requires(const Q& q, const N& n) { detail::number_of(q) <=> n; }
  [[nodiscard]] constexpr auto operator<=>(const Q& q, const N& n)
  {
    return detail::number_of(q) <=> n;
  }

#define LIBQ_UNITS_NUMBER_OP(op)                                            \
  template <detail::number_quantity Q, num_like N>                          \
    requires requires(const Q& q, const N& n) { q op (n * one); }           \
  [[nodiscard]] constexpr auto operator op(const Q& q, const N& n)          \
  {                                                                         \
    return q op (n * one);                                                  \
  }                                                                         \
  template <num_like N, detail::number_quantity Q>                          \
    requires requires(const N& n, const Q& q) { (n * one) op q; }           \
  [[nodiscard]] constexpr auto operator op(const N& n, const Q& q)          \
  {                                                                         \
    return (n * one) op q;                                                  \
  }
#define LIBQ_UNITS_NUMBER_FN(name)                                          \
  template <detail::number_quantity Q, num_like N>                          \
    requires requires(const Q& q, const N& n) { name(q, n * one); }         \
  [[nodiscard]] constexpr auto name(const Q& q, const N& n)                 \
  {                                                                         \
    return name(q, n * one);                                                \
  }                                                                         \
  template <num_like N, detail::number_quantity Q>                          \
    requires requires(const N& n, const Q& q) { name(n * one, q); }         \
  [[nodiscard]] constexpr auto name(const N& n, const Q& q)                 \
  {                                                                         \
    return name(n * one, q);                                                \
  }
#define LIBQ_UNITS_NUMBER_ASSIGN(op)                                                      \
  template <class X, num_like N>                                                          \
    requires detail::number_target_v<std::remove_cvref_t<X>>                              \
          && requires(X&& x, const N& n) { std::forward<X>(x) op (n * one); }             \
  constexpr decltype(auto) operator op(X&& x, const N& n)                                 \
  {                                                                                       \
    return std::forward<X>(x) op (n * one);                                               \
  }
  LIBQ_UNITS_NUMBER_OP(+)
  LIBQ_UNITS_NUMBER_OP(-)
  LIBQ_UNITS_NUMBER_OP(%)
  LIBQ_UNITS_NUMBER_FN(min)
  LIBQ_UNITS_NUMBER_FN(max)
  LIBQ_UNITS_NUMBER_FN(midpoint)
  LIBQ_UNITS_NUMBER_ASSIGN(+=)
  LIBQ_UNITS_NUMBER_ASSIGN(-=)
  // No raw scalars: 5 % + 1 needs a grid for the 1.
#define LIBQ_UNITS_NUMBER_NO_SCALAR(op)                                                         \
  template <detail::number_quantity Q, class N>                                                 \
    requires std::is_arithmetic_v<N>                                                            \
  void operator op(const Q&, N) = delete ("units: a raw number has no grid - write 1_q, not 1"); \
  template <class N, detail::number_quantity Q>                                                 \
    requires std::is_arithmetic_v<N>                                                            \
  void operator op(N, const Q&) = delete ("units: a raw number has no grid - write 1_q, not 1");
  LIBQ_UNITS_NUMBER_NO_SCALAR(+)
  LIBQ_UNITS_NUMBER_NO_SCALAR(-)
  LIBQ_UNITS_NUMBER_NO_SCALAR(%)
#undef LIBQ_UNITS_NUMBER_NO_SCALAR
#undef LIBQ_UNITS_NUMBER_ASSIGN
#undef LIBQ_UNITS_NUMBER_FN
#undef LIBQ_UNITS_NUMBER_OP

  // A sum, difference, remainder or comparison of two units that cannot meet:
  // a deleted overload per reason, so a requires-test is false and a call says why.
#define LIBQ_UNITS_SUM_DELETED(ret, op, blades)                                          \
  template <quantity_like QA, quantity_like QB>                                          \
    requires detail::sum_error_is<QA, QB, detail::sum_error::dimensions>                 \
  ret op(const QA&, const QB&)                                                           \
    = delete ("units: adding or comparing quantities of different dimensions");          \
  template <quantity_like QA, quantity_like QB>                                          \
    requires detail::blade_sum<QA, QB>                                                   \
  ret op(const QA&, const QB&) = delete (blades);                                        \
  template <quantity_like QA, quantity_like QB>                                          \
    requires detail::sum_error_is<QA, QB, detail::sum_error::kinds>                      \
  ret op(const QA&, const QB&)                                                           \
    = delete ("units: adding or comparing quantities of different kinds");               \
  template <quantity_like QA, quantity_like QB>                                          \
    requires detail::sum_error_is<QA, QB, detail::sum_error::pi>                         \
  ret op(const QA&, const QB&)                                                           \
    = delete ("units: no common unit of a pi multiple and a rational one - convert one " \
              "side with value_cast first");
#define LIBQ_UNITS_WHY_GEOALG \
  "units: quantities of different blades add to a multivector - include <q/units/geoalg.hpp>"
#define LIBQ_UNITS_WHY_ORDER "units: quantities of different blades have no order and no remainder"
  LIBQ_UNITS_SUM_DELETED(void, operator+, LIBQ_UNITS_WHY_GEOALG)
  LIBQ_UNITS_SUM_DELETED(void, operator-, LIBQ_UNITS_WHY_GEOALG)
  LIBQ_UNITS_SUM_DELETED(void, operator%, LIBQ_UNITS_WHY_ORDER)
  LIBQ_UNITS_SUM_DELETED(bool, operator==, LIBQ_UNITS_WHY_GEOALG)
  LIBQ_UNITS_SUM_DELETED(std::strong_ordering, operator<=>, LIBQ_UNITS_WHY_ORDER)
  LIBQ_UNITS_SUM_DELETED(void, min, LIBQ_UNITS_WHY_ORDER)
  LIBQ_UNITS_SUM_DELETED(void, max, LIBQ_UNITS_WHY_ORDER)
  LIBQ_UNITS_SUM_DELETED(void, midpoint, LIBQ_UNITS_WHY_ORDER)
#undef LIBQ_UNITS_SUM_DELETED

  // A number plus a quantity of a blade: a multivector too.
  template <num_like V, quantity_like QA>
    requires detail::number_blade_sum<QA>
  void operator+(const V&, const QA&) = delete (LIBQ_UNITS_WHY_GEOALG);
  template <quantity_like QA, num_like V>
    requires detail::number_blade_sum<QA>
  void operator+(const QA&, const V&) = delete (LIBQ_UNITS_WHY_GEOALG);
  template <num_like V, quantity_like QA>
    requires detail::number_blade_sum<QA>
  void operator-(const V&, const QA&) = delete (LIBQ_UNITS_WHY_GEOALG);
  template <quantity_like QA, num_like V>
    requires detail::number_blade_sum<QA>
  void operator-(const QA&, const V&) = delete (LIBQ_UNITS_WHY_GEOALG);
#undef LIBQ_UNITS_WHY_ORDER

  // Products of quantities (the units multiply), and a quantity scaled by a dimensionless number, a num.
  template <quantity_like QA, quantity_like QB>
    requires detail::number_op<typename QA::rep, typename QB::rep, '*'>
  [[nodiscard]] constexpr auto operator*(const QA& a, const QB& b)
  {
    constexpr q::reference A{QA::reference}, B{QB::reference};
    constexpr auto         R{detail::product_reference<A, B, 1>()}; // (named, so that Clang shows why it fails)
    return detail::make_quantity<R>(q::detail::value_of(a) * q::detail::value_of(b));
  }
  template <quantity_like QA, num_like V>
    requires detail::number_op<typename QA::rep, V, '*'>
  [[nodiscard]] constexpr auto operator*(const QA& a, const V& v)
  {
    constexpr q::reference A{QA::reference};
    return detail::make_quantity<A>(q::detail::value_of(a) * v);
  }
  template <num_like V, quantity_like QA>
    requires detail::number_op<V, typename QA::rep, '*'>
  [[nodiscard]] constexpr auto operator*(const V& v, const QA& a)
  {
    constexpr q::reference A{QA::reference};
    return detail::make_quantity<A>(v * q::detail::value_of(a));
  }
  // Quotients likewise: the free div below.
  template <quantity_like QA, quantity_like QB>
    requires detail::number_op<typename QA::rep, typename QB::rep, '/'>
  [[nodiscard]] constexpr auto operator/(const QA& a, const QB& b)
  {
    return div(a, b);
  }
  template <quantity_like QA, num_like V>
    requires detail::number_op<typename QA::rep, V, '/'>
  [[nodiscard]] constexpr auto operator/(const QA& a, const V& v)
  {
    return div(a, v);
  }
  template <num_like V, quantity_like QA>
    requires detail::number_op<V, typename QA::rep, '/'>
  [[nodiscard]] constexpr auto operator/(const V& v, const QA& a)
  {
    return div(v, a);
  }
  // A quantity times a unit: (5 * m) / s.
  template <quantity_like QA, detail::reference_tag Tag>
  [[nodiscard]] constexpr auto operator*(const QA& a, Tag)
  {
    constexpr q::reference A{QA::reference};
    return detail::make_quantity<detail::product_reference<A, reference_of(Tag{}), 1>()>(q::detail::value_of(a));
  }
  template <quantity_like QA, detail::reference_tag Tag>
  [[nodiscard]] constexpr auto operator/(const QA& a, Tag)
  {
    constexpr q::reference A{QA::reference};
    return detail::make_quantity<detail::product_reference<A, reference_of(Tag{}), -1>()>(q::detail::value_of(a));
  }
  // No raw scalars: q * 2 needs a grid for the 2.
  template <quantity_like QA, class N>
    requires std::is_arithmetic_v<N>
  void operator*(const QA&, N) = delete ("units: a raw number has no grid - scale by 2_q, "
                                                           "not 2");
  template <quantity_like QA, class N>
    requires std::is_arithmetic_v<N>
  void operator*(N, const QA&) = delete ("units: a raw number has no grid - scale by 2_q, "
                                                           "not 2");
  template <quantity_like QA, class N>
    requires std::is_arithmetic_v<N>
  void operator/(const QA&, N) = delete ("units: a raw number has no grid - divide by 2_q, "
                                                           "not 2");
  template <quantity_like QA, class N>
    requires std::is_arithmetic_v<N>
  void operator/(N, const QA&) = delete ("units: a raw number has no grid - divide by 2_q, "
                                                           "not 2");

  // pow<N>(q): q·q·…·q (N ≥ 1), exact, the grid of each product.
  template <int N, quantity_like QR>
    requires(N == 1 || (N % 2 == 1 && requires(const QR& q) { q * pow<N - 1>(q); })
             || (N >= 2 && N % 2 == 0 && requires(const QR& q) { pow<N / 2>(q) * pow<N / 2>(q); }))
  [[nodiscard]] constexpr auto pow(const QR& q)
  {
    if constexpr (N == 1)
      return q;
    else if constexpr (N % 2 == 1)
      return q * pow<N - 1>(q);
    else
    {
      const auto h{pow<N / 2>(q)};
      return h * h;
    }
  }


  // kind_cast<kind>(q): the same number as another kind of the dimension:
  // down the tree (length → height) or across one kind; never across Distinct.
  namespace detail
  {
    // Why kind_cast<To> cannot take R, if it cannot.
    enum class cast_error : unsigned char { none, dimension, distinct };
    template <reference R, const kind_def* To>
    consteval cast_error cast_error_of()
    {
      if (!(To->Dim == dimension_of(R.unit())))
        return cast_error::dimension;
      return kind_casts(R, To) ? cast_error::none : cast_error::distinct;
    }
  } // namespace detail

  template <class KindTag, quantity_like QR>
    requires(detail::cast_error_of<QR::reference, KindTag::value>() == detail::cast_error::none)
  [[nodiscard]] constexpr auto kind_cast(const QR& q)
  {
    constexpr q::reference R{QR::reference};
    using V = typename QR::rep;
    return detail::quantity_access::make<id<quantity_key<reference{KindTag::value, false, {}, R.unit()}, V>>>(
      q::detail::value_of(q));
  }
  template <auto Kind, quantity_like QR>
    requires(detail::cast_error_of<QR::reference, decltype(Kind)::value>() == detail::cast_error::none)
  [[nodiscard]] constexpr auto kind_cast(const QR& q)
  {
    return kind_cast<decltype(Kind)>(q);
  }
  template <class KindTag, quantity_like QR>
    requires(detail::cast_error_of<QR::reference, KindTag::value>() == detail::cast_error::dimension)
  void kind_cast(const QR&) = delete ("units: kind_cast - another dimension");
  template <auto Kind, quantity_like QR>
    requires(detail::cast_error_of<QR::reference, decltype(Kind)::value>() == detail::cast_error::dimension)
  void kind_cast(const QR&) = delete ("units: kind_cast - another dimension");
  template <class KindTag, quantity_like QR>
    requires(detail::cast_error_of<QR::reference, KindTag::value>() == detail::cast_error::distinct)
  void kind_cast(const QR&) = delete ("units: kind_cast - across a distinct kind's boundary");
  template <auto Kind, quantity_like QR>
    requires(detail::cast_error_of<QR::reference, decltype(Kind)::value>() == detail::cast_error::distinct)
  void kind_cast(const QR&) = delete ("units: kind_cast - across a distinct kind's boundary");

  namespace detail
  {
    // v stored into Rep2: Rep2 where the grids prove the store, else std::expected<Rep2,
    // error> (Rep2::try_make), lifted to the quantity Q.
    template <class Q, num_like Rep2, class N, class... Pol>
    constexpr auto cast_number(const N& v, const Pol&... pol)
    {
      if constexpr (sizeof...(Pol) == 0 ? q::detail::store_proven<Rep2, N>
                                        : (q::detail::store_proven_with<Rep2, N, Pol> || ...))
        return lift_to<Q>(Rep2(v, pol...));
      else
        return lift_to<Q>(Rep2::try_make(v, pol...));
    }
  } // namespace detail

  // value_cast<Rep2>(q): another representation, the same unit: q's number stored into Rep2 by Rep2's policy.
  // The quantity where the grids prove the store, else std::expected. A flag may follow each form, for the store:
  // value_cast<Rep2>(q, round_floor), value_cast<Q>(q, clamp).
  template <num_like Rep2, quantity_like QR, class... Pol>
    requires detail::optional_flags<Pol...>
          && requires(const typename QR::rep& v, const Pol&... pol) { Rep2::try_make(v, pol...); }
  [[nodiscard]] constexpr auto value_cast(const QR& q, const Pol&... pol)
  {
    return detail::cast_number<detail::with_rep_t<QR, Rep2>, Rep2>(q::detail::value_of(q), pol...);
  }
  // value_cast<U, Rep2>(q): in unit U with representation Rep2, the exact value in U, stored by Rep2's constructor.
  // (A pi factor, degree ↔ radian, rounds once: units/math.hpp.)
  template <auto U, num_like Rep2, quantity_like QR, class... Pol>
    requires detail::optional_flags<Pol...> && detail::is_unit_tag_v<decltype(U)>
          && detail::exact_rescale_v<QR::reference.unit(), decltype(U)::value>
          && requires(const QR& q, const Pol&... pol) { Rep2::try_make(q::detail::value_of(q.in(U)), pol...); }
  [[nodiscard]] constexpr auto value_cast(const QR& q, const Pol&... pol)
  {
    constexpr q::reference R{QR::reference};
    constexpr q::unit_value u{decltype(U)::value};
    static_assert(dimension_of(u) == dimension_of(R.unit()), "units: value_cast - the unit has another dimension");
    constexpr reference to{R.kind(), R.kind_of(), R.derived(), u};
    return detail::cast_number<id<quantity_key<to, Rep2>>, Rep2>(q::detail::value_of(q.in(U)), pol...);
  }

  // value_cast<Q>(q): into the quantity type Q, q in Q's unit, stored by its number's constructor.
  // Q's kind must take q's, as for an implicit conversion; only the representation may round.
  namespace detail
  {
    template <class Q, reference R>
    concept value_castable_to = quantity_like<Q> && dimension_of(Q::reference.unit()) == dimension_of(R.unit())
                             && kind_converts(R, Q::reference) && exact_rescale_v<R.unit(), Q::reference.unit()>;
  } // namespace detail
  template <class Q, quantity_like QR, class... Pol>
    requires detail::optional_flags<Pol...> && detail::value_castable_to<Q, QR::reference>
          && requires(const QR& q, const Pol&... pol)
             {
               Q::rep::try_make(q::detail::value_of(q.template in<Q::reference.unit()>()), pol...);
             }
  [[nodiscard]] constexpr auto value_cast(const QR& q, const Pol&... pol)
  {
    return detail::cast_number<Q, typename Q::rep>(q::detail::value_of(q.template in<Q::reference.unit()>()), pol...);
  }
  template <class Q, quantity_like QR, class... Pol>
    requires detail::optional_flags<Pol...> && detail::value_castable_to<Q, QR::reference>
          && (!requires(const QR& q, const Pol&... pol)
              {
                Q::rep::try_make(q::detail::value_of(q.template in<Q::reference.unit()>()), pol...);
              })
  void value_cast(const QR&, const Pol&...) = delete (LIBQ_WHY_never);
  // num's algorithms on quantities: the number goes through the num function in the target's unit,
  // so each still rounds once and checks once.
  namespace detail
  {
    // A plain num is a quantity of unit one, and neutral in a product: an angle times a number is an angle.
    template <class T>
    constexpr auto as_quantity(const T& x)
    {
      if constexpr (quantity_like<T>)
        return x;
      else
        return quantity_access::make<id<quantity_key<reference::empty_product(), T>>>(x);
    }
    template <class T>
    using as_quantity_t = decltype(as_quantity(std::declval<const T&>()));

    // A quantity's number, reference and unit, and its type on another number N; a plain num's: itself, in unit one.
    template <class T>
    struct number_traits
    {
      using number                        = T;
      static constexpr q::reference  ref  = {};
      static constexpr q::unit_value unit = {};
      template <class N>
      using with = N;
    };
    template <quantity_like Q>
    struct number_traits<Q>
    {
      using number                        = typename Q::rep;
      static constexpr q::reference  ref  = Q::reference;
      static constexpr q::unit_value unit = Q::reference.unit();
      template <class N>
      using with = with_rep_t<Q, N>;
    };

    // Out from its number (or an expected of one).
    template <class Out, class V>
    constexpr auto wrap_out(V&& v)
    {
      if constexpr (!quantity_like<Out>)
        return std::forward<V>(v);
      else
        return lift_to<Out>(std::forward<V>(v));
    }

    template <class T>
    concept product_operand = num_like<T> || quantity_like<T>;

    // a·b (E = 1) or a/b (E = −1) stored into Out: the product's reference must convert to Out's, implicitly;
    // a plain Out takes a dimensionless result.
    template <class Out, int E, class A, class B>
    concept into_operands =
      (quantity_like<A> || quantity_like<B> || quantity_like<Out>)
      && requires
         {
           requires implicit_v<product_reference<as_quantity_t<A>::reference, as_quantity_t<B>::reference, E>(),
                               number_traits<Out>::ref>;
         }
      && rescalable<product_reference<as_quantity_t<A>::reference, as_quantity_t<B>::reference, E>().unit(),
                    number_traits<Out>::unit,
                    typename as_quantity_t<A>::rep>;
    template <class Out, int E, class A>
    constexpr auto into_scaled(const A& a, const auto& b)
    {
      constexpr reference P{
        product_reference<as_quantity_t<A>::reference, std::remove_cvref_t<decltype(as_quantity(b))>::reference, E>()};
      return rescale<conversion_factor<P.unit(), number_traits<Out>::unit>>(q::detail::value_of(as_quantity(a)));
    }
    // The output of mul<C> / div<C> (E = ±1) of a and b: C, a quantity type or a plain number
    // for a dimensionless result; or, for another result, C the number of a quantity in the product's unit.
    template <class C, int E, class A, class B>
    struct named_product
    {
      using type = C;
    };
    template <num_like C, int E, class A, class B>
      requires(quantity_like<A> || quantity_like<B>)
           && (!number_like_v<product_reference<as_quantity_t<A>::reference, as_quantity_t<B>::reference, E>()>)
    struct named_product<C, E, A, B>
    {
      using type = id<quantity_key<
        unsigned_reference<product_reference<as_quantity_t<A>::reference, as_quantity_t<B>::reference, E>()>(), C>>;
    };
    template <class C, int E, class A, class B>
    using named_product_t = typename named_product<C, E, A, B>::type;
  } // namespace detail

  // mul<C>(a, b [, flag]) / div<C>(a, b [, flag]): a·b or a/b rounded once into C, a quantity type,
  // or its number (the unit is the product's; a plain number for a dimensionless result).
  // The unit factor is folded into the exact product: mul<usd>(eth, usd/eth).
#define LIBQ_UNITS_NAMED_PRODUCT(fn, E)                                                                           \
  template <class C, class A, class B, class... Fl>                                                               \
    requires detail::product_operand<A> && detail::product_operand<B> && (!num_like<A> || !num_like<B>)           \
         && detail::into_operands<detail::named_product_t<C, E, A, B>, E, A, B>                                   \
         && requires(const A& a, const B& b, const Fl&... f)                                                      \
            {                                                                                                     \
              q::fn<typename detail::number_traits<detail::named_product_t<C, E, A, B>>::number>(                 \
                detail::into_scaled<detail::named_product_t<C, E, A, B>, E>(a, b),                                \
                q::detail::value_of(detail::as_quantity(b)),                                                      \
                f...);                                                                                            \
            }                                                                                                     \
  [[nodiscard]] constexpr auto fn(const A& a, const B& b, const Fl&... f)                                         \
  {                                                                                                               \
    using Out = detail::named_product_t<C, E, A, B>;                                                              \
    return detail::wrap_out<Out>(q::fn<typename detail::number_traits<Out>::number>(                              \
      detail::into_scaled<Out, E>(a, b), q::detail::value_of(detail::as_quantity(b)), f...));                     \
  }
  LIBQ_UNITS_NAMED_PRODUCT(mul, 1)
  LIBQ_UNITS_NAMED_PRODUCT(div, -1)
#undef LIBQ_UNITS_NAMED_PRODUCT

  // sum<Q>(r), sum<Q>(r, clamp): the quantities of r in Q's unit, added by num's sum with one range check.
  template <class Q, std::ranges::input_range Rng, class... Pol>
    requires detail::optional_flags<Pol...> && quantity_like<Q>
          && quantity_like<std::remove_cvref_t<std::ranges::range_reference_t<Rng>>>
          && detail::implicit_v<std::remove_cvref_t<std::ranges::range_reference_t<Rng>>::reference, Q::reference>
          && detail::exact_rescale_v<std::remove_cvref_t<std::ranges::range_reference_t<Rng>>::reference.unit(),
                                     Q::reference.unit()>
  [[nodiscard]] constexpr auto sum(Rng&& r, Pol&&... pol)
  {
    return detail::lift_to<Q>(q::sum<typename Q::rep>(
      std::forward<Rng>(r)
        | std::views::transform([](const auto& q)
                                { return q::detail::value_of(q.template in<Q::reference.unit()>()); }),
      pol...));
  }

  // conversion_overflows<Q>(v, u) / conversion_rounds / conversion_loses:
  // v, a number in unit u, against Q's grid (a num in another unit than Q's rescaled exactly first, as Q{v, u} does).
#define LIBQ_UNITS_CONVERSION_TEST(fn)                                                      \
  template <class Q, q::detail::numeric A, class Tag>                                       \
    requires quantity_like<Q> && detail::number_in_tag<Q, A, Tag>                           \
  [[nodiscard]] constexpr bool fn(A value, Tag) noexcept                                    \
  {                                                                                         \
    return q::fn<typename Q::rep>(detail::number_from_tag<Q, Tag>(value));                  \
  }                                                                                         \
  template <class Q, q::detail::numeric A>                                                  \
    requires quantity_like<Q>                                                               \
  bool fn(A) = delete ("units: a number alone has no unit - write " #fn "<Q>(v, si::metre)");
  LIBQ_UNITS_CONVERSION_TEST(conversion_overflows)
  LIBQ_UNITS_CONVERSION_TEST(conversion_rounds)
  LIBQ_UNITS_CONVERSION_TEST(conversion_loses)
#undef LIBQ_UNITS_CONVERSION_TEST

  // exact_cast<Q>(q): q, a quantity converted to Q's unit exactly, stored into Q exactly:
  // Q, or std::expected<Q, error> where it can fail, as num's exact_cast.
  template <class Q, class X>
    requires detail::castable_from<Q, X>
          && requires(const X& x) { q::exact_cast<typename Q::rep>(detail::number_in<Q>(x)); }
  [[nodiscard]] constexpr auto exact_cast(const X& x)
  {
    return detail::lift_to<Q>(q::exact_cast<typename Q::rep>(detail::number_in<Q>(x)));
  }
  template <class Q, class X>
    requires detail::castable_from<Q, X>
          && (!requires(const X& x) { q::exact_cast<typename Q::rep>(detail::number_in<Q>(x)); })
  void exact_cast(const X&) = delete (LIBQ_WHY_never);
  template <class Q, class X>
    requires detail::bare_number_for<Q, X>
  Q exact_cast(const X&) = delete ("units: a number alone has no unit - write exact_cast<Q>(v * si::metre) or "
                                   "Q::try_make(v, si::metre)");

  // to<T>(q): the member form, free, as for a num.
  template <typename T, quantity_like Q, class... Pol>
    requires requires(const Q& q, Pol&&... pol) { q.template to<T>(pol...); }
  [[nodiscard]] constexpr auto to(const Q& q, Pol&&... pol)
  {
    return q.template to<T>(pol...);
  }

  // lerp in a and b's common unit, as + takes it: num's lerp on the numbers,
  // so with t in [0, 1] the result's range is that of a and b together.
  template <quantity_like QA, quantity_like QB, num_like T>
    requires detail::summable<QA, QB, '+'>
          && requires(const QA& a, const QB& b, T t) { a + (b - a) * t; }
  [[nodiscard]] constexpr auto lerp(const QA& a, const QB& b, const T& t)
  {
    return detail::common_quantity(a, b, [&](const auto& x, const auto& y) { return q::lerp(x, y, t); });
  }

  // divmod(a, b, args...) of two quantities of one dimension, in their common unit:
  // the quotient is a plain number, the remainder a quantity. (Of a polynomial variable: units/polynomial.hpp.)
  namespace detail
  {
    // The remainder as a quantity in C (an expected's error passed on).
    template <reference C, class D>
    constexpr auto quantity_divmod(D&& d)
    {
      const auto with_unit = [](const auto& v)
      {
        using M = id<quantity_key<C, decltype(v.Remainder)>>;
        return divmod_result<decltype(v.Quotient), M>{v.Quotient, quantity_access::make<M>(v.Remainder)};
      };
      if constexpr (is_expected_v<std::remove_cvref_t<D>>)
        return d.transform(with_unit);
      else
        return with_unit(d);
    }
  } // namespace detail
  template <quantity_like QA, quantity_like QB, class... Args>
    requires detail::common_rescalable<QA, QB> && (!detail::has_polynomial(dimension_of(QA::reference.unit())))
          && requires(const detail::common_number_t<QA, QB>& x,
                      const detail::common_number_t<QB, QA>& y,
                      Args&&... args) { q::divmod(x, y, std::forward<Args>(args)...); }
  [[nodiscard]] constexpr auto divmod(const QA& a, const QB& b, Args&&... args)
  {
    return detail::quantity_divmod<detail::sum_reference<QA::reference, QB::reference>()>(detail::in_common(
      a, b, [&](const auto& x, const auto& y) { return q::divmod(x, y, std::forward<Args>(args)...); }));
  }
  // By a unit, one of itself: divmod(t, si::hour).
  template <class X, detail::reference_tag Tag, class... Args>
    requires detail::unit_operand<X, Tag>
          && requires(const X& x, Tag t, Args&&... args) { divmod(x, 1_q * t, std::forward<Args>(args)...); }
  [[nodiscard]] constexpr auto divmod(const X& x, Tag t, Args&&... args)
  {
    return divmod(x, 1_q * t, std::forward<Args>(args)...);
  }

  // mod(a, b, args...) of two quantities of one kind, in their common unit as + takes it,
  // and div of two quantities (the units divide) or of a quantity and a number (the number scales):
  // num's free arithmetic on the numbers, with its per-call policy, flag or error&.
#define LIBQ_UNITS_SUM_FN(name)                                                                           \
  template <quantity_like QA, quantity_like QB, class... Args>                                            \
    requires detail::common_rescalable<QA, QB>                                                            \
          && requires(const detail::common_number_t<QA, QB>& x, const detail::common_number_t<QB, QA>& y, \
                      Args&&... args) { q::name(x, y, std::forward<Args>(args)...); }                     \
  [[nodiscard]] constexpr auto name(const QA& a, const QB& b, Args&&... args)                             \
  {                                                                                                       \
    return detail::common_quantity(                                                                       \
      a, b, [&](const auto& x, const auto& y) { return q::name(x, y, std::forward<Args>(args)...); });    \
  }
  LIBQ_UNITS_SUM_FN(mod)
#undef LIBQ_UNITS_SUM_FN

#define LIBQ_UNITS_PRODUCT_FN(name, sign)                                                                     \
  template <int&... Barrier, quantity_like QA, quantity_like QB, class... Args>                               \
    requires requires(const typename QA::rep& x, const typename QB::rep& y, Args&&... args) {                 \
      q::name(x, y, std::forward<Args>(args)...);                                                             \
    }                                                                                                         \
  [[nodiscard]] constexpr auto name(const QA& a, const QB& b, Args&&... args)                                 \
  {                                                                                                           \
    constexpr q::reference A{QA::reference};                                                                  \
    constexpr q::reference B{QB::reference};                                                                  \
    return detail::make_quantity<detail::product_reference<A, B, sign>()>(                                    \
      q::name(q::detail::value_of(a), q::detail::value_of(b), std::forward<Args>(args)...));                  \
  }                                                                                                           \
  template <int&... Barrier, quantity_like QA, num_like V, class... Args>                                     \
    requires requires(const typename QA::rep& x, const V& y, Args&&... args) {                                \
      q::name(x, y, std::forward<Args>(args)...);                                                             \
    }                                                                                                         \
  [[nodiscard]] constexpr auto name(const QA& a, const V& v, Args&&... args)                                  \
  {                                                                                                           \
    constexpr q::reference A{QA::reference};                                                                  \
    return detail::make_quantity<A>(q::name(q::detail::value_of(a), v, std::forward<Args>(args)...));         \
  }
  LIBQ_UNITS_PRODUCT_FN(div, -1)
#undef LIBQ_UNITS_PRODUCT_FN

  // A number over a quantity, as the operator. (The leading int&... takes no argument:
  // div<C>(a, b) is the named form above.)
  template <int&... Barrier, num_like V, quantity_like QA, class... Args>
    requires requires(const V& x, const typename QA::rep& y, Args&&... args) {
      q::div(x, y, std::forward<Args>(args)...);
    }
  [[nodiscard]] constexpr auto div(const V& v, const QA& a, Args&&... args)
  {
    constexpr q::reference A{QA::reference};
    constexpr reference R{detail::product_reference<reference::empty_product(), A, -1>()};
    return detail::make_quantity<R>(q::div(v, q::detail::value_of(a), std::forward<Args>(args)...));
  }

  // A hook to div, mod or divmod would be ignored, as on a num: a deleted overload with the reason.
  namespace detail
  {
    template <class L, class R, class... Args>
    concept arith_with_hook =
      (quantity_like<L> || quantity_like<R>) && (q::detail::is_action_tag_v<std::remove_cvref_t<Args>> || ...);
  } // namespace detail
#define LIBQ_UNITS_HOOK_DELETED(name)                                                                        \
  template <int&... Barrier, class L, class R, class... Args>                                                \
    requires detail::arith_with_hook<L, R, Args...>                                                          \
  auto name(const L&, const R&, Args&&...) = delete (                                                        \
    "units: div/mod/divmod take no hooks: on_clamp / on_wrap / on_error apply to a store - use "             \
    "q.on_clamp(f) etc.");
  LIBQ_UNITS_HOOK_DELETED(div)
  LIBQ_UNITS_HOOK_DELETED(mod)
  LIBQ_UNITS_HOOK_DELETED(divmod)
#undef LIBQ_UNITS_HOOK_DELETED
} // namespace q

// The limits and the notch of a quantity type, in its unit: upper_of<id<"[0..100] [m]">> is 100 m,
// a point quantity (the value in its type, no storage).
namespace q
{
  namespace detail
  {
    // The number V in Q's unit, as a quantity.
    template <class Q, grid_number V>
    inline constexpr auto quantity_limit = make_quantity<std::remove_cvref_t<Q>::reference>(point_v<V>);
    template <class Q>
    using rep_of_t = typename std::remove_cvref_t<Q>::rep;
  } // namespace detail

  template <detail::has_limits Q>
    requires quantity_like<Q>
  inline constexpr auto lower_of<Q> = detail::quantity_limit<Q, lower_of<detail::rep_of_t<Q>>>;
  template <detail::has_limits Q>
    requires quantity_like<Q>
  inline constexpr auto upper_of<Q> = detail::quantity_limit<Q, upper_of<detail::rep_of_t<Q>>>;
  template <detail::has_limits Q>
    requires quantity_like<Q>
  inline constexpr auto notch_of<Q> = detail::quantity_limit<Q, notch_of<detail::rep_of_t<Q>>>;
} // namespace q

// std::hash and std::numeric_limits of a quantity: its number's, the limits as quantities in its unit.
template <q::quantity_like Q>
struct std::hash<Q>
{
  constexpr std::size_t operator()(const Q& q) const noexcept
  {
    return std::hash<typename Q::rep>{}(q::detail::value_of(q));
  }
};

template <q::quantity_like Q>
struct std::numeric_limits<Q> : std::numeric_limits<typename Q::rep>
{
private:
  using N = std::numeric_limits<typename Q::rep>;

public:
  static constexpr Q min() noexcept { return q::detail::quantity_access::make<Q>(N::min()); }
  static constexpr Q max() noexcept { return q::detail::quantity_access::make<Q>(N::max()); }
  static constexpr Q lowest() noexcept { return q::detail::quantity_access::make<Q>(N::lowest()); }
  static constexpr Q epsilon() noexcept
    requires requires { N::epsilon(); }
  {
    return q::detail::quantity_access::make<Q>(N::epsilon());
  }
  static constexpr Q round_error() noexcept
    requires requires { N::round_error(); }
  {
    return q::detail::quantity_access::make<Q>(N::round_error());
  }
};

// A cursor over a quantity or a point is a bidirectional iterator, as one over a num is (id/detail/core.hpp).
namespace q::detail
{
  template <key K>
  concept unit_cursor_key = !num_key<K> && steppable<id<K>> && has_flag(policy_of<step_number_t<id<K>>>, cursor_marker);
} // namespace q::detail

template <q::key K>
  requires q::detail::unit_cursor_key<K>
struct std::incrementable_traits<q::id<K>>
{
  using difference_type = std::ptrdiff_t;
};

template <q::key K>
  requires q::detail::unit_cursor_key<K>
struct std::indirectly_readable_traits<q::id<K>>
{
  using value_type = std::remove_cvref_t<decltype(*std::declval<const q::id<K>&>())>;
};

#endif // LIBQ_UNITS_DETAIL_QUANTITY_HPP
