// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// dynid: a number whose type is an id's text, read at run time. Optional: no other header includes this one.
//
//   dynid x{"[0..100] 1/4 clamp"};            // 0, as a default id<"[0..100] 1/4 clamp">
//   auto  y = dynid::try_make(text, 42.5);    // a std::expected, for a text from outside
//   dynid v{"[0..300] 1/10 [km/h]"};          // a quantity: texts name units, kinds and origins as an id's do
//   x.store(250);                             // 100: into x's type, under its policy
//   auto  s = x + y;                          // a std::expected<dynid, error>, of the type the ids' sum has
//   x.type_text();                            // "[0..100] 1/4 clamp"
//
// It is 8 bytes: a number for its type, and its value; either is allocated where it does not fit
// (LIBQ_DYNID_TYPE_BITS, id/detail/dyn_type.hpp).
#ifndef LIBQ_DYNID_HPP
#define LIBQ_DYNID_HPP

#include <q/id/detail/config.hpp>

#include <q/dynid/detail/dyn_plan.hpp>
#include <q/dynid/detail/dyn_type.hpp>

#include <compare>
#include <concepts>
#include <expected>
#include <format>
#include <ostream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>

namespace q
{
  // Where the text of an id goes wrong and what was expected there; empty for a text that dynid takes.
  template <detail::name_sets Names = detail::readable_names<decltype([] {})>()>
  [[nodiscard]] std::string id_text_error(std::string_view text)
  {
    const detail::run_time_numbers numbers;
    const detail::id_spec          s{detail::parse_id_text(text)};
    const auto                     expected = [](std::string_view what, std::size_t at)
    { return "expected " + std::string{what} + " at " + std::to_string(at); };
    if (!s.Expected.empty())
      return expected(s.Expected, s.Stop);
    if (s.Unit.empty())
      return {};
    const detail::quantity_read q{detail::read_quantity(s.Unit, s.Kind, s.Origin, &Names)};
    if (q.Ok && detail::has_basis(dimension_of(q.Ref.unit())))
      return expected("a unit without a basis vector", s.UnitAt);
    return q.Ok ? std::string{} : expected(q.Expected, q.At == 0 ? s.UnitAt : q.At == 1 ? s.KindAt : s.OriginAt);
  }

  inline namespace LIBQ_DYNID_VERSION
  {
    class dynid;
  }

  namespace detail
  {
    template <>
    inline constexpr bool lifts_itself_v<dynid> = true;

    inline namespace LIBQ_DYNID_VERSION
    {
      template <class T>
      concept dynid_like = std::same_as<std::remove_cvref_t<T>, dynid>;
      template <class T>
      concept dynid_result = std::same_as<std::remove_cvref_t<T>, std::expected<dynid, error>>;
      // What an operator takes beside a dynid: another, a result of one, a num, a quantity or a point.
      template <class T>
      concept dynid_operand = dynid_like<T> || dynid_result<T> || static_number<std::remove_cvref_t<T>>;
      // What a dynid stores: a number of any kind, or a result.
      template <class T>
      concept dynid_source = dynid_operand<T> || numeric<std::remove_cvref_t<T>>;
      template <class A, class B>
      concept dynid_operands =
        dynid_operand<A> && dynid_operand<B> && (dynid_like<A> || dynid_result<A> || dynid_like<B> || dynid_result<B>);

      // A builtin number with the unit it is counted in: 42.5, si::kilo(si::metre) / si::hour.
      template <class V, class Unit>
      concept dynid_counted = numeric<std::remove_cvref_t<V>> && std::is_arithmetic_v<std::remove_cvref_t<V>>
                           && is_reference_tag_v<std::remove_cvref_t<Unit>>;

      template <class Channel>
      class dynid_ref;
    }
  } // namespace detail

  inline namespace LIBQ_DYNID_VERSION
  {
    class dynid
    {
    public:
      using result = std::expected<dynid, error>;
      using status = std::expected<void, error>;

      // The number 0, of the type "[0]".
      dynid() noexcept : Word{1} {}

      // The type that `type` spells, holding 0, or the lower limit where 0 is no value. A text that spells no type is
      // a broken precondition, which goes to the error handler: a text from outside goes through try_make.
      // (Names are the units, kinds and origins that a text can name: those visible at the call.)
      template <detail::name_sets Names = detail::readable_names<decltype([] {})>()>
      explicit dynid(std::string_view type) : Word{detail::known_text(type, Names)}
      {
        if (Word == 0) [[unlikely]]
          read(type, Names);
      }
      // A num, a quantity or a point, with its type.
      template <detail::static_number T>
      explicit dynid(const T& v) : Word{word_of(v)}
      {
      }

      dynid(const dynid& o) : Word{detail::copy_word(o.Word)} {}
      dynid(dynid&& o) noexcept : Word{std::exchange(o.Word, 1)} {}
      // The other's value and its type. A store that keeps this type is store, with, on_error, or a compound operator.
      dynid& operator=(const dynid& o)
      {
        dynid(o).swap(*this);
        return *this;
      }
      dynid& operator=(dynid&& o) noexcept
      {
        swap(o);
        return *this;
      }
      ~dynid() { detail::free_word(Word); }
      void        swap(dynid& o) noexcept { std::swap(Word, o.Word); }
      friend void swap(dynid& a, dynid& b) noexcept { a.swap(b); }

      // The type a text spells; a value stored into it, under its policy or the call's flags; the value as text.
      template <detail::name_sets Names = detail::readable_names<decltype([] {})>()>
      [[nodiscard]] static result try_make(std::string_view type)
      {
        return made(type, Names);
      }
      template <detail::name_sets Names = detail::readable_names<decltype([] {})>(), detail::dynid_source V,
                class... Pol>
        requires detail::optional_flags<Pol...>
      [[nodiscard]] static result try_make(std::string_view type, const V& value, Pol&&... pol)
      {
        return stored(made(type, Names), [&](dynid& x) { return x.store(value, pol...); });
      }
      // A builtin number of a unit: try_make("[0..300] 1/10 [km/h]", 11.5, si::metre / si::second).
      template <detail::name_sets Names = detail::readable_names<decltype([] {})>(), class V, class Unit, class... Pol>
        requires detail::dynid_counted<V, Unit> && detail::optional_flags<Pol...>
      [[nodiscard]] static result try_make(std::string_view type, const V& value, Unit unit, Pol&&... pol)
      {
        return stored(made(type, Names), [&](dynid& x) { return x.store(value, unit, pol...); });
      }
      template <detail::name_sets Names = detail::readable_names<decltype([] {})>(), class... Pol>
        requires detail::optional_flags<Pol...>
      [[nodiscard]] static result parse(std::string_view type, std::string_view value, Pol&&...)
      {
        return stored(made(type, Names),
                      [&](dynid& x) { return x.store_text(value, Names, detail::flags_of<Pol...>); });
      }

      // The canonical text of the type: "[0..100] 1/4 clamp". It stays until the program ends.
      [[nodiscard]] std::string_view type_text() const { return detail::details(type()).Text; }

      // ---- Stores that keep the type ----

      // Each rounds, checks, clamps or folds as the type's policy says, or the flags of the call.
      // A store that fails leaves the value as it was.
      template <detail::dynid_source V, class... Pol>
        requires detail::optional_flags<Pol...>
      [[nodiscard]] status store(const V& v, Pol&&...)
      {
        return store_value(v, detail::flags_of<Pol...>, detail::dyn_plain);
      }
      // A builtin number of a unit (for a point from the unit's own origin: 20 with si::degree_Celsius is 293.15 K).
      template <class V, class Unit, class... Pol>
        requires detail::dynid_counted<V, Unit> && detail::optional_flags<Pol...>
      [[nodiscard]] status store(const V& v, Unit, Pol&&...)
      {
        return store_value(v, detail::flags_of<Pol...>, counted_in<Unit>());
      }
      // x.with(clamp) = v, x.with(clamp) += v: one store under other flags.
      template <detail::store_flags Pol>
      [[nodiscard]] auto with(Pol&&) &;
      // x.on_error(ec) = v, x.on_error(ec, clamp) += v: the first error goes to ec, or each to an error_set.
      template <class... Pol>
        requires detail::optional_flags<Pol...>
      [[nodiscard]] auto on_error(error& ec, Pol&&...) &;
      template <class... Pol>
        requires detail::optional_flags<Pol...>
      [[nodiscard]] auto on_error(error_set& set, Pol&&...) &;

      template <detail::dynid_operand V>
      [[nodiscard]] status operator+=(const V& v)
      {
        return compound(detail::arith_op::add, v, 0);
      }
      template <detail::dynid_operand V>
      [[nodiscard]] status operator-=(const V& v)
      {
        return compound(detail::arith_op::sub, v, 0);
      }
      template <detail::dynid_operand V>
      [[nodiscard]] status operator*=(const V& v)
      {
        return compound(detail::arith_op::mul, v, 0);
      }
      template <detail::dynid_operand V>
      [[nodiscard]] status operator/=(const V& v)
      {
        return compound(detail::arith_op::div, v, 0);
      }
      template <detail::dynid_operand V>
      [[nodiscard]] status operator%=(const V& v)
      {
        return compound(detail::arith_op::mod, v, 0);
      }

      // ---- Reading ----

      // The nearest floating point: of a number, or of a quantity in the unit given.
      template <std::floating_point T>
      [[nodiscard]] std::expected<T, error> to() const
      {
        return nearest<T>(detail::dyn_plain);
      }
      template <std::floating_point T, class Unit>
        requires detail::dynid_counted<T, Unit>
      [[nodiscard]] std::expected<T, error> to(Unit) const
      {
        return nearest<T>(counted_in<Unit>());
      }
      // The value as an integer, a num, a quantity or a point, under its policy or the call's flags.
      template <class T, class... Pol>
        requires(std::integral<T> || detail::static_number<T>) && detail::optional_flags<Pol...>
      [[nodiscard]] std::expected<T, error> to(Pol&&...) const
      {
        using To      = typename detail::dynid_target<T>::type;
        using N       = detail::number_part_t<To>;
        const auto as = [](const N& n)
        {
          if constexpr (std::integral<T>)
            return static_cast<T>(detail::to_value(n));
          else
            return detail::with_number<T>(n);
        };
        const detail::dyn_type&   t{detail::static_type<To>()};
        const detail::dyn_operand x{detail::word_operand(Word)}, into{t.Number, &t, 0, 1, true};
        constexpr std::uint64_t   how{detail::how(detail::dyn_task::store, detail::flags_of<Pol...>)};
        if constexpr (detail::counts_in_64<N> && !detail::point_grid<N>)
        {
          const detail::dyn_plan& p{detail::plan_of(x, into, how)};
          if (x.Ok && p.Kind == detail::dyn_kind::linear) [[likely]]
            if (const auto r{detail::linear(p, x.Num, 0)}; r.Status == detail::dyn_status::ok) [[likely]]
              return as(detail::num_of_count<N>(r.Count));
        }
        const detail::run_time_numbers numbers;
        const detail::dyn_fit          f{detail::planned_fit(x, into, how)};
        if (f.Code != error{})
          return std::unexpected{f.Code};
        constexpr policy_flag p{override_policy<N>(detail::flags_of<Pol...>)};
        const auto            v{detail::exact_store(t, detail::moved(detail::exact_value(Word), f.FA, f.SA), p)};
        if (!v)
          return std::unexpected{v.error()};
        return as(detail::num_of_exact<N>(*v));
      }

      // ---- Operators ----

      // (A point has no negative: error::incompatible_unit.)
      template <class A>
        requires detail::dynid_like<A> || detail::dynid_result<A>
      [[nodiscard]] friend result operator-(const A& a)
      {
        if constexpr (detail::dynid_result<A>)
          return a ? -*a : a;
        else
        {
          const detail::run_time_numbers numbers;
          const detail::dyn_details&     d{detail::details(a.type())};
          if (d.Meaning.Point)
            return std::unexpected{error::incompatible_unit};
          const detail::dyn_type* const n{
            &detail::dyn_types::of(detail::grid_negated(d.Grid), a.type().Policy, d.Meaning)};
          return dynid{detail::exact_word(*n, grid_number::neg(detail::exact_value(a.Word))), word_tag{}};
        }
      }

      // The exact result, of the type the operator gives the ids. An operand that is an error passes it on.
      template <class A, class B>
        requires detail::dynid_operands<A, B>
      [[nodiscard]] friend result operator+(const A& a, const B& b)
      {
        return binary<detail::arith_op::add>(a, b);
      }
      template <class A, class B>
        requires detail::dynid_operands<A, B>
      [[nodiscard]] friend result operator-(const A& a, const B& b)
      {
        return binary<detail::arith_op::sub>(a, b);
      }
      template <class A, class B>
        requires detail::dynid_operands<A, B>
      [[nodiscard]] friend result operator*(const A& a, const B& b)
      {
        return binary<detail::arith_op::mul>(a, b);
      }
      template <class A, class B>
        requires detail::dynid_operands<A, B>
      [[nodiscard]] friend result operator/(const A& a, const B& b)
      {
        return binary<detail::arith_op::div>(a, b);
      }
      // The remainder of the quotient truncated toward zero; a continuous grid has none (error::domain_error).
      template <class A, class B>
        requires detail::dynid_operands<A, B>
      [[nodiscard]] friend result operator%(const A& a, const B& b)
      {
        return binary<detail::arith_op::mod>(a, b);
      }

      // Exact, whatever the types: with another dynid, a num, a quantity, a point or an integer.
      // What does not compare for ids is unordered: metres and seconds, or metres and a number.
      template <class B>
        requires detail::dynid_like<B> || detail::static_number<B> || std::integral<B>
      [[nodiscard]] friend std::partial_ordering operator<=>(const dynid& a, const B& b)
      {
        return compare(a, b);
      }
      template <class B>
        requires detail::dynid_like<B> || detail::static_number<B> || std::integral<B>
      [[nodiscard]] friend bool operator==(const dynid& a, const B& b)
      {
        return compare(a, b) == 0;
      }
      template <std::floating_point B>
      friend auto operator<=>(const dynid&, B) = delete("libq: a dynid compares exactly, and 0.1 is not 1/10 in "
                                                        "binary: compare with a num (x < 0.1_q), or as a double "
                                                        "(*x.to<double>() < 0.1)");
      template <std::floating_point B>
      friend bool operator==(const dynid&, B) = delete("libq: a dynid compares exactly, and 0.1 is not 1/10 in "
                                                       "binary: compare with a num (x == 0.1_q), or as a double "
                                                       "(*x.to<double>() == 0.1)");

      // "42.50", or "42.5 km/h" with a unit.
      [[nodiscard]] friend std::string to_string(const dynid& x, text_encoding enc = text_encoding::utf8)
      {
        const detail::run_time_numbers numbers;
        return detail::exact_text(detail::exact_value(x.Word), detail::details(x.type()), enc);
      }

    private:
      template <class Channel>
      friend class detail::dynid_ref;

      struct word_tag
      {
      };
      dynid(detail::dyn_word w, word_tag) noexcept : Word{w} {}

      // The operators' work: the exact result, of the type the ids' result has.
      template <detail::arith_op Op, class A, class B>
      static result binary(const A& a, const B& b)
      {
        if constexpr (detail::dynid_result<A>)
          return a ? binary<Op>(*a, b) : a;
        else if constexpr (detail::dynid_result<B>)
          return b ? binary<Op>(a, *b) : b;
        else
        {
          if (without_block(a) && without_block(b)) [[likely]]
            if (const detail::dyn_word w{
                  detail::quick(operand(a), operand(b), detail::how(detail::dyn_task::result, Op, 0))};
                w != 0) [[likely]]
              return dynid{w, word_tag{}};
          return planned_binary<Op>(a, b);
        }
      }
      template <class B>
      static std::partial_ordering compare(const dynid& a, const B& b)
      {
        const detail::dyn_operand x{operand(a)}, y{operand(b)};
        if (x.Ok && y.Ok) [[likely]]
        {
          const detail::dyn_plan& p{detail::plan_of(x, y, detail::how(detail::dyn_task::compare))};
          std::int64_t            m, n;
          if (p.Kind == detail::dyn_kind::linear && detail::line(p.A, x.Num, p.C, &m)
              && detail::line(p.B, y.Num, p.D, &n)) [[likely]]
            return m <=> n;
        }
        const detail::run_time_numbers numbers;
        const detail::dyn_fit          f{detail::planned_fit(x, y, detail::how(detail::dyn_task::compare))};
        if (f.Code != error{})
          return std::partial_ordering::unordered;
        return detail::moved(exact(a), f.FA, f.SA) <=> detail::moved(exact(b), f.FB, f.SB);
      }
      template <std::floating_point T>
      std::expected<T, error> nearest(const detail::dyn_operand& in) const
      {
        const detail::dyn_operand x{detail::fraction_of(detail::word_operand(Word))};
        constexpr std::uint64_t   how{detail::how(detail::dyn_task::to_double)};
        if constexpr (std::same_as<T, double>)
        {
          const detail::dyn_plan& p{detail::plan_of(x, in, how)};
          constexpr std::int64_t  whole{std::int64_t{1} << 53}; // integers and their quotient, rounded once
          std::int64_t            n, d;
          if (x.Ok && p.Kind == detail::dyn_kind::real && detail::line(p.A, x, p.C, p.Div, &n, &d) && n >= -whole
              && n <= whole && d <= whole) [[likely]]
            return static_cast<double>(n) / static_cast<double>(d);
        }
        const detail::run_time_numbers numbers;
        const detail::dyn_fit          f{detail::planned_fit(x, in, how)};
        if (f.Code != error{})
          return std::unexpected{f.Code};
        return detail::nearest_of<T>(detail::moved(detail::exact_value(Word), f.FA, f.SA));
      }

      // The exact value of a dynid or a static number, in its own unit.
      template <class T>
      static grid_number exact(const T& v)
      {
        if constexpr (detail::dynid_like<T>)
          return detail::exact_value(v.Word);
        else
          return *detail::exact_source(v);
      }

      // The unit of a tag for a builtin number beside this value: as a type, of quantities or of points.
      template <class Unit>
      detail::dyn_operand counted_in() const
      {
        using Tag = std::remove_cvref_t<Unit>;
        const detail::dyn_type& t{detail::details(type()).Meaning.Point ? detail::counted_type<Tag, true>()
                                                                        : detail::counted_type<Tag, false>()};
        return {t.Number, &t, 0, 1, true};
      }

      // What a plan reads of a dynid, a num or an integer.
      template <class T>
      [[gnu::always_inline]] static detail::dyn_operand operand(const T& v)
      {
        if constexpr (detail::dynid_like<T>)
          return detail::word_operand(v.Word);
        else
          return detail::operand_of(v);
      }
      // The same of a stored value, an integer counted in `unit`.
      template <class T>
      [[gnu::always_inline]] static detail::dyn_operand operand(const T& v, const detail::dyn_operand& unit)
      {
        detail::dyn_operand x{operand(v)};
        if constexpr (std::integral<T>)
        {
          x.Number = unit.Number;
          x.Type   = unit.Type;
        }
        return x;
      }
      template <class T>
      [[gnu::always_inline]] static bool without_block(const T& v)
      {
        if constexpr (detail::dynid_like<T>)
          return detail::inline_word(v.Word);
        else if constexpr (std::integral<T>)
          return std::in_range<std::int64_t>(v);
        else
          return detail::counts_in_64<detail::number_part_t<T>>;
      }
      template <detail::arith_op Op, class A, class B>
      [[gnu::noinline]] static result planned_binary(const A& a, const B& b)
      {
        if (const detail::dyn_word w{detail::planned<Op>(operand(a), operand(b))}; w != 0) [[likely]]
          return dynid{w, word_tag{}};
        return exact_binary(Op, a, b);
      }
      template <class A, class B>
      [[gnu::cold]] [[gnu::noinline]] static result exact_binary(detail::arith_op op, const A& a, const B& b)
      {
        if constexpr (!detail::dynid_like<A>)
          return exact_binary(op, dynid{a}, b);
        else if constexpr (!detail::dynid_like<B>)
          return exact_binary(op, a, dynid{b});
        else
        {
          const detail::run_time_numbers numbers;
          const detail::dyn_fit          f{
            detail::planned_fit(operand(a), operand(b), detail::how(detail::dyn_task::result, op, 0))};
          const auto w{detail::exact_binary(op, a.Word, b.Word, f)};
          if (!w)
            return std::unexpected{w.error()};
          return dynid{*w, word_tag{}};
        }
      }
      // What a planned store gives, or false for the exact path.
      [[gnu::always_inline]] bool settled(const detail::dyn_plan& p, const detail::dyn_count& r, status& s)
      {
        if (r.Status == detail::dyn_status::ok) [[likely]]
        {
          detail::free_word(std::exchange(Word, detail::count_word(*p.Target, r.Count)));
          return true;
        }
        if (r.Status == detail::dyn_status::exact)
          return false;
        s = std::unexpected{r.Status == detail::dyn_status::overflow   ? error::overflow
                            : r.Status == detail::dyn_status::rounding ? error::rounding_error
                                                                       : error::division_by_zero};
        return true;
      }

      [[nodiscard]] const detail::dyn_type& type() const noexcept { return detail::type_of(Word); }

      template <class N>
      static constexpr policy_flag override_policy(policy_flag f)
      {
        return detail::override_flags(policy_of<N>, f);
      }

      // The type a text spells, holding 0, or the lower limit where 0 is no value.
      static result made(std::string_view text, const detail::name_sets& names)
      {
        if (const detail::dyn_word w{detail::known_text(text, names)}; w != 0) [[likely]]
          return dynid{w, word_tag{}};
        const detail::run_time_numbers numbers;
        const auto                     t{detail::read_type(text, names)};
        if (!t)
          return std::unexpected{t.error()};
        const grid& g{detail::details(**t).Grid};
        dynid       x{detail::exact_word(**t, g.representable(grid_number{0}) ? grid_number{0} : g.Lower), word_tag{}};
        detail::remember_text(text, x.Word, names);
        return x;
      }
      // The constructor's: a text that spells no type goes to the error handler.
      [[gnu::cold]] [[gnu::noinline]] void read(std::string_view text, const detail::name_sets& names)
      {
        Word = 1;
        if (result r{made(text, names)}; r)
          swap(*r);
        else
          detail::raise(r.error(), "dynid: the text is no id's type (q::id_text_error(text) says where it goes wrong)");
      }
      template <class Store>
      static result stored(result r, Store store)
      {
        if (r)
          if (const status s{store(*r)}; !s)
            return std::unexpected{s.error()};
        return r;
      }

      template <detail::static_number T>
      static detail::dyn_word word_of(const T& v)
      {
        if constexpr (detail::counts_in_64<detail::number_part_t<T>>)
          return detail::count_word(detail::static_type<T>(), detail::count_of_num(detail::number_part(v)));
        const detail::run_time_numbers numbers;
        return detail::exact_word(detail::static_type<T>(), *detail::exact_source(v));
      }

      status store_text(std::string_view text, const detail::name_sets& names, policy_flag flags)
      {
        const detail::run_time_numbers numbers;
        const auto                     v{detail::read_value(text, detail::details(type()).Meaning, names)};
        return v ? store_exact(*v, flags) : status{std::unexpected{v.error()}};
      }
      // v is in this type's unit.
      status store_exact(const grid_number& v, policy_flag flags)
      {
        const detail::dyn_type& t{type()};
        const auto              x{detail::exact_store(t, v, detail::override_flags(t.Policy, flags))};
        if (!x)
          return std::unexpected{x.error()};
        detail::free_word(std::exchange(Word, detail::exact_word(t, *x)));
        return {};
      }
      template <class V>
      [[gnu::always_inline]] status store_value(const V& v, policy_flag flags, // (inline: the flags are constants)
                                                const detail::dyn_operand& unit)
      {
        if constexpr (detail::dynid_result<V>)
          return v ? store_value(*v, flags, unit) : status{std::unexpected{v.error()}};
        else
        {
          if constexpr (!std::floating_point<V>)
          {
            if (detail::inline_word(Word) && without_block(v)) [[likely]]
              if (const detail::dyn_word w{detail::quick(operand(v, unit), detail::word_operand(Word),
                                                         detail::how(detail::dyn_task::store, flags))};
                  w != 0) [[likely]]
              {
                Word = w;
                return {};
              }
          }
          else if constexpr (sizeof(V) <= sizeof(double))
          {
            if (detail::inline_word(Word)) [[likely]]
              if (const detail::dyn_word w{
                    detail::quick_double(unit, detail::word_operand(Word), static_cast<double>(v),
                                         detail::how(detail::dyn_task::store_double, flags))};
                  w != 0) [[likely]]
              {
                Word = w;
                return {};
              }
          }
          return planned_store(v, flags, unit);
        }
      }
      template <class V>
      [[gnu::noinline]] status planned_store(const V& v, policy_flag flags, const detail::dyn_operand& unit)
      {
        {
          status                    s;
          const detail::dyn_operand me{detail::word_operand(Word)};
          if constexpr (std::floating_point<V>)
          {
            const detail::dyn_plan& p{detail::plan_of(unit, me, detail::how(detail::dyn_task::store_double, flags))};
            if (p.Kind == detail::dyn_kind::real && sizeof(V) <= sizeof(double)) [[likely]]
              if (settled(p, detail::count_of_double(p, static_cast<double>(v)), s)) [[likely]]
                return s;
          }
          else
          {
            const detail::dyn_operand x{operand(v, unit)};
            const detail::dyn_plan&   p{detail::plan_of(x, me, detail::how(detail::dyn_task::store, flags))};
            if (x.Ok && p.Kind == detail::dyn_kind::linear) [[likely]]
              if (settled(p, detail::linear(p, x.Num, 0), s)) [[likely]]
                return s;
          }
          return store_slowly(v, flags, unit);
        }
      }
      template <class V>
      [[gnu::cold]] [[gnu::noinline]] status store_slowly(const V& v, policy_flag flags,
                                                               const detail::dyn_operand& unit)
      {
        const detail::run_time_numbers numbers;
        const detail::dyn_operand      me{detail::word_operand(Word)};
        if constexpr (std::floating_point<V>)
        {
          const detail::dyn_fit f{detail::planned_fit(unit, me, detail::how(detail::dyn_task::store_double, flags))};
          if (f.Code != error{})
            return std::unexpected{f.Code};
          if (v - v != v - v && v == v && q::has_flag(detail::override_flags(me.Type->Policy, flags), clamp))
          {
            const grid& g{detail::details(*me.Type).Grid}; // an infinity
            return store_exact(v < 0 ? g.Lower : g.Upper, flags);
          }
          const auto x{detail::exact_source(v)};
          return x ? store_exact(detail::moved(*x, f.FA, f.SA), flags) : status{std::unexpected{x.error()}};
        }
        else
        {
          const detail::dyn_fit f{
            detail::planned_fit(operand(v, unit), me, detail::how(detail::dyn_task::store, flags))};
          return f.Code == error{} ? store_exact(detail::moved(exact(v), f.FA, f.SA), flags)
                                   : status{std::unexpected{f.Code}};
        }
      }
      template <class V>
      [[gnu::always_inline]] status compound(detail::arith_op op, const V& v, policy_flag flags)
      {
        if constexpr (detail::dynid_result<V>)
          return v ? compound(op, *v, flags) : status{std::unexpected{v.error()}};
        else
        {
          if (detail::inline_word(Word) && without_block(v)) [[likely]]
            if (const detail::dyn_word w{detail::quick(detail::word_operand(Word), operand(v),
                                                       detail::how(detail::dyn_task::compound, op, flags))};
                w != 0) [[likely]]
            {
              Word = w;
              return {};
            }
          return planned_compound(op, v, flags);
        }
      }
      template <class V>
      [[gnu::noinline]] status planned_compound(detail::arith_op op, const V& v, policy_flag flags)
      {
        {
          status                    s;
          const detail::dyn_operand x{detail::word_operand(Word)}, y{operand(v)};
          const detail::dyn_plan&   p{detail::plan_of(x, y, detail::how(detail::dyn_task::compound, op, flags))};
          if (x.Ok && y.Ok) [[likely]]
          {
            if (p.Kind == detail::dyn_kind::linear) [[likely]]
            {
              if (settled(p, detail::linear(p, x.Num, y.Num), s)) [[likely]]
                return s;
            }
            else if (p.Kind == detail::dyn_kind::quotient && settled(p, detail::quotient(p, x.Num, y.Num), s))
              return s;
          }
          return compound_slowly(op, v, flags);
        }
      }
      template <class V>
      [[gnu::cold]] [[gnu::noinline]] status compound_slowly(detail::arith_op op, const V& v, policy_flag flags)
      {
        const detail::run_time_numbers numbers;
        const detail::dyn_fit          f{detail::planned_fit(detail::word_operand(Word), operand(v),
                                                    detail::how(detail::dyn_task::compound, op, flags))};
        if (f.Code != error{})
          return std::unexpected{f.Code};
        const auto r{detail::exact_operation(op, detail::exact_value(Word), detail::moved(exact(v), f.FB, f.SB),
                                             detail::override_flags(type().Policy, flags))};
        return r ? store_exact(*r, flags) : status{std::unexpected{r.error()}};
      }

      detail::dyn_word Word;
    };
  } // namespace LIBQ_DYNID_VERSION

  namespace detail
  {
    inline namespace LIBQ_DYNID_VERSION
    {
      // The left side of x.with(F) = v and x.on_error(ec) = v. Channel takes a store's status.
      template <class Channel>
      class dynid_ref
      {
      public:
        dynid_ref(dynid& x, policy_flag flags, Channel c) : X{x}, Flags{flags}, Report{c} {}
        dynid_ref(const dynid_ref&)            = delete;
        dynid_ref& operator=(const dynid_ref&) = delete;

        template <dynid_source V>
        auto operator=(const V& v)
        {
          return Report(X.store_value(v, Flags, dyn_plain));
        }
        template <dynid_operand V>
        auto operator+=(const V& v)
        {
          return Report(X.compound(arith_op::add, v, Flags));
        }
        template <dynid_operand V>
        auto operator-=(const V& v)
        {
          return Report(X.compound(arith_op::sub, v, Flags));
        }
        template <dynid_operand V>
        auto operator*=(const V& v)
        {
          return Report(X.compound(arith_op::mul, v, Flags));
        }
        template <dynid_operand V>
        auto operator/=(const V& v)
        {
          return Report(X.compound(arith_op::div, v, Flags));
        }
        template <dynid_operand V>
        auto operator%=(const V& v)
        {
          return Report(X.compound(arith_op::mod, v, Flags));
        }

      private:
        dynid&      X;
        policy_flag Flags;
        Channel     Report;
      };
    } // namespace LIBQ_DYNID_VERSION
  } // namespace detail

  inline namespace LIBQ_DYNID_VERSION
  {
    template <detail::store_flags Pol>
    auto dynid::with(Pol&&) &
    {
      const auto report = [](status s) { return s; };
      return detail::dynid_ref<decltype(report)>{*this, detail::flags_of<Pol>, report};
    }
    template <class... Pol>
      requires detail::optional_flags<Pol...>
    auto dynid::on_error(error& ec, Pol&&...) &
    {
      const auto report = [&ec](const status& s)
      {
        if (!s && ec == error{})
          ec = s.error();
      };
      return detail::dynid_ref<decltype(report)>{*this, detail::flags_of<Pol...>, report};
    }
    template <class... Pol>
      requires detail::optional_flags<Pol...>
    auto dynid::on_error(error_set& set, Pol&&...) &
    {
      const auto report = [&set](const status& s)
      {
        if (!s)
          set.insert(s.error());
      };
      return detail::dynid_ref<decltype(report)>{*this, detail::flags_of<Pol...>, report};
    }
  } // namespace LIBQ_DYNID_VERSION

  inline std::ostream& operator<<(std::ostream& stream, const dynid& x) { return stream << to_string(x); }
} // namespace q

template <>
struct std::formatter<q::dynid> : std::formatter<std::string_view>
{
  auto format(const q::dynid& x, auto& ctx) const
  {
    return std::formatter<std::string_view>::format(to_string(x), ctx);
  }
};

#endif // LIBQ_DYNID_HPP
