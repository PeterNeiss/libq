// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_ARITHMETIC_HPP
#define LIBQ_ID_ARITHMETIC_HPP

#include <q/id/detail/config.hpp>

#include <q/id/compare.hpp> // the num type and its comparisons
#include <q/id/casts.hpp>
#include <q/id/detail/op_result.hpp>

#include <algorithm>
#include <ranges>
#include <type_traits> // std::common_type

// Free arithmetic over detail::addition, multiplication, division and modulo:
//   div, mod, divmod               with a rounding mode or an error&
//   mul<Out>, div<Out>(a, b)       the exact result, rounded once into Out
//   sum<Target>                    a range's total, checked once
//   min, max, midpoint, lerp       exact on mixed grids
//   std::common_type               the hull of two grids
// and the operators, with the overloads that pass a std::expected on (detail::lift_operand_v names their operands).
namespace q
{
  // div, mod and divmod take one trailing argument:
  //   op(l, r, policy)  a flag (round_floor) or make_policy<F>(): how the quotient rounds
  //   op(l, r, ec)      an error& that receives a zero divisor
  // detail::arith makes it the policy of the op's core.
#define LIBQ_WHY_arith_action                                                                                   \
  "div/mod/divmod take no hooks: on_clamp / on_wrap / on_error apply to a store - use b.on_clamp(f) etc. "      \
  "or a cast"

  namespace detail
  {
    template <class Op, class L, class R, policy_like P = call_policy<>>
    constexpr auto arith(Op op, const L& l, const R& r, P&& pol = {})
    {
      return op(l, r, std::forward<P>(pol));
    }

    // A flag as the policy: div(a, b, round_floor).
    template <class Op, class L, class R, policy_flag V>
    constexpr auto arith(Op op, const L& l, const R& r, flag<V>)
    {
      return op(l, r, make_policy<V>());
    }

    template <class Op, class L, class R>
    constexpr auto arith(Op op, const L& l, const R& r, error& ec)
    {
      return op(l, r, make_policy<checked>(ec));
    }

    // A hook would be ignored, since only a zero divisor can fail and stays in the result: rejected with a message.
    template <class A>
    inline constexpr bool is_action_tag_v =
      is_clamp_action<A>::value || is_wrap_action<A>::value || is_error_action<A>::value;

    struct div_op
    {
      template <class L, class R, class P>
      constexpr auto operator()(const L& l, const R& r, P&& p) const
      {
        return division<L, R, policy_of<P>>::div(l, r, p);
      }
    };
    struct mod_op
    {
      template <class L, class R, class P>
      constexpr auto operator()(const L& l, const R& r, P&& p) const
      {
        return modulo<L, R, policy_of<P>>::mod(l, r, p);
      }
    };
    struct divmod_op
    {
      template <class L, class R, class P>
      constexpr auto operator()(const L& l, const R& r, P&& p) const
      {
        return quotient_remainder<L, R, policy_of<P>>::divmod(l, r, p);
      }
    };
  } // namespace detail

  // A deleted overload takes each op's failing case, so that `requires { a + b; }` is false,
  // and a num does not fall back on its conversion to rational.

#define LIBQ_WHY_add                                                                                           \
  "addition: no result type - the exact sum's fractions pass 1024 bits (store an operand into a coarser type " \
  "first)"
#define LIBQ_WHY_sub                                                                                        \
  "subtraction: no result type - the exact difference's fractions pass 1024 bits (store an operand into a " \
  "coarser type first)"
#define LIBQ_WHY_mul                                                                                          \
  "multiplication: no result type - the exact product's fractions pass 1024 bits - round the product into a " \
  "coarser type with mul<Out>(a, b)"
#define LIBQ_WHY_div                                                                                    \
  "division: no result type - the divisor grid is the point 0, or the exact quotient's fractions pass " \
  "1024 bits"
#define LIBQ_WHY_mod "modulo requires notched grids (a continuous grid has no lattice)"
#define LIBQ_WHY_divmod "divmod requires notched grids (a continuous grid has no lattice)"

  namespace detail
  {
    // The flags a call's trailing argument selects: a policy's own, `checked` for an error&, an action's implied flags.
    template <class... Args>
    inline constexpr policy_flag call_flags = []() -> policy_flag
    {
      if constexpr (sizeof...(Args) == 0)
        return none;
      else if constexpr (one_shot_policy<Args...[0]>)
        return policy_of<Args...[0]>;
      else if constexpr (std::same_as<Args...[0], error&>)
        return checked;
      else
        return none; // a hook: rejected below
    }();

    // Each op is constrained first on detail::add_defined and the like (id/detail/addition.hpp, multiplication.hpp,
    // division.hpp), so a `requires` probe is false where the op cannot compile.
  } // namespace detail

  // (int&... takes no argument, so that an explicit one, as in mul<Out>(a, b),
  // selects mul<Out> below and never names L.)
#define LIBQ_ARITH_FN(name, op)                                                 \
  template <int&... Barrier, num_like L, num_like R, class... Args>             \
    requires detail::name##_defined<L, R, detail::call_flags<Args...>>          \
          && requires(L const& l, R const& r, Args&&... args)                   \
             {                                                                  \
               detail::arith(detail::op{}, l, r, std::forward<Args>(args)...);  \
             }                                                                  \
  [[nodiscard]] constexpr auto name(L const& lhs, R const& rhs, Args&&... args) \
  {                                                                             \
    return detail::arith(detail::op{}, lhs, rhs, std::forward<Args>(args)...);  \
  }                                                                             \
  template <int&... Barrier, num_like L, num_like R, class... Args>             \
    requires(!detail::name##_defined<L, R, detail::call_flags<Args...>>)        \
  auto name(L const&, R const&, Args&&...) = delete (LIBQ_WHY_##name);          \
  template <int&... Barrier, num_like L, num_like R, class... Args>             \
    requires(detail::name##_defined<L, R, detail::call_flags<Args...>>          \
             && (detail::is_action_tag_v<std::remove_cvref_t<Args>> || ...))    \
  auto name(L const&, R const&, Args&&...) = delete (LIBQ_WHY_arith_action);

  LIBQ_ARITH_FN(div, div_op)
  LIBQ_ARITH_FN(mod, mod_op)
  LIBQ_ARITH_FN(divmod, divmod_op)
#undef LIBQ_ARITH_FN

  // mul<Out>(a, b) / div<Out>(a, b): the exact product or quotient rounded once onto Out, by Out's policy under
  // the call's flag. Neither forms the exact result's grid, so they also work where its fractions would pass the limit.
  // div<Out> is an expected when the divisor's grid holds 0; then every failure is its error.
  namespace detail
  {
    template <num_like Out, std::size_t K, typename P>
    constexpr Out store_exact_into(const wide_rational<K>& v, P&& policy)
    {
      Out out{};
      assign_exact<rational>(out, v, policy, no_action{});
      return out;
    }
    // The same from a value with 64-bit numbers: a num or a rational.
    template <num_like Out, numeric V, typename P>
    constexpr Out store_into(const V& v, P&& policy)
    {
      Out out{};
      assignment<Out, V>::assign(out, v, policy, no_action{});
      return out;
    }
    // Native paths: the exact product as a num when its grid has 64-bit raws, else the product or quotient
    // as a 64-bit rational when it fits. Each rounds once, as the wide path does, which is the fallback.
    // A store of a num needs notches that fit (or round) and intervals that meet;
    // the wide path reports those cases at run time.
    template <num_like Out, policy_flag F, num_like A, num_like B>
    inline constexpr bool native_product = []
    {
      if constexpr (!mul_defined<A, B>)
        return false;
      else
      {
        using P = typename multiplication<A, B>::result;
        constexpr policy_flag all{override_flags(policy_of<Out>, F)};
        return values_fit_int64<P> && (notches_compatible<Out, P> || has_flag(all, snap))
            && (has_flag(all, clamp) || has_flag(all, wrap) || !excludes(interval_of<Out>, interval_of<P>));
      }
    }();
    template <num_like A, num_like B>
    inline constexpr bool rational_operands = rational_readable<A> && rational_readable<B>;

    // A store onto a lattice rounds a fraction as its reduced form would, so the quotient needs no gcd:
    // x/y as the unreduced (xn·yd)/(xd·yn). Den is 0 when y is 0 or a part passes 64 bits; try_div decides then.
    template <num_like Out>
    inline constexpr bool unreduced_store = lattice_codec<Out>.MaxDen != 0;
    constexpr rational unreduced_quotient(rational x, rational y) noexcept
    {
      std::uint64_t num, den;
      if (y.Num == 0 || mul_overflow(x.Num, abs_den(y.Den), &num) || mul_overflow(abs_den(x.Den), y.Num, &den)
          || !std::in_range<std::int64_t>(den))
        return rational_from_parts(0, 0);
      const std::int64_t d{static_cast<std::int64_t>(den)};
      return rational_from_parts(num, (x.Den < 0) != (y.Den < 0) ? -d : d);
    }

    template <num_like Out, num_like A, num_like B, typename P>
    constexpr Out mul_wide(const A& a, const B& b, P&& policy)
    {
      using E = wide_rational<exact_limbs<A, B, Out>>;
      return store_exact_into<Out>(E{exact_of(a)} * E{exact_of(b)}, policy);
    }
    template <num_like Out, num_like A, num_like B, typename P>
    constexpr Out div_wide(const A& a, const B& b, P&& policy)
    {
      using E = wide_rational<exact_limbs<A, B, Out>>;
      return store_exact_into<Out>(E{exact_of(a)} / E{exact_of(b)}, policy);
    }
    // The quotient as a reduced 64-bit rational, else wide.
    template <num_like Out, num_like A, num_like B, typename P>
    constexpr Out div_reduced(A a, B b, P policy)
    {
      if constexpr (rational_operands<A, B>)
        if (const auto q = try_div(as_rational(a), as_rational(b)))
          return store_into<Out>(*q, policy);
      return div_wide<Out>(a, b, policy);
    }
    // The same out of line: by value and under the flags F only,
    // so neither the operands nor a caller's error& leave registers. It returns its failure, which the caller reports.
    template <num_like Out>
    struct stored_or_error
    {
      Out   Value;
      error Code;
    };
    template <num_like Out, policy_flag F, num_like A, num_like B>
    [[gnu::cold]] [[gnu::noinline]] constexpr stored_or_error<Out> div_reduced_cold(A a, B b)
    {
      error     code{};
      const Out v{div_reduced<Out>(a, b, make_policy<F>(code))};
      return {v, code};
    }
    // The product's general store, likewise.
    template <num_like Out, policy_flag F, num_like A, num_like B>
    [[gnu::cold]] [[gnu::noinline]] constexpr stored_or_error<Out> mul_general_cold(A a, B b)
    {
      error      code{};
      const auto policy{make_policy<F>(code)};
      if constexpr (rational_operands<A, B>)
        if (const auto p = try_mul(as_rational(a), as_rational(b)))
          return {store_into<Out>(*p, policy), code};
      const Out v{mul_wide<Out>(a, b, policy)};
      return {v, code};
    }
    // A cold store's value, its failure reported by the caller's policy.
    template <num_like Out, typename P>
    constexpr Out reported(const stored_or_error<Out>& r, P& policy)
    {
      if (r.Code != error{})
        policy.report(r.Code);
      return r.Value;
    }

    // mul<Out> / div<Out> between anchored integer lattices within int64:
    // Out's value index is J = round(Ja·Jb·Cp / Cq) for a product, round(Ja·Cp / (Jb·Cq)) for a quotient,
    // with C = Notch_A·Notch_B / Notch_Out or Notch_A / (Notch_B·Notch_Out) reduced at compile time:
    // one rounded division, where every product is shown to fit int64.
    template <num_like X>
    inline constexpr bool int_lattice = []
    {
      if constexpr (!notched<X> || point_storage<X> || !integer_storage<X> || !values_fit_int64<X>)
        return false;
      else
        return anchored<X> && value_indices_fit_int64<X> && lower_index_fits_int64<X>;
    }();
    // A notch 1/2^k, 1 ≤ k ≤ 63.
    template <num_like X>
    inline constexpr bool binary_notch =
      notched<X> && grid_int{1} < grid_denominator(notch_of<X>) && grid_denominator(notch_of<X>).bit_width() <= 64
      && std::has_single_bit(static_cast<std::uint64_t>(grid_denominator(notch_of<X>)));
    template <num_like Out, num_like A, num_like B, bool Div>
    struct lattice_op
    {
      static constexpr bool grids = int_lattice<Out> && int_lattice<A> && int_lattice<B>;
      static constexpr grid_number C = []
      {
        if constexpr (!grids)
          return grid_number{1};
        else if constexpr (Div)
          return notch_of<A> / (notch_of<B> * notch_of<Out>);
        else
          return notch_of<A> * notch_of<B> / notch_of<Out>;
      }();
      static consteval grid_int max_abs_index(const grid_number& lo, const grid_number& hi)
      {
        const grid_number a{abs(lo)}, b{abs(hi)};
        return grid_numerator(a < b ? b : a);
      }
      static constexpr bool ok = []
      {
        if constexpr (!grids)
          return false;
        else
        {
          constexpr grid_int lim{std::int64_t{1} << 62};
          const grid_int     ja{max_abs_index(lower_index_of<A>, upper_index_of<A>)};
          const grid_int     jb{max_abs_index(lower_index_of<B>, upper_index_of<B>)};
          const grid_int     cp{grid_numerator(C)}, cq{grid_denominator(C)};
          if (!(max_index_of<Out> < (std::uint64_t{1} << 62)))
            return false;
          return Div ? ja * cp < lim && jb * cq < lim : ja * jb * cp < lim && cq < lim;
        }
      }();
      static constexpr std::int64_t Cp  = ok ? static_cast<std::int64_t>(grid_numerator(C)) : 1;
      static constexpr std::int64_t Cq  = ok ? static_cast<std::int64_t>(grid_denominator(C)) : 1;
      static constexpr std::int64_t Jlo = ok ? static_cast<std::int64_t>(grid_numerator(lower_index_of<Out>)) : 0;
    };
    // (One status byte, not two flags: GCC builds a second flag through the stack.)
    enum class lattice_status : std::uint8_t
    {
      ok,
      unhandled, // the general store decides (off the grid without a mode)
      overflow   // rounded, and past the limits of a checked Out
    };
    struct lattice_slot
    {
      std::uint64_t  Slot;
      lattice_status Status;
    };
    // Out's value index n/d (d ≠ 0) rounded by P onto Out's slots, with P's clamp or wrap past the limits.
    template <num_like Out, policy_flag P>
    [[gnu::always_inline]] constexpr lattice_slot lattice_round_slot(std::int64_t n, std::int64_t d) noexcept
    {
      constexpr std::int64_t jlo{static_cast<std::int64_t>(grid_numerator(lower_index_of<Out>))};
      constexpr bool         snp{has_flag(P, snap)};
      const auto             qr {div_rem_rounded(n, d, snp ? rounding_of(P) : round_mode::trunc)};
      if (!snp && qr.Remainder != 0)
        return {0, lattice_status::unhandled};
      const std::int64_t slot{qr.Quotient - jlo};
      if (slot >= 0 && std::cmp_less_equal(slot, max_index_of<Out>)) [[likely]]
        return {static_cast<std::uint64_t>(slot), lattice_status::ok};
      if constexpr (has_flag(P, clamp) || has_flag(P, wrap))
        return {past_range_slot<Out, has_flag(P, clamp)>(slot), lattice_status::ok};
      else if constexpr (is_checked(P))
        return {0, lattice_status::overflow};
      else
        return {0, lattice_status::unhandled};
    }
    template <num_like Out, policy_flag P, bool Div, num_like A, num_like B>
    [[gnu::always_inline]] constexpr lattice_slot lattice_op_slot(const A& a, const B& b) noexcept
    {
      using L = lattice_op<Out, A, B, Div>;
      const std::int64_t ja{value_index<std::int64_t>(a)};
      const std::int64_t jb{value_index<std::int64_t>(b)};
      return lattice_round_slot<Out, P>(Div ? ja * L::Cp : ja * jb * L::Cp, Div ? jb * L::Cq : L::Cq);
    }
    // a·b (Div: a/b) on two lattices through its slot: stored, or an overflow reported, or off the grid without a mode,
    // where the general store decides.
    template <num_like Out, bool Div, num_like A, num_like B, typename Pol>
    [[gnu::always_inline]] constexpr Out lattice_op_store(const A& a, const B& b, Pol& policy)
    {
      constexpr policy_flag P{policy_of<Pol>};
      const auto            s{lattice_op_slot<Out, P, Div>(a, b)};
      if (s.Status == lattice_status::ok) [[likely]]
        return Out::from_raw(raw_from_offset<Out>(s.Slot), unsafe);
      if (s.Status == lattice_status::overflow)
      {
        policy.report(error::overflow);
        return Out{};
      }
      if constexpr (Div)
        return reported(div_reduced_cold<Out, P>(a, b), policy);
      else
        return reported(mul_general_cold<Out, P>(a, b), policy);
    }
    // A count of units U onto Out (sum's total): Out's value index is count·Cp/Cq, C = U/Notch_Out,
    // while the product fits int64.
    template <num_like Out, grid_number U>
    inline constexpr bool units_onto = []
    {
      if constexpr (!int_lattice<Out>)
        return false;
      else
      {
        const grid_number  c{U / notch_of<Out>};
        constexpr grid_int lim{std::int64_t{1} << 62};
        return grid_numerator(c) < lim && grid_denominator(c) < lim && max_index_of<Out> < (std::uint64_t{1} << 62);
      }
    }();

    // The exact result of a op b stores into Out under P with no run-time failure
    // (false where a op b has no result type of its own).
    template <num_like Out, policy_flag P, class A, class B>
    consteval bool product_proven()
    {
      if constexpr (requires(const A& a, const B& b) { a * b; })
        return store_proven<Out, decltype(std::declval<const A&>() * std::declval<const B&>()), P>;
      else
        return false;
    }
    template <num_like Out, policy_flag P, class A, class B>
    consteval bool quotient_proven()
    {
      if constexpr (requires(const A& a, const B& b) { a / b; })
        return store_proven<Out, unwrap_t<decltype(std::declval<const A&>() / std::declval<const B&>())>, P>;
      else
        return false;
    }
    // The flags of mul<Out> / div<Out>'s trailing argument: a flag, or none.
    template <class... Fl>
    concept call_flag_args = sizeof...(Fl) <= 1 && (flag_like<Fl> && ...);
  } // namespace detail

  // mul<Out>(a, b) / div<Out>(a, b): the exact product or quotient stored once into Out, by Out's policy
  // and the call's flag. Out where the grids or the flags prove the store, else std::expected<Out, error>;
  // div's also when the divisor's grid holds 0.
  template <num_like Out, num_like A, num_like B, class... Fl>
    requires detail::call_flag_args<Fl...>
  [[nodiscard]] constexpr auto mul(const A& a, const B& b, const Fl&...)
  {
    constexpr policy_flag F{detail::call_flags<Fl...>};
    constexpr policy_flag P{detail::override_flags(policy_of<Out>, F)};
    const auto product = [&](auto&& policy) -> Out
    {
      if constexpr (detail::native_product<Out, F, A, B>)
        return detail::store_into<Out>(a * b, policy);
      else
      {
        if constexpr (detail::lattice_op<Out, A, B, false>::ok)
          return detail::lattice_op_store<Out, false>(a, b, policy);
        else
        {
          if constexpr (detail::rational_operands<A, B>)
            if (const auto p = detail::try_mul(detail::as_rational(a), detail::as_rational(b)))
              return detail::store_into<Out>(*p, policy);
          return detail::mul_wide<Out>(a, b, policy);
        }
      }
    };
    if constexpr (detail::product_proven<Out, P, A, B>())
      return product(make_policy<P>());
    else
      return detail::try_store<Out, P>([&](Out& out, auto&& policy) { out = product(policy); });
  }

  template <num_like Out, num_like A, num_like B, class... Fl>
    requires detail::call_flag_args<Fl...>
  [[nodiscard]] constexpr auto div(const A& a, const B& b, const Fl&...) -> std::conditional_t<
    detail::divisor_excludes_zero<B>
      && detail::quotient_proven<Out, detail::override_flags(policy_of<Out>, detail::call_flags<Fl...>), A, B>(),
    Out,
    std::expected<Out, error>>
  {
    constexpr policy_flag F{detail::call_flags<Fl...>};
    const auto quotient = [&](auto&& policy)
    {
      // (Binary notches decode without a gcd, so the unreduced quotient below is as cheap there.)
      if constexpr (detail::lattice_op<Out, A, B, true>::ok
                    && !(detail::rational_operands<A, B> && detail::unreduced_store<Out> && detail::binary_notch<A>
                         && detail::binary_notch<B>))
        return detail::lattice_op_store<Out, true>(a, b, policy);
      else if constexpr (detail::rational_operands<A, B> && detail::unreduced_store<Out>)
      {
        if (const auto q = detail::unreduced_quotient(detail::as_rational(a), detail::as_rational(b)); q.Den != 0)
          [[likely]]
          return detail::store_into<Out>(q, policy);
        return detail::reported(detail::div_reduced_cold<Out, policy_of<decltype(policy)>>(a, b), policy);
      }
      else
        return detail::div_reduced<Out>(a, b, policy);
    };
    constexpr policy_flag P{detail::override_flags(policy_of<Out>, F)};
    if constexpr (detail::divisor_excludes_zero<B> && detail::quotient_proven<Out, P, A, B>())
      return quotient(make_policy<P>());
    else
    {
      if constexpr (!detail::divisor_excludes_zero<B>)
        if (b == 0)
          return std::unexpected{error::division_by_zero};
      return detail::try_store<Out, P>([&](Out& out, auto&& policy) { out = quotient(policy); });
    }
  }

  // The operators: each result keeps the policy its operands share (detail::result_flags).
  template <num_like L, num_like R>
    requires detail::add_defined<L, R>
  [[nodiscard]] constexpr auto operator+(L lhs, R rhs)
  {
    return detail::add_op{}(lhs, rhs, detail::call_policy<>{});
  }
  template <num_like L, num_like R>
    requires(!detail::add_defined<L, R>)
  auto operator+(L, R) = delete (LIBQ_WHY_add);

  template <num_like L, num_like R>
    requires detail::sub_defined<L, R>
  [[nodiscard]] constexpr auto operator-(L lhs, R rhs)
  {
    return detail::sub_op{}(lhs, rhs, detail::call_policy<>{});
  }
  template <num_like L, num_like R>
    requires(!detail::sub_defined<L, R>)
  auto operator-(L, R) = delete (LIBQ_WHY_sub);

  template <num_like L, num_like R>
    requires detail::mul_defined<L, R>
  [[nodiscard]] constexpr auto operator*(L lhs, R rhs)
  {
    return detail::mul_op{}(lhs, rhs, detail::call_policy<>{});
  }
  template <num_like L, num_like R>
    requires(!detail::mul_defined<L, R>)
  auto operator*(L, R) = delete (LIBQ_WHY_mul);

  // `/` and `%` do not depend on what the operands' types round: the exact quotient, and the remainder of the quotient
  // truncated toward zero. A rounded division names its mode at the call (div, mod), or is a store into a type
  // that rounds (x /= b). Only `unsafe` is taken from the operands: it skips the zero-divisor check.
  namespace detail
  {
    template <num_like L, num_like R>
    inline constexpr policy_flag operator_flags = (policy_of<L> | policy_of<R>) & unsafe_marker;
  } // namespace detail
  template <num_like L, num_like R>
    requires detail::div_defined<L, R, detail::operator_flags<L, R>>
  [[nodiscard]] constexpr auto operator/(L lhs, R rhs)
  {
    return q::div(lhs, rhs, make_policy<detail::operator_flags<L, R>>());
  }
  template <num_like L, num_like R>
    requires(!detail::div_defined<L, R, detail::operator_flags<L, R>>)
  auto operator/(L, R) = delete (LIBQ_WHY_div);

  template <num_like L, num_like R>
    requires detail::mod_defined<L, R, detail::operator_flags<L, R>>
  [[nodiscard]] constexpr auto operator%(L lhs, R rhs)
  {
    return q::mod(lhs, rhs, make_policy<detail::operator_flags<L, R>>());
  }
  template <num_like L, num_like R>
    requires(!detail::mod_defined<L, R, detail::operator_flags<L, R>>)
  auto operator%(L, R) = delete (LIBQ_WHY_mod);
#undef LIBQ_WHY_arith_action
#undef LIBQ_WHY_add
#undef LIBQ_WHY_sub
#undef LIBQ_WHY_mul
#undef LIBQ_WHY_div
#undef LIBQ_WHY_mod
#undef LIBQ_WHY_divmod

  namespace detail
  {
    // How many raws of B a 32-bit accumulator sums without overflow, at most 2^30; 0 when a raw passes the lane.
    // A vector register holds twice as many 32-bit lanes as int64 ones.
    template <num_like B>
    inline constexpr std::int64_t lane32_block = []
    {
      const grid_int      lo{raw_lo_exact<B>}, hi{raw_hi_exact<B>};
      const grid_int      mag{lo.negative() && hi < -lo ? -lo : hi};
      const std::uint64_t limit{lo.negative() ? std::uint64_t{0x7fff'ffff} : std::uint64_t{0xffff'ffff}};
      if (grid_int{limit} < mag)
        return std::int64_t{0};
      const std::uint64_t m{static_cast<std::uint64_t>(mag)};
      return m == 0 ? std::int64_t{1} << 30
                    : static_cast<std::int64_t>(std::min<std::uint64_t>(limit / m, std::uint64_t{1} << 30));
    }();

    // A sum of fractions p/q with q ≤ D is a whole number of 1/lcm(1, …, D),
    // so continuous elements add as numerators over that denominator. Its bits are capped (D up to about 2800).
    // lcm(1..D) ≥ 2^D for D ≥ 7, so a bound past twice the cap needs no lcm to be rejected.
    inline constexpr int max_continuous_sum_bits = 4096;

    // lcm(1, …, d): the largest power of each prime up to d.
    consteval grid_int lcm_up_to(std::uint64_t d)
    {
      grid_int l{1};
      for (std::uint64_t p = 2; p <= d; ++p)
      {
        bool prime{true};
        for (std::uint64_t f = 2; f * f <= p && prime; ++f)
          prime = p % f != 0;
        if (prime)
        {
          std::uint64_t pk{p};
          while (pk <= d / p)
            pk *= p;
          l = l * grid_int{pk};
        }
      }
      return l;
    }

    // The bits of lcm(1..D) for B's bound D (past the cap: cap + 1).
    template <num_like B>
    consteval int continuous_sum_bits_of()
    {
      const grid_int d{grid_numerator(grid_of<B>.MaxDenominator)};
      if (grid_int{2 * max_continuous_sum_bits} < d)
        return max_continuous_sum_bits + 1;
      return bit_width_of(lcm_up_to(static_cast<std::uint64_t>(d)));
    }
    template <num_like B>
    inline constexpr int continuous_sum_bits = continuous_sum_bits_of<B>();
  } // namespace detail

  // sum<Target>: the exact total, stored once into Target by its policy.
  // A `target += b` per element would check every prefix, which does not vectorize.
  // Integer raws sum value indices in a wide integer with 64 bits of headroom for the count.
  // Raws up to 32 bits add in blocks, the loop that vectorizes: in 32-bit lanes where a block of 64 fits them,
  // else in int64. Continuous elements add over lcm(1..D), D their denominator bound; n copies of a point are n·value.
  namespace detail
  {
    // Every partial sum of B values lies on Target's lattice (or Target rounds):
    // B anchored, its step a whole number of Target's notches, Target anchored.
    template <num_like Target, num_like B>
    consteval bool sums_on_lattice()
    {
      if constexpr (has_flag(policy_of<Target>, snap))
        return true;
      else if constexpr (!notched<Target> || (!point_grid<B> && !notched<B>))
        return false; // continuous: denominators up to lcm(1..D) - reported
      else
      {
        if (!point_grid<B> && !grid_divides_evenly(lower_of<B>, notch_of<B>))
          return false;
        const grid_number step{point_grid<B> ? lower_of<B> : notch_of<B>};
        return grid_divides_evenly(step, notch_of<Target>) && grid_divides_evenly(lower_of<Target>, notch_of<Target>);
      }
    }
    // A total of a run-time count of B values fits Target only by its policy.
    template <num_like Target, num_like B>
    inline constexpr bool sum_proven =
      !is_checked(policy_of<Target>)
      || (has_any_flag(policy_of<Target>, clamp | wrap) && sums_on_lattice<Target, B>());

    template <num_like Target, class Rng, class Pol>
    constexpr void sum_into(Rng&& r, Target& out, Pol& policy)
    {
      using B = std::remove_cvref_t<std::ranges::range_reference_t<Rng>>;

      if constexpr (detail::integer_storage<B> && !detail::point_storage<B> && detail::notched<B>)
      {
        // The total in units of U, the value unit: the notch on an anchored grid,
        // so each value counts as its value index.
        constexpr grid_number U{grid_of<B>.value_unit()};
        constexpr int         bits{detail::signed_value_bits({detail::units_lo<B, U>, detail::units_hi<B, U>}) + 64};
        using I = detail::wide_sint<detail::limbs_for_bits(bits)>;
        I total{0};
        if constexpr (!detail::wide_index_storage<B> && sizeof(detail::raw_t<B>) <= 4)
        {
          // Each value is base + raw·scale units, in the total's type: a grid far from 0 has a base past 64 bits.
          constexpr I base {detail::index_storage<B> ? static_cast<I>(detail::units_lo<B, U>) : I{0}};
          constexpr I scale{static_cast<I>(detail::exact_quotient(notch_of<B>, U))};
          auto        it   {std::ranges::begin(r)};
          auto        end  {std::ranges::end(r)};
          while (it != end)
          {
            std::int64_t acc{0}, cnt{0};
            // (A range whose end is a sentinel, not an iterator, has no distance to it: the loop below.)
            if constexpr (std::ranges::random_access_range<Rng>
                          && std::sized_sentinel_for<std::ranges::sentinel_t<Rng>, std::ranges::iterator_t<Rng>>)
            {
              if constexpr (constexpr std::int64_t lanes{detail::lane32_block<B>}; lanes >= 64)
              {
                using L = std::conditional_t<detail::raw_lo_exact<B>.negative(), std::int32_t, std::uint32_t>;
                const std::int64_t block{std::min<std::int64_t>(end - it, lanes)};
                L                  a{0};
                // Runs of 64 first: -O2 vectorizes a loop of known length, but not one that needs a remainder loop.
                std::int64_t j{0};
                for (; j + 64 <= block; j += 64)
                  for (std::int64_t k = 0; k < 64; ++k)
                    a += static_cast<L>(it[j + k].raw());
                for (; j < block; ++j)
                  a += static_cast<L>(it[j].raw());
                acc = static_cast<std::int64_t>(a);
                it += block;
                cnt = block;
              }
              else
              {
                const std::int64_t block{std::min<std::int64_t>(end - it, std::int64_t{1} << 30)};
                for (std::int64_t j = 0; j < block; ++j)
                  acc += detail::raw_int64(it[j]);
                it += block;
                cnt = block;
              }
            }
            else
            {
              for (; it != end && cnt < (std::int64_t{1} << 30); ++it, ++cnt)
                acc += detail::raw_int64(*it);
            }
            if constexpr (scale == I{1})
              total += I{acc} + I{cnt} * base;
            else
              total += I{acc} * scale + I{cnt} * base;
          }
        }
        else if constexpr (!detail::wide_index_storage<B> && detail::values_fit_int64<B>
                           && detail::signed_value_bits({detail::units_lo<B, U>, detail::units_hi<B, U>}) < 60)
        {
          // Each value's units fit int64 with room: sum blocks of them in int64, and the blocks in the total.
          constexpr int          bits {detail::signed_value_bits({detail::units_lo<B, U>, detail::units_hi<B, U>})};
          constexpr std::int64_t block{std::int64_t{1} << (62 - bits)};
          std::int64_t           acc{0}, cnt{0};
          for (const auto& b : r)
          {
            acc += detail::value_in_units<std::int64_t, U>(b);
            if (++cnt == block) [[unlikely]]
            {
              total += I{acc};
              acc = 0;
              cnt = 0;
            }
          }
          total += I{acc};
        }
        else
          for (const auto& b : r)
            total += detail::value_in_units<I, U>(b);
        if constexpr (!detail::wide_valued<B> && detail::units_onto<Target, U>)
        {
          // A total within int64 onto a lattice: one rounded division.
          constexpr std::int64_t lo{std::numeric_limits<std::int64_t>::min()},
                                 hi{std::numeric_limits<std::int64_t>::max()};
          constexpr grid_number  c {U / notch_of<Target>};
          constexpr std::int64_t cp{static_cast<std::int64_t>(detail::grid_numerator(c))};
          constexpr std::int64_t cq{static_cast<std::int64_t>(detail::grid_denominator(c))};
          std::int64_t           n;
          if (!(total < I{lo}) && !(I{hi} < total) && !detail::mul_overflow(static_cast<std::int64_t>(total), cp, &n))
            if (const auto s =
                  detail::lattice_round_slot<Target, detail::store_flags_of<Target, policy_of<Pol>>>(n, cq);
                s.Status == detail::lattice_status::ok)
            {
              out = Target::from_raw(detail::raw_from_offset<Target>(s.Slot), unsafe);
              return;
            }
        }
        if constexpr (!detail::wide_valued<B>)
        {
          // A total within int64: the cheaper 64-bit rational store.
          constexpr std::int64_t lo{std::numeric_limits<std::int64_t>::min()},
                                 hi{std::numeric_limits<std::int64_t>::max()};
          if (!(total < I{lo}) && !(I{hi} < total))
            if (const auto v = detail::try_mul(detail::rational{static_cast<std::int64_t>(total)},
                                               detail::to_rational(U)))
            {
              detail::assignment<Target, detail::rational>::assign(out, *v, policy, detail::no_action{});
              return;
            }
        }
        constexpr std::size_t K{detail::limbs_for_bits(I::bits + detail::exact_value_bits<B>
                                                       + detail::exact_value_bits<Target>)};
        using W = detail::wide_sint<K>;
        const detail::wide_rational<K> v{static_cast<W>(total) * static_cast<W>(detail::grid_numerator(U)),
                                         static_cast<W>(detail::grid_denominator(U))};
        detail::assign_exact<detail::rational>(out, v, policy, detail::no_action{});
      }
      else if constexpr (detail::point_storage<B>)
      {
        // n copies of the one value: n·value.
        std::uint64_t n{0};
        for ([[maybe_unused]] const auto& b : r)
          ++n;
        constexpr std::size_t K{detail::limbs_for_bits(detail::exact_value_bits<B> + 66)};
        using W = detail::wide_sint<K>;
        const detail::wide_rational<K> v{detail::exact_of<K>(lower_of<B>)
                                         * detail::wide_rational<K>{W{n}, W{1}}};
        detail::assign_exact<detail::rational>(out, v, policy, detail::no_action{});
      }
      else
      {
        // Continuous elements: the numerators p·(L/q) add exactly, L = lcm(1..D),
        // with 64 bits of headroom for the count.
        static_assert(detail::continuous_sum_bits<B> <= detail::max_continuous_sum_bits,
                      "sum: the elements' denominator bound is too large for an exact total (lcm(1..D) passes "
                      "4096 bits) - store them onto a notched grid first");
        constexpr int bits{detail::continuous_sum_bits<B>};
        using N = detail::wide_uint<detail::limbs_for_bits(bits)>;
        // (A rejected bound forms no lcm, which would take the compiler seconds.)
        constexpr std::uint64_t D{
          bits > detail::max_continuous_sum_bits
            ? std::uint64_t{1}
            : static_cast<std::uint64_t>(detail::grid_numerator(grid_of<B>.MaxDenominator))};
        constexpr N L{static_cast<N>(detail::lcm_up_to(D))};
        constexpr std::size_t K{detail::limbs_for_bits(bits + detail::exact_value_bits<B> + 66)};
        using I = detail::wide_sint<K>;
        I total{0};
        for (const auto& b : r)
        {
          auto e {detail::exact_of(b)}; // Den > 0
          auto qr{detail::divmod_small(L, static_cast<std::uint64_t>(e.Den))};
          if (qr.Remainder != 0 || bit_width_of(e.Den) > 64) [[unlikely]] // (ADL: wide_int's friend)
          {
            e  = detail::reduced(e); // a raw built unreduced: its reduced Den ≤ D divides L
            qr = detail::divmod_small(L, static_cast<std::uint64_t>(e.Den));
          }
          total += static_cast<I>(e.Num) * static_cast<I>(qr.Quotient);
        }
        const detail::wide_rational<K> v{total, static_cast<I>(L)};
        detail::assign_exact<detail::rational>(out, v, policy, detail::no_action{});
      }
    }
  } // namespace detail

  // The total stored into Target: Target where its policy takes any total (clamp, wrap, unsafe), else an expected,
  // since the count is known at run time only. A flag may follow: sum<Target>(r, clamp).
  template <num_like Target, std::ranges::input_range Rng>
    requires num_like<std::remove_cvref_t<std::ranges::range_reference_t<Rng>>>
  [[nodiscard]] constexpr auto sum(Rng&& r)
  {
    using B = std::remove_cvref_t<std::ranges::range_reference_t<Rng>>;
    if constexpr (detail::sum_proven<Target, B>)
    {
      Target out{};
      auto   policy{make_policy<policy_of<Target>>()};
      detail::sum_into(r, out, policy);
      return out;
    }
    else
      return detail::try_store<Target, policy_of<Target>>(
        [&](Target& out, auto&& policy) { detail::sum_into(r, out, policy); });
  }
  template <num_like Target, std::ranges::input_range Rng, detail::store_flags Pol>
    requires num_like<std::remove_cvref_t<std::ranges::range_reference_t<Rng>>>
  [[nodiscard]] constexpr auto sum(Rng&& r, Pol&&)
  {
    using twin = detail::store_twin<Target, policy_of<Pol>>;
    return twin::back(q::sum<typename twin::type>(std::forward<Rng>(r)));
  }


  namespace detail
  {
    // lerp's type: the lattice of a + (b − a)·t. When t's grid lies in [0, 1], the result lies between a and b,
    // so the interval narrows to the hull of their ranges.
    template <num_like W, num_like A, num_like B, num_like T>
    consteval grid lerp_grid()
    {
      grid g{grid_of<W>};
      if constexpr (lower_of<T> >= 0 && upper_of<T> <= 1)
      {
        grid_number lo{lower_of<A> < lower_of<B> ? lower_of<A> : lower_of<B>};
        grid_number hi{upper_of<A> < upper_of<B> ? upper_of<B> : upper_of<A>};
        if (g.Notch != 0) // onto the lattice, inward
        {
          const grid_number base{g.Lower}, n{g.Notch};
          lo = base + n * grid_round<round_mode::ceil>((lo - base) / n);
          hi = base + n * grid_round<round_mode::floor>((hi - base) / n);
        }
        // Only ever narrower: a point (the lerp of constants) stays a point.
        g.Lower = g.Lower < lo ? lo : g.Lower;
        g.Upper = hi < g.Upper ? hi : g.Upper;
      }
      return g;
    }
  } // namespace detail

  // lerp(a, b, t) = a + (b − a)·t, with t a num. With t in [0, 1] the result's range is that of a and b together.
  template <num_like A, num_like B, num_like T>
  [[nodiscard]] constexpr auto lerp(A a, B b, T t)
  {
    const auto w{a + (b - a) * t};
    using W = std::remove_cvref_t<decltype(w)>;
    using R = id<key{detail::lerp_grid<W, A, B, T>(), policy_of<W>}>;
    if constexpr (std::is_same_v<R, W>)
      return w;
    else
      return R{w, unsafe}; // within R by the bound above
  }

  // common_num: the smallest type that holds every value of L and R (grid `hull`), under the policy both share.
  // It is their std::common_type.
  namespace detail
  {
    template <num_like Lhs, num_like Rhs>
    struct common_num
    {
      using type = id<key{hull(grid_of<Lhs>, grid_of<Rhs>), result_flags<Lhs, Rhs>}>;
    };

    // One type stays itself, policy included.
    template <num_like Same>
    struct common_num<Same, Same>
    {
      using type = Same;
    };
  } // namespace detail

  // min, max and midpoint, found by argument-dependent lookup. midpoint is the *exact* mean, on a finer grid.
  // There is no `clamp` function, since the name is a flag: Target{v, clamp}.
  namespace detail
  {
    // The type of min(a, b) or max(a, b):
    // the hull's lattice over the values the result can take. One type stays itself.
    template <num_like Lhs, num_like Rhs, bool Max>
    consteval grid extreme_grid()
    {
      grid        h{hull(grid_of<Lhs>, grid_of<Rhs>)};
      const grid& a{grid_of<Lhs>};
      const grid& b{grid_of<Rhs>};
      if constexpr (Max)
        h.Lower = a.Lower < b.Lower ? b.Lower : a.Lower;
      else
        h.Upper = a.Upper < b.Upper ? a.Upper : b.Upper;
      if (h.Lower == h.Upper) // one value left (min of two points): the point grid, not a notch on one value
        return grid{h.Lower};
      return h;
    }
    template <num_like Lhs, num_like Rhs, bool Max>
    struct extreme_type
    {
      using type = id<key{extreme_grid<Lhs, Rhs, Max>(), result_flags<Lhs, Rhs>}>;
    };
    template <num_like Same, bool Max>
    struct extreme_type<Same, Same, Max>
    {
      using type = Same;
    };

    // The smaller (Max false) or the larger operand, typed by the values they can take.
    // The winner always fits, so it is stored without a check (a tie keeps a).
    // An operand whose range never reaches the other's is decided at compile time.
    template <bool Max, num_like Lhs, num_like Rhs>
    constexpr auto extreme(Lhs a, Rhs b) -> typename extreme_type<Lhs, Rhs, Max>::type
    {
      using R = typename extreme_type<Lhs, Rhs, Max>::type;
      const auto b_wins = [&] { return Max ? a < b : b < a; };
      if constexpr (std::is_same_v<Lhs, Rhs>)
        return b_wins() ? b : a;
      else if constexpr (Max ? upper_of<Rhs> <= lower_of<Lhs> : upper_of<Lhs> <= lower_of<Rhs>) // a always wins
        return R{a, unsafe};
      else if constexpr (Max ? upper_of<Lhs> < lower_of<Rhs> : upper_of<Rhs> < lower_of<Lhs>) // b always wins
        return R{b, unsafe};
      else
        return b_wins() ? R{b, unsafe} : R{a, unsafe};
    }
  } // namespace detail

  template <num_like Lhs, num_like Rhs>
  [[nodiscard]] constexpr auto min(Lhs a, Rhs b)
  {
    return detail::extreme<false>(a, b);
  }
  template <num_like Lhs, num_like Rhs>
  [[nodiscard]] constexpr auto max(Lhs a, Rhs b)
  {
    return detail::extreme<true>(a, b);
  }

  // The exact average, on the refined sum grid.
  template <num_like Lhs, num_like Rhs>
  [[nodiscard]] constexpr auto midpoint(Lhs a, Rhs b)
  {
    return (a + b) * 0.5_q;
  }

  // The operators on std::expected: a result that can fail chains without unwrapping, `a / b * gain + offset`.
  // The first error passes through; an operation that fails inside the chain reports its own.
  // One overload per operator covers the three shapes (either operand, or both, an expected),
  // and calls the plain operator on the values.
  namespace detail
  {
    // Other types whose results chain the same way (units.hpp: quantity).
    template <class T>
    inline constexpr bool lift_operand_v = num_like<T>;

    // An expected operand, or a std::cw<V> on exactly one side, which is its point (id/detail/constant.hpp):
    // x * std::cw<N>. (Without these an integer num and a wrapper would both convert to builtins.)
    template <class L, class R>
    concept lift_operands = constant_operands<L, R>
                         || ((expected_like<L> || expected_like<R>)
                             && (lift_operand_v<unwrap_t<L>> || lift_operand_v<unwrap_t<R>>));

    // An operand's value as the lift operators combine it: an expected's value, a wrapper's point.
    template <class T>
    using operand_t = unwrap_t<std::remove_cvref_t<decltype(operand(std::declval<const T&>()))>>;
  } // namespace detail

  // A compound assignment takes a std::cw<V> as its point too: x += std::cw<1>.
#define LIBQ_LIFT_OP(op)                                                           \
  template <class L, class R>                                                      \
    requires detail::lift_operands<L, R>                                           \
          && requires(detail::operand_t<L> l, detail::operand_t<R> r) { l op r; }  \
  [[nodiscard]] constexpr auto operator op(L const& lhs, R const& rhs)             \
  {                                                                                \
    if constexpr (detail::expected_like<L> || detail::expected_like<R>)            \
      return detail::lift([](auto const& l, auto const& r) { return l op r; },     \
                          detail::operand(lhs), detail::operand(rhs));             \
    else                                                                           \
      return detail::operand(lhs) op detail::operand(rhs);                         \
  }                                                                                \
  template <class B, detail::constant_number C>                                    \
    requires requires(B&& b) { std::forward<B>(b) op##= detail::point_of_t<C>{}; } \
  constexpr decltype(auto) operator op##=(B&& b, C)                                \
  {                                                                                \
    return std::forward<B>(b) op##= detail::point_of_t<C>{};                       \
  }

  LIBQ_LIFT_OP(+)
  LIBQ_LIFT_OP(-)
  LIBQ_LIFT_OP(*)
  LIBQ_LIFT_OP(/)
  LIBQ_LIFT_OP(%)
#undef LIBQ_LIFT_OP

  // A builtin number has no grid, so `num op n` is rejected, with the fix in the message: 1_q, std::cw<n>,
  // or a num over n's range. Deleted, so that `requires { b + 1; }` is false. Comparisons with integers are fine.
  namespace detail
  {
    // (And a std::cw of a double. One atomic constraint, so that a diagnostic explains it in one line.)
    template <typename A>
    concept builtin_arithmetic = bool(std::is_arithmetic_v<A> || floating_constant<A>);
  } // namespace detail

#define LIBQ_SCALAR_MSG                                                                      \
  "a num cannot be combined with a raw scalar: give the scalar a grid — "                    \
  "`1_q`, `0.5_q`, `std::cw<n>` for a computed integer, or `id<\"[lo..hi]\">::try_make(n)` " \
  "for a run-time value with a known range"
#define LIBQ_NO_SCALAR(op)                                  \
  template <num_like B, detail::builtin_arithmetic A>       \
  void operator op(B const&, A) = delete (LIBQ_SCALAR_MSG); \
  template <detail::builtin_arithmetic A, num_like B>       \
  void operator op(A, B const&) = delete (LIBQ_SCALAR_MSG); \
  template <num_like B, detail::builtin_arithmetic A>       \
  void operator op##=(B&, A) = delete (LIBQ_SCALAR_MSG);

  LIBQ_NO_SCALAR(+)
  LIBQ_NO_SCALAR(-)
  LIBQ_NO_SCALAR(*)
  LIBQ_NO_SCALAR(/)
  LIBQ_NO_SCALAR(%)
#undef LIBQ_NO_SCALAR
#undef LIBQ_SCALAR_MSG

  // The exception: `x += n`, `x -= n`, `x *= n` with a builtin integer. The result's type is x's, so n needs none:
  // it counts as the num on its type's range (policy_ref.hpp lifted_t), and the store follows the usual rules:
  // a checked type names a channel. A division takes only nums, since an integer's range holds 0.
#define LIBQ_STEP_MSG                                                                                  \
  "libq: x op= n stores the result back into x, which the grids cannot prove for a builtin integer - " \
  "use a clamp or wrap type, report with x.on_error(ec) op= n (or a hook, x.on_error(f)), or opt out with unsafe"
#define LIBQ_INTEGER_STEP(op)                                                                    \
  template <num_like B, detail::builtin_arithmetic A>                                            \
    requires detail::step_integer<A>                                                             \
  void operator op(B&, A) = delete (LIBQ_STEP_MSG);                                              \
  template <num_like B, detail::builtin_arithmetic A>                                            \
    requires detail::step_integer<A> && requires(B& b, const detail::lifted_t<A>& v) { b op v; } \
  constexpr B& operator op(B& b, A a)                                                            \
  {                                                                                              \
    return b op detail::lift_integer(a);                                                         \
  }

  LIBQ_INTEGER_STEP(+=)
  LIBQ_INTEGER_STEP(-=)
  LIBQ_INTEGER_STEP(*=)
#undef LIBQ_INTEGER_STEP
#undef LIBQ_STEP_MSG

  // An index converts to the builtin integers (core.hpp), so a builtin operator would take it:
  // a bit or shift operator, or a compound assignment into a builtin number. Deleted, with the spelling that says so.
  // Subscripts stay: they are what an index is for.
#define LIBQ_BUILTIN_MSG                                                                          \
  "a num takes no builtin integer operator: read the value into the builtin type first (int n = " \
  "x; or x.to<T>()), or keep the arithmetic on nums"
#define LIBQ_NO_BUILTIN(op)                                         \
  template <num_like B, class A>                                    \
    requires detail::builtin_arithmetic<A> || num_like<A>           \
  void operator op(B const&, A const&) = delete (LIBQ_BUILTIN_MSG); \
  template <detail::builtin_arithmetic A, num_like B>               \
  void operator op(A, B const&) = delete (LIBQ_BUILTIN_MSG);
#define LIBQ_NO_BUILTIN_ASSIGN(op)                    \
  template <detail::builtin_arithmetic A, num_like B> \
  void operator op(A&, B const&) = delete (LIBQ_BUILTIN_MSG);

  LIBQ_NO_BUILTIN(&)
  LIBQ_NO_BUILTIN(|)
  LIBQ_NO_BUILTIN(^)
  LIBQ_NO_BUILTIN(<<)
  LIBQ_NO_BUILTIN(>>)
  LIBQ_NO_BUILTIN_ASSIGN(+=)
  LIBQ_NO_BUILTIN_ASSIGN(-=)
  LIBQ_NO_BUILTIN_ASSIGN(*=)
  LIBQ_NO_BUILTIN_ASSIGN(/=)
  LIBQ_NO_BUILTIN_ASSIGN(%=)
  LIBQ_NO_BUILTIN_ASSIGN(&=)
  LIBQ_NO_BUILTIN_ASSIGN(|=)
  LIBQ_NO_BUILTIN_ASSIGN(^=)
  LIBQ_NO_BUILTIN_ASSIGN(<<=)
  LIBQ_NO_BUILTIN_ASSIGN(>>=)
  template <num_like B>
  void operator~(const B&) = delete (LIBQ_BUILTIN_MSG);
#undef LIBQ_NO_BUILTIN
#undef LIBQ_NO_BUILTIN_ASSIGN
#undef LIBQ_BUILTIN_MSG

  // A num with a rational would become rational arithmetic, without a grid, through the implicit operator rational().
  // Deleted, with the spelling that keeps the grid.
#define LIBQ_NO_RATIONAL(op)                                         \
  template <num_like B, std::same_as<detail::rational> Q>            \
  void operator op(B const&, Q const&) = delete (LIBQ_WHY_rational); \
  template <std::same_as<detail::rational> Q, num_like B>            \
  void operator op(Q const&, B const&) = delete (LIBQ_WHY_rational);

  LIBQ_NO_RATIONAL(+)
  LIBQ_NO_RATIONAL(-)
  LIBQ_NO_RATIONAL(*)
  LIBQ_NO_RATIONAL(/)
  LIBQ_NO_RATIONAL(%)
#undef LIBQ_NO_RATIONAL

} // namespace q

// std::common_type is the hull of the grids, so nums on different grids work in generic code.
template <q::key K1, q::key K2>
  requires(q::detail::num_key<K1> && q::detail::num_key<K2>)
struct std::common_type<q::id<K1>, q::id<K2>> : q::detail::common_num<q::id<K1>, q::id<K2>> {};

#endif // LIBQ_ID_ARITHMETIC_HPP
