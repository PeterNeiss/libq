// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Geometric algebra on units.
// Basis vectors are units of your own (basis_vector, in units/core.hpp):
// you state each one's square, +1, -1 or 0, and two different ones anticommute.
// A product of quantities is then again a quantity, its sign worked out: (3 e₂)(4 e₁) = -12 e₁ e₂.
// This header adds the sums of different blades, multivectors, and the operations of the algebra on them:
//   - a + b, a - b, -a, a * b (the geometric product), a / b;
//   - wedge, left_contraction, right_contraction, scalar_product;
//   - reverse, involute, conjugate, grade<K>, part(x, u);
//   - dual(x, I), complement(x, I), regressive(a, b, I);
//   - squared_norm(x), inverse(x);
//   - sandwich(V, x), rotate(R, x): a versor acting on x, x's grades kept.
// Complex numbers are the even part of G(2,0), quaternions the even part of G(3,0).
// Each part of a multivector keeps its own num, so every part's range is proved; the arithmetic is exact.
#ifndef LIBQ_UNITS_GEOALG_HPP
#define LIBQ_UNITS_GEOALG_HPP

#include <q/id/detail/config.hpp>

#include <q/units/core.hpp>

#include <array>
#include <cstddef>
#include <expected>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>

namespace q
{

  namespace detail
  {
    template <class T>
    inline constexpr bool is_multivector_v = false;
    template <class... P>
    inline constexpr bool is_multivector_v<multivector<P...>> = true;
  } // namespace detail

  // An element of the algebra: a num (a scalar), a quantity (with or without a blade), or a multivector.
  template <class T>
  concept multivector_like = num_like<T> || quantity_like<T> || detail::is_multivector_v<std::remove_cvref_t<T>>;

  namespace detail
  {
    // A part as a multivector holds it: a dimensionless quantity that is a plain number (no blade, no kind) is its num.
    template <class P>
    constexpr auto as_part(const P& p)
    {
      if constexpr (quantity_like<P>)
      {
        if constexpr (number_like_v<P::reference>)
          return static_cast<number_t<P::reference, typename P::rep>>(p);
        else
          return p;
      }
      else
        return p;
    }

    // x's parts, as a tuple: one for a num or a quantity, none for the zero.
    template <class X>
    constexpr auto parts_of(const X& x)
    {
      if constexpr (std::same_as<X, multivector<>>)
        return std::tuple<>{};
      else if constexpr (is_multivector_v<X>)
        return x.parts();
      else
        return std::tuple{as_part(x)};
    }
    template <class X>
    using parts_t = decltype(parts_of(std::declval<const X&>()));

    // The dimension of a part: the unit's for a quantity, one for a num.
    template <class P>
    consteval dimension part_dim()
    {
      return dimension_of<number_traits<P>::unit>();
    }
    template <class Tuple>
    consteval auto dims_of()
    {
      return []<std::size_t... I>(std::index_sequence<I...>)
      {
        return std::array<dimension, sizeof...(I)>{part_dim<std::tuple_element_t<I, Tuple>>()...};
      }(std::make_index_sequence<std::tuple_size_v<Tuple>>{});
    }

    // The order of parts: by grade, then by the names of the basis vectors, then by monomial (monomial_less).
    consteval bool blade_less(const dimension& a, const dimension& b)
    {
      const blade x = blade_of(a), y = blade_of(b);
      if (x.size() != y.size())
        return x.size() < y.size();
      const auto name = [](const base_dimension_def* v) { return v->Name; };
      if (std::ranges::lexicographical_compare(x, y, std::ranges::less{}, name, name))
        return true;
      if (std::ranges::lexicographical_compare(y, x, std::ranges::less{}, name, name))
        return false;
      return monomial_less(a, b);
    }
    consteval bool blade_equal(const dimension& a, const dimension& b)
    {
      return !blade_less(a, b) && !blade_less(b, a);
    }

    // Parts in order, of distinct blades and one dimension but for the blades.
    template <class... P>
    consteval bool canonical_parts()
    {
      const std::array<dimension, sizeof...(P)> d{part_dim<P>()...};
      for (std::size_t i = 1; i < d.size(); ++i)
        if (!same_outside_blade(d[0], d[i]) || !blade_less(d[i - 1], d[i]))
          return false;
      return true;
    }
    template <class P>
    consteval bool is_part()
    {
      if constexpr (quantity_like<P>)
        return !number_like_v<P::reference>;
      else
        return num_like<P>;
    }

    // A part whose type holds only the value 0: terms that cancel, a product with 0.
    template <class P>
    inline constexpr bool zero_part_v = std::same_as<P, multivector<>>;
    template <class P>
      requires(num_like<P> || quantity_like<P>)
    inline constexpr bool zero_part_v<P> = []
    {
      using N = typename number_traits<P>::number;
      return lower_of<N> == 0 && upper_of<N> == 0;
    }();

    // 0, 1 or more parts (in order, distinct blades) as they are: the zero, the part itself, or a multivector.
    template <class... P>
    constexpr auto collapse(const P&... p)
    {
      if constexpr (sizeof...(P) == 0)
        return multivector<>{};
      else if constexpr (sizeof...(P) == 1)
        return (p, ...);
      else
        return multivector<P...>{p...};
    }

    // The same without the parts that can only be 0: the result of a sum or a product.
    template <class... P>
    constexpr auto collapse_nonzero(const P&... p)
    {
      if constexpr (!(zero_part_v<P> || ...))
        return collapse(p...);
      else
      {
        static constexpr auto kept = []
        {
          std::array<std::size_t, sizeof...(P)> at{};
          std::size_t                           n{0}, i{0};
          ((zero_part_v<P> ? void(++i) : void(at[n++] = i++)), ...);
          return std::pair{at, n};
        }();
        const auto all{std::tie(p...)};
        return [&]<std::size_t... K>(std::index_sequence<K...>)
        {
          return collapse(std::get<kept.first[K]>(all)...);
        }(std::make_index_sequence<kept.second>{});
      }
    }

    // Where each blade of a sum comes from: from A, from B, or from both (InA, InB),
    // at index A in A's parts and B in B's.
    struct merge_item
    {
      bool        InA{false};
      std::size_t A{0};
      bool        InB{false};
      std::size_t B{0};
    };
    template <std::size_t N>
    struct merge_plan
    {
      std::array<merge_item, N> Items{};
      std::size_t               Size{0};
    };
    template <class PA, class PB>
    consteval auto make_merge_plan()
    {
      constexpr auto                    da{dims_of<PA>()};
      constexpr auto                    db{dims_of<PB>()};
      merge_plan<da.size() + db.size()> p;
      std::size_t                       i{0}, j{0};
      while (i < da.size() || j < db.size())
      {
        if (j == db.size() || (i < da.size() && blade_less(da[i], db[j])))
          p.Items[p.Size++] = {.InA = true, .A = i++};
        else if (i == da.size() || blade_less(db[j], da[i]))
          p.Items[p.Size++] = {.InB = true, .B = j++};
        else
          p.Items[p.Size++] = {.InA = true, .A = i++, .InB = true, .B = j++};
      }
      return p;
    }

    // Whether a and b add: one dimension but for the blades, and each pair of parts of one blade adds.
    template <class A, class B>
    consteval bool mergeable()
    {
      using PA = parts_t<A>;
      using PB = parts_t<B>;
      constexpr auto da{dims_of<PA>()};
      constexpr auto db{dims_of<PB>()};
      if constexpr (da.size() > 0 && db.size() > 0)
      {
        if (!same_outside_blade(da[0], db[0]))
          return false;
        static constexpr auto plan = make_merge_plan<PA, PB>();
        return []<std::size_t... K>(std::index_sequence<K...>)
        {
          return (
            []
            {
              constexpr merge_item it{plan.Items[K]};
              if constexpr (it.InA && it.InB)
                return requires(const std::tuple_element_t<it.A, PA>& x, const std::tuple_element_t<it.B, PB>& y)
                       {
                         x + y;
                       };
              else
                return true;
            }()
            && ...);
        }(std::make_index_sequence<plan.Size>{});
      }
      else
        return true;
    }

    // a + b: the parts of one blade added in their common unit.
    template <class A, class B>
    constexpr auto mv_add(const A& a, const B& b)
    {
      using PA = parts_t<A>;
      using PB = parts_t<B>;
      static constexpr auto plan = make_merge_plan<PA, PB>();
      const PA              pa   = parts_of(a);
      const PB              pb   = parts_of(b);
      return [&]<std::size_t... K>(std::index_sequence<K...>)
      {
        return collapse_nonzero(
          [&]
          {
            constexpr merge_item it{plan.Items[K]};
            if constexpr (it.InA && it.InB)
              return as_part(std::get<it.A>(pa) + std::get<it.B>(pb));
            else if constexpr (it.InA)
              return std::get<it.A>(pa);
            else
              return std::get<it.B>(pb);
          }()...);
      }(std::make_index_sequence<plan.Size>{});
    }

    // The sum of any number of elements, from the zero up.
    template <class T>
    constexpr auto mv_sum(const T& t)
    {
      return t;
    }
    template <class T, class U, class... R>
    constexpr auto mv_sum(const T& t, const U& u, const R&... r)
    {
      // Parts already in order, of distinct blades (as each_part gives when f keeps each part's blade):
      // the multivector of them, formed once.
      if constexpr (std::same_as<T, multivector<>> && (is_part<U>() && ... && is_part<R>()))
        if constexpr (canonical_parts<U, R...>())
          return collapse_nonzero(u, r...);
        else
          return mv_sum(mv_add(t, u), r...);
      else
        return mv_sum(mv_add(t, u), r...);
    }

    // f applied to each part, the results summed (f may drop a part as zero or move it to another blade).
    template <class X, class F>
    constexpr auto each_part(const X& x, F f)
    {
      return std::apply([&](const auto&... p) { return mv_sum(multivector<>{}, f(p)...); }, parts_of(x));
    }

    template <class X>
    constexpr auto mv_negate(const X& x)
    {
      return each_part(x, [](const auto& p) { return as_part(-p); });
    }

    // The bilinear products: each keeps the pairs of basis blades its rule names, as their geometric product
    // (for an orthogonal basis, A⌋B is AB when A ⊆ B, and A∧B is AB when they share no basis vector).
    enum class product_rule : unsigned char { geometric, wedge, left_contraction, right_contraction, scalar };

    consteval bool keeps(product_rule r, const dimension& a, const dimension& b)
    {
      const blade x = blade_of(a), y = blade_of(b);
      if (blade_sign(x, y) == 0) // a null vector meets itself: the product is 0
        return false;
      blade z = x;
      blade_mul(z, y);
      switch (r)
      {
      case product_rule::geometric:
        return true;
      case product_rule::wedge:
        return z.size() == x.size() + y.size();
      case product_rule::left_contraction:
        return z.size() + x.size() == y.size();
      case product_rule::right_contraction:
        return z.size() + y.size() == x.size();
      case product_rule::scalar:
        return z.empty();
      }
      return false;
    }

    // The product of parts i and j of two multivectors, as a part (multivector<> when it vanishes).
    template <std::size_t I, std::size_t J, class PA, class PB>
    constexpr auto part_product(const PA& pa, const PB& pb)
    {
      return as_part(std::get<I>(pa) * std::get<J>(pb));
    }
    template <class PA, class PB, std::size_t K>
    using part_product_t = decltype(part_product<K / std::tuple_size_v<PB>, K % std::tuple_size_v<PB>>(
      std::declval<const PA&>(), std::declval<const PB&>()));

    // Parts of one blade added left to right, each sum a part: ((p1 + p2) + p3)…
    template <class Acc>
    constexpr auto add_parts(const Acc& acc)
    {
      return acc;
    }
    template <class Acc, class X, class... R>
    constexpr auto add_parts(const Acc& acc, const X& x, const R&... r)
    {
      return add_parts(as_part(acc + x), r...);
    }

    // A bilinear product's plan: the products it keeps (pair K = i·NB + j) grouped by their blade,
    // the groups in blade order and each in pair order; group g is Order[Start[g]] .. Order[Start[g + 1] - 1].
    template <std::size_t N>
    struct product_plan
    {
      std::array<std::size_t, N>     Order{};
      std::array<std::size_t, N + 1> Start{};
      std::size_t                    Groups{0};
    };
    template <product_rule Rule, class PA, class PB>
    consteval auto make_product_plan()
    {
      constexpr std::size_t NA{std::tuple_size_v<PA>}, NB{std::tuple_size_v<PB>}, N{NA * NB};
      constexpr auto        da{dims_of<PA>()};
      constexpr auto        db{dims_of<PB>()};
      std::array<bool, N>      kept{};
      std::array<dimension, N> dim{};
      [&]<std::size_t... K>(std::index_sequence<K...>)
      {
        (
          [&]
          {
            if constexpr (keeps(Rule, da[K / NB], db[K % NB]))
              if constexpr (using T = part_product_t<PA, PB, K>; !std::same_as<T, multivector<>>)
              {
                kept[K] = true;
                dim[K]  = part_dim<T>();
              }
          }(),
          ...);
      }(std::make_index_sequence<N>{});
      product_plan<N>     p;
      std::size_t         n{0};
      std::array<bool, N> placed{};
      for (;;)
      {
        std::size_t least{N}; // the least blade not placed yet
        for (std::size_t k = 0; k < N; ++k)
          if (kept[k] && !placed[k] && (least == N || blade_less(dim[k], dim[least])))
            least = k;
        if (least == N)
          break;
        p.Start[p.Groups++] = n;
        for (std::size_t k = least; k < N; ++k)
          if (kept[k] && !placed[k] && blade_equal(dim[k], dim[least]))
          {
            p.Order[n++] = k;
            placed[k]    = true;
          }
      }
      p.Start[p.Groups] = n;
      return p;
    }

    // The products' sum by the plan: each blade's products added once, the multivector formed once.
    // (Summing them one after another formed a multivector type, a merge plan and a collapse per product.)
    template <product_rule Rule, class A, class B>
    constexpr auto mv_product(const A& a, const B& b)
    {
      using PA = parts_t<A>;
      using PB = parts_t<B>;
      constexpr std::size_t NB{std::tuple_size_v<PB>};
      static constexpr auto da = dims_of<PA>();
      static constexpr auto db = dims_of<PB>();
      static_assert(Rule == product_rule::geometric
                      || (std::ranges::none_of(da, has_inner) && std::ranges::none_of(db, has_inner)),
                    "units: the wedge, the contractions and the scalar product take geometric basis vectors - "
                    "inner ones multiply by their dot product (*)");
      static constexpr auto plan = make_product_plan<Rule, PA, PB>();
      const PA              pa   = parts_of(a);
      const PB              pb   = parts_of(b);
      const auto            group = [&]<std::size_t G>(std::integral_constant<std::size_t, G>)
      {
        constexpr std::size_t s{plan.Start[G]};
        return [&]<std::size_t... E>(std::index_sequence<E...>)
        {
          return add_parts(part_product<plan.Order[s + E] / NB, plan.Order[s + E] % NB>(pa, pb)...);
        }(std::make_index_sequence<plan.Start[G + 1] - s>{});
      };
      return [&]<std::size_t... G>(std::index_sequence<G...>)
      {
        return collapse_nonzero(group(std::integral_constant<std::size_t, G>{})...);
      }(std::make_index_sequence<plan.Groups>{});
    }

    // v as an expected (a quotient is one already when it can fail).
    template <class V>
    constexpr auto as_expected(V&& v)
    {
      if constexpr (is_expected_v<std::remove_cvref_t<V>>)
        return std::forward<V>(v);
      else
        return std::expected<std::remove_cvref_t<V>, error>{std::forward<V>(v)};
    }

    // The first error among a tuple of expecteds, error{} when each holds a value.
    template <class... E>
    constexpr error first_error(const std::tuple<E...>& t)
    {
      error e{};
      std::apply([&](const E&... x) { (void)((x || (e = x.error(), false)) && ...); }, t);
      return e;
    }

    // A part that is 0.
    template <class P>
    constexpr bool part_is_zero(const P& p)
    {
      if constexpr (quantity_like<P>)
        return q::detail::value_of(p) == 0_q;
      else
        return p == 0_q;
    }

    // v, a result of dividing by the part s: an expected when s's grid holds 0, with that error where s is 0.
    template <class S, class V>
    constexpr auto unless_zero(const S& s, const V& v)
    {
      using N = typename number_traits<S>::number;
      if constexpr (lower_of<N> <= 0 && upper_of<N> >= 0)
        return part_is_zero(s) ? std::expected<V, error>{std::unexpect, error::division_by_zero}
                               : std::expected<V, error>{v};
      else
        return v;
    }

    // x / s for one part s (a number, or a quantity of any blade): each part divided.
    // When a quotient can fail (s's grid holds 0), the result is an expected, with the first part's error.
    template <class X, class S>
    constexpr auto divide_parts(const X& x, const S& s)
    {
      using P = parts_t<X>;
      return [&]<std::size_t... K>(std::index_sequence<K...>)
      {
        const P p = parts_of(x);
        if constexpr (sizeof...(K) == 0) // 0 / s
          return unless_zero(s, x);
        else if constexpr ((is_expected_v<decltype(std::get<K>(p) / s)> || ...))
        {
          const auto q{std::tuple{as_expected(std::get<K>(p) / s)...}};
          using R = decltype(mv_sum(multivector<>{}, as_part(*std::get<K>(q))...));
          if (const error e{first_error(q)}; e != error{})
            return std::expected<R, error>{std::unexpect, e};
          return std::expected<R, error>{mv_sum(multivector<>{}, as_part(*std::get<K>(q))...)};
        }
        else
          return mv_sum(multivector<>{}, as_part(std::get<K>(p) / s)...);
      }(std::make_index_sequence<std::tuple_size_v<P>>{});
    }

    template <class X>
    inline constexpr bool is_zero_multivector_v = std::same_as<std::remove_cvref_t<X>, multivector<>>;

    template <class A, class B>
    constexpr bool mv_equal(const A& a, const B& b)
    {
      using PA = parts_t<A>;
      using PB = parts_t<B>;
      static constexpr auto plan = make_merge_plan<PA, PB>();
      const PA              pa   = parts_of(a);
      const PB              pb   = parts_of(b);
      return [&]<std::size_t... K>(std::index_sequence<K...>)
      {
        return (
          [&]
          {
            constexpr merge_item it{plan.Items[K]};
            if constexpr (it.InA && it.InB)
              return std::get<it.A>(pa) == std::get<it.B>(pb);
            else if constexpr (it.InA)
              return part_is_zero(std::get<it.A>(pa));
            else
              return part_is_zero(std::get<it.B>(pb));
          }()
          && ...);
      }(std::make_index_sequence<plan.Size>{});
    }

    // The involutions: a sign per grade.
    template <int (*Sign)(int), class X>
    constexpr auto graded_sign(const X& x)
    {
      return each_part(
        x,
        []<class P>(const P& p)
        {
          if constexpr (Sign(grade_of(part_dim<P>())) > 0)
            return p;
          else
            return as_part(-p);
        });
    }

    // The adjoint α whose product with x is a scalar for every value of x's type, if there is one:
    // for each pair of parts i < j, the cross terms B_i·α(B_j) and B_j·α(B_i) must cancel.
    // The reverse first, then the Clifford conjugate (which also covers G(1,0) and the dual numbers).
    enum class adjoint_kind : unsigned char { none, reverse, conjugate };
    template <class X>
    consteval adjoint_kind adjoint_of()
    {
      constexpr auto d{dims_of<parts_t<X>>()};
      const auto cancels = [&](int (*sign)(int))
      {
        for (std::size_t i = 0; i < d.size(); ++i)
          for (std::size_t j = i + 1; j < d.size(); ++j)
          {
            const blade x = blade_of(d[i]), y = blade_of(d[j]);
            const int   p{blade_sign(x, y)}, q{blade_sign(y, x)};
            if (p * sign(static_cast<int>(y.size())) + q * sign(static_cast<int>(x.size())) != 0)
              return false;
          }
        return true;
      };
      if (cancels(reverse_sign))
        return adjoint_kind::reverse;
      if (cancels(conjugate_sign))
        return adjoint_kind::conjugate;
      return adjoint_kind::none;
    }
    template <adjoint_kind K, class X>
    constexpr auto adjoint(const X& x)
    {
      if constexpr (K == adjoint_kind::reverse)
        return graded_sign<reverse_sign>(x);
      else
        return graded_sign<conjugate_sign>(x);
    }
    // Number N on the grid of its values between lo and hi: the ends move inward onto N's lattice.
    template <num_like N, grid_number Lo, grid_number Hi>
    constexpr auto narrowed(const N& n)
    {
      constexpr grid g = []
      {
        grid r{grid_of<N>};
        if (r.Notch == 0)
        {
          r.Lower = Lo;
          r.Upper = Hi;
        }
        else
        {
          const grid_number base{r.Lower};
          r.Lower = base + grid_round<q::detail::round_mode::ceil>((Lo - base) / r.Notch) * r.Notch;
          r.Upper = base + grid_round<q::detail::round_mode::floor>((Hi - base) / r.Notch) * r.Notch;
        }
        return r;
      }();
      return id<key{g, policy_of<N>}>(n, unsafe);
    }
    // p·p for one part p, on the range of a square: of [min², max²] times the sign of its blade's square.
    // (The product of two operands of p's type also takes the values between -max² and min².)
    template <class P>
    constexpr auto part_square(const P& p)
    {
      const auto s{as_part(p * p)};
      using S = std::remove_cvref_t<decltype(s)>;
      if constexpr (zero_part_v<S>)
        return s;
      else
      {
        using N = typename number_traits<P>::number;
        using M = typename number_traits<S>::number;
        constexpr grid_number a{abs(lower_of<N>)}, b{abs(upper_of<N>)}, most{a < b ? b : a};
        constexpr grid_number least{lower_of<N> <= 0 && upper_of<N> >= 0 ? grid_number{0} : a < b ? a : b};
        // M's magnitude over most²: the scale of p's unit.
        constexpr grid_number m{abs(lower_of<M>)}, n{abs(upper_of<M>)}, scale{(m < n ? n : m) / (most * most)};
        constexpr grid_number lo{least * least * scale}, hi{most * most * scale};
        constexpr bool        minus{blade_square(part_dim<P>()) < 0};
        const auto n2{narrowed<M, minus ? -hi : lo, minus ? -lo : hi>(number_of_part(s))};
        return part_of_number<typename number_traits<S>::template with<std::remove_const_t<decltype(n2)>>>(n2);
      }
    }
    // Σ partᵢ·α(partᵢ): the scalar x·α(x) when the cross terms cancel.
    template <adjoint_kind K, class X>
    constexpr auto adjoint_norm(const X& x)
    {
      return each_part(
        x,
        []<class P>(const P& p)
        {
          constexpr int k{grade_of(part_dim<P>())};
          if constexpr ((K == adjoint_kind::reverse ? reverse_sign(k) : conjugate_sign(k)) > 0)
            return part_square(p);
          else
            return mv_negate(part_square(p));
        });
    }
    template <class X>
    concept invertible = multivector_like<X> && (adjoint_of<std::remove_cvref_t<X>>() != adjoint_kind::none)
                      && !is_zero_multivector_v<decltype(adjoint_norm<adjoint_of<std::remove_cvref_t<X>>()>(
                           std::declval<const std::remove_cvref_t<X>&>()))>;

    // The canonical blade of d as a unit: its basis vectors in name order, magnitude 1.
    consteval unit_value canonical_blade_unit(const dimension& d)
    {
      unit_value u{};
      for (const base_dimension_def* v : blade_of(d))
        unit_add(u, unit_atom{v->Vector, 0, 1});
      return u;
    }
    // The polynomial variables of d, as a dimension: x² of m x² e₁.
    consteval dimension polynomial_part(const dimension& d)
    {
      exponents u;
      for (const monomial_factor& f : monomial_of(d))
        u.add(f.Var, f.Exp);
      return u.intern();
    }
    // d's blade outside the blade of I (I ∖ A), with A's polynomial variables.
    consteval dimension blade_rest(const dimension& i, const dimension& a)
    {
      return dimension_of(canonical_blade_unit(i)) / dimension_of(canonical_blade_unit(a)) * polynomial_part(a);
    }
    consteval bool blade_within(const dimension& a, const dimension& i)
    {
      blade x = blade_of(a);
      blade_mul(x, blade_of(i));
      return x.size() + blade_of(a).size() == blade_of(i).size();
    }
    // The index in PX of the part whose blade T has, if there is one.
    template <class T, class PX>
    consteval std::optional<std::size_t> source_of()
    {
      constexpr auto dx{dims_of<PX>()};
      for (std::size_t j = 0; j < dx.size(); ++j)
        if (blade_equal(part_dim<T>(), dx[j]))
          return j;
      return std::nullopt;
    }
    // Whether part T is made from its source in PX (or from 0), with policies.
    template <class T, class PX, class... Pol>
    consteval bool part_from()
    {
      constexpr std::optional<std::size_t> from{source_of<T, PX>()};
      if constexpr (from)
        return std::constructible_from<T, const std::tuple_element_t<*from, PX>&, const Pol&...>;
      else
        return std::constructible_from<typename number_traits<T>::number, decltype(0_q), const Pol&...>;
    }
    // Each blade of PX is one of PM's, of the same dimension.
    template <class PM, class PX>
    consteval bool blades_among()
    {
      for (const dimension& d : dims_of<PX>())
      {
        bool found{false};
        for (const dimension& m : dims_of<PM>())
          found = found || (blade_equal(d, m) && same_outside_blade(d, m));
        if (!found)
          return false;
      }
      return true;
    }
    template <class T, class PX>
    consteval bool part_from_implicitly()
    {
      constexpr std::optional<std::size_t> from{source_of<T, PX>()};
      if constexpr (from)
        return std::convertible_to<const std::tuple_element_t<*from, PX>&, T>;
      else
        return std::convertible_to<decltype(0_q), typename number_traits<T>::number>;
    }

    // The blade atoms and polynomial variables of a unit, unscaled: e₁ e₂ of m e₁ e₂, x² of m x².
    consteval unit_value blade_atoms(const unit_value& u)
    {
      unit_value b{};
      for (std::int8_t i = 0; i < u.size(); ++i)
        if (is_basis_atom(u.Atoms[i]))
          unit_add(b, u.Atoms[i]);
      return b;
    }
    // Part p in unit U times p's blade: 2 km e₁ in m is 2000 m e₁.
    template <unit_value U, class P>
    constexpr auto part_in(const P& p)
    {
      if constexpr (quantity_like<P>)
        return p.template in<unit_mul(U, blade_atoms(P::reference.unit()), 1)>();
      else
        return as_quantity(p).template in<U>();
    }
    template <unit_value U, class P>
    concept part_in_unit = requires(const P& p) { part_in<U>(p); };

    // u without its blade atoms and polynomial variables (its scale kept), and the sign and size
    // of the blade's spelling: u = factor · physical_atoms(u) · canonical blade · polynomial variables.
    consteval unit_value physical_atoms(const unit_value& u)
    {
      unit_value r{};
      r.Scale = u.Scale;
      for (std::int8_t i = 0; i < u.size(); ++i)
        if (!is_basis_atom(u.Atoms[i]))
          unit_add(r, u.Atoms[i]);
      return r;
    }
    consteval grid_number blade_factor(const unit_value& u)
    {
      return (magnitude_of(u) / magnitude_of(physical_atoms(u))).Ratio;
    }
    template <class P>
    constexpr const auto& number_of_part(const P& p)
    {
      if constexpr (quantity_like<P>)
        return q::detail::value_of(p);
      else
        return p;
    }
    // p's coefficient times F on B (a canonical blade and polynomial variables),
    // in p's unit without its blade and variables. No division, so a blade with a null vector moves too.
    template <dimension B, grid_number F, class P>
    constexpr auto move_to_blade(const P& p)
    {
      static constexpr unit_value u = number_traits<P>::unit;
      constexpr unit_value        r = []
      {
        unit_value t{physical_atoms(u)};
        for (const base_dimension_def* v : blade_of(B))
          unit_add(t, unit_atom{v->Vector, 0, 1});
        for (const monomial_factor& f : monomial_of(B))
          unit_add(t, unit_atom{f.Var->Vector, 0, static_cast<std::int8_t>(f.Exp)});
        return t;
      }();
      constexpr grid_number f{blade_factor(u) * F};
      return as_part(make_quantity<reference_of(r)>(number_of_part(p) * detail::point_v<f>));
    }

    // A pseudoscalar argument: a unit of a blade only.
    template <unit_value I>
    concept pseudoscalar =
      has_blade(dimension_of(I)) && same_outside_blade(dimension_of(I), dim_one) && geometric_only(dimension_of(I));
  } // namespace detail

  // multivector<Parts...>: a sum of parts of different blades, nums (the scalar part, when it is a plain number)
  // and quantities, in canonical order (by grade, then by the names of the basis vectors), all of one dimension but
  // for their blades. A result with one part is that part, one with none is the zero, multivector<>.
  template <class... Parts>
  class multivector
  {
    static_assert(sizeof...(Parts) >= 2,
                  "units: a multivector has two parts or more - one part is the quantity itself");
    static_assert(
      (detail::is_part<Parts>() && ...),
      "units: a multivector's parts are nums and quantities (a plain dimensionless number is a num)");
    static_assert(
      detail::canonical_parts<Parts...>(),
      "units: a multivector's parts have distinct blades, by grade then by name, and one dimension but for "
      "their blades");

    std::tuple<Parts...> P{};

    template <class X, class... Pol>
    static constexpr std::tuple<Parts...> embed(const X& x, const Pol&... pol)
    {
      using PX = detail::parts_t<X>;
      const PX px = detail::parts_of(x);
      return [&]<std::size_t... K>(std::index_sequence<K...>)
      {
        return std::tuple<Parts...>{
          [&]
          {
            using T = Parts...[K];
            constexpr std::optional<std::size_t> from{detail::source_of<T, PX>()};
            if constexpr (from)
              return T(std::get<*from>(px), pol...);
            else
              return detail::part_of_number<T>(0_q, pol...);
          }()...};
      }(std::make_index_sequence<sizeof...(Parts)>{});
    }

    // Each of X's blades is one of these (of the same dimension), and each part is made
    // from X's part of its blade, or from 0.
    template <class X, class... Pol>
    static consteval bool embeds()
    {
      using PX = detail::parts_t<X>;
      return detail::blades_among<parts_type, PX>() && (detail::part_from<Parts, PX, Pol...>() && ...);
    }
    template <class X>
    static consteval bool embeds_implicitly()
    {
      return (detail::part_from_implicitly<Parts, detail::parts_t<X>>() && ...);
    }

  public:
    using parts_type = std::tuple<Parts...>;

    constexpr multivector() = default;

    // From its parts, in order: multivector<id<"[0..9]">, id<"[0..9] [i]">>{3, 4_q * i}. A blade's part is a quantity.
    template <class... A>
      requires(sizeof...(A) == sizeof...(Parts) && (std::constructible_from<Parts, A> && ...))
    constexpr explicit(!(std::convertible_to<A, Parts> && ...)) multivector(A&&... a)
      : P{Parts(std::forward<A>(a))...} {}
    template <class... A>
      requires(sizeof...(A) == sizeof...(Parts)) && (detail::bare_number_for<Parts, A> || ...)
    multivector(A&&...) = delete ("units: a blade's part is a quantity - write {3, 4_q * i}, not {3, 4}");

    // From any element whose blades are among these; the parts it lacks are 0.
    // Implicit when each part converts implicitly.
    template <multivector_like X>
      requires(!std::same_as<std::remove_cvref_t<X>, multivector>) && (embeds<X>())
    constexpr explicit(!embeds_implicitly<X>()) multivector(const X& x) : P{embed(x)} {}

    // The same with a one-shot policy for each part's store: {x, clamp}.
    template <multivector_like X, q::detail::one_shot_policy Pol>
      requires(embeds<X, Pol>())
    constexpr multivector(const X& x, const Pol& pol) : P{embed(x, pol)} {}

    [[nodiscard]] constexpr const parts_type& parts() const noexcept { return P; }

    // Each part in unit U (a unit without blades), its blade kept, exactly: (V / Z).in(si::ampere).
    template <q::unit_key U>
      requires(!detail::has_basis(dimension_of(unit_t<U>::value)))
              && (detail::part_in_unit<unit_t<U>::value, Parts> && ...)
    [[nodiscard]] constexpr auto in(unit_t<U>) const
    {
      return std::apply([](const auto&... p) { return detail::collapse(detail::part_in<unit_t<U>::value>(p)...); },
                        P);
    }

    [[nodiscard]] constexpr auto operator+() const { return *this; }
    [[nodiscard]] constexpr auto operator-() const { return detail::mv_negate(*this); }
  };

  namespace detail
  {
    // The operands of a multivector operation: elements, at least one of them a multivector
    // (sums and products of plain parts are the units' own).
    template <class A, class B>
    concept mv_operands = multivector_like<A> && multivector_like<B>
                       && (is_multivector_v<std::remove_cvref_t<A>> || is_multivector_v<std::remove_cvref_t<B>>);
    template <class A, class B>
    concept mv_addable = mergeable<std::remove_cvref_t<A>, std::remove_cvref_t<B>>();
    // Subsumes the deleted overloads of units/core.hpp.
    template <class Q>
    concept geoalg_included = true;

    // A multivector carries a number in each part (id/detail/introspection.hpp).
    template <class... P>
    struct carrier<multivector<P...>>
    {
      static constexpr int math_rank = is_multivector_v<multivector<P...>> ? 3 : 0;
      static constexpr auto map(const multivector<P...>& v, auto f)
      {
        return std::apply([&](const auto&... p) { return collapse(map_numbers(p, f)...); }, v.parts());
      }
      template <policy_flag F>
      struct twin
      {
        using type = multivector<typename store_twin<P, F>::type...>;
        template <class V>
        static constexpr auto back(const V& v)
        {
          if constexpr (is_expected_v<V>)
            return v.transform([](const auto& x) { return back(x); });
          else
            return [&]<std::size_t... I>(std::index_sequence<I...>)
            {
              return collapse(store_twin<P, F>::back(std::get<I>(v.parts()))...);
            }(std::make_index_sequence<sizeof...(P)>{});
        }
      };
    };
  } // namespace detail

  // value_cast<M>(x): x stored into the multivector type M, each part as value_cast stores a quantity, a missing one
  // as 0. M where every store is proven, else a std::expected of it, with the error of the first part that fails.
  // A flag may follow, for each part's store: value_cast<M>(x, clamp).
  namespace detail
  {
    // Whether the part T can be stored from its source in PX (or from 0).
    template <class T, class PX, class... Pol>
    consteval bool part_castable()
    {
      using Q = as_quantity_t<T>;
      constexpr std::optional<std::size_t> from{source_of<T, PX>()};
      if constexpr (from)
        return requires(const std::tuple_element_t<*from, PX>& p, const Pol&... pol) {
          value_cast<Q>(as_quantity(p), pol...);
        };
      else
        return requires(const Pol&... pol) { Q::rep::try_make(0_q, pol...); };
    }
    template <class M, class PX, class... Pol>
    inline constexpr bool parts_castable_v = false;
    template <class... T, class PX, class... Pol>
    inline constexpr bool parts_castable_v<multivector<T...>, PX, Pol...> = (part_castable<T, PX, Pol...>() && ...);

    // The part T as a quantity, or an expected one.
    template <class T, class PX, class... Pol>
    constexpr auto cast_part(const PX& px, const Pol&... pol)
    {
      using Q = as_quantity_t<T>;
      constexpr std::optional<std::size_t> from{source_of<T, PX>()};
      if constexpr (from)
        return value_cast<Q>(as_quantity(std::get<*from>(px)), pol...);
      else
        return cast_number<Q, typename Q::rep>(0_q, pol...);
    }

    // The declared types: multivector<> has no part to store into.
    template <class M>
    concept declared_multivector = is_multivector_v<M> && !std::same_as<M, multivector<>>;
  } // namespace detail
  template <detail::declared_multivector M, multivector_like X, class... Pol>
    requires detail::optional_flags<Pol...> && (detail::blades_among<typename M::parts_type, detail::parts_t<X>>())
          && detail::parts_castable_v<M, detail::parts_t<X>, Pol...>
  [[nodiscard]] constexpr auto value_cast(const X& x, const Pol&... pol)
  {
    using PM = typename M::parts_type;
    const detail::parts_t<X> px = detail::parts_of(x);
    return [&]<std::size_t... K>(std::index_sequence<K...>)
    {
      const auto part = []<class T>(std::type_identity<T>, const auto& v) -> T
      {
        if constexpr (quantity_like<T>)
          return v;
        else
          return q::detail::value_of(v);
      };
      const std::tuple r{detail::cast_part<std::tuple_element_t<K, PM>>(px, pol...)...};
      if constexpr ((detail::is_expected_v<decltype(std::get<K>(r))> || ...))
      {
        const std::tuple e{detail::as_expected(std::get<K>(r))...};
        if (const error first{detail::first_error(e)}; first != error{})
          return std::expected<M, error>{std::unexpect, first};
        return std::expected<M, error>{M(part(std::type_identity<std::tuple_element_t<K, PM>>{}, *std::get<K>(e))...)};
      }
      else
        return M(part(std::type_identity<std::tuple_element_t<K, PM>>{}, std::get<K>(r))...);
    }(std::make_index_sequence<std::tuple_size_v<PM>>{});
  }
  template <detail::declared_multivector M, multivector_like X, class... Pol>
    requires detail::optional_flags<Pol...> && (!detail::blades_among<typename M::parts_type, detail::parts_t<X>>())
  void value_cast(const X&, const Pol&...) = delete (
    "units: value_cast - this multivector type has no part for one of the blades, or is of another dimension");
  template <detail::declared_multivector M, multivector_like X, class... Pol>
    requires detail::optional_flags<Pol...> && (detail::blades_among<typename M::parts_type, detail::parts_t<X>>())
          && (!detail::parts_castable_v<M, detail::parts_t<X>, Pol...>)
  void value_cast(const X&, const Pol&...) = delete (
    "units: value_cast - a part can never fit its part of this multivector type, or is of another kind");

  // Sums: the parts of one blade added in their common unit.
  template <class A, class B>
    requires detail::mv_operands<A, B> && detail::mv_addable<A, B>
  [[nodiscard]] constexpr auto operator+(const A& a, const B& b)
  {
    return detail::mv_add(a, b);
  }
  template <class A, class B>
    requires detail::mv_operands<A, B> && detail::mv_addable<A, B>
  [[nodiscard]] constexpr auto operator-(const A& a, const B& b)
  {
    return detail::mv_add(a, detail::mv_negate(b));
  }
  // Equality: a multivector with a multivector or a quantity, never with a plain number (but for the zero).
  // (A scalar quantity without a unit compares with one: x * x == 1.)
  template <class A, class B>
    requires detail::mv_operands<A, B> && detail::mv_addable<A, B> && (!num_like<A>) && (!num_like<B>)
  [[nodiscard]] constexpr bool operator==(const A& a, const B& b)
  {
    return detail::mv_equal(a, b);
  }

  template <class A, class B>
    requires detail::mv_operands<A, B> && (!detail::mv_addable<A, B>)
  void operator+(const A&, const B&) = delete ("units: adding multivectors of different dimensions (outside their "
                                               "blades), or parts of one blade that do not add");
  template <class A, class B>
    requires detail::mv_operands<A, B> && (!detail::mv_addable<A, B>)
  void operator-(const A&, const B&) = delete ("units: subtracting multivectors of different dimensions (outside "
                                               "their blades), or parts of one blade that do not add");

  // Two quantities of different blades, and a number and a quantity of a blade: 3 + 4 i, 2 m e₁ + 1 m e₂.
  template <quantity_like QA, quantity_like QB>
    requires detail::blade_sum<QA, QB> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr auto operator+(const QA& a, const QB& b)
  {
    return detail::mv_add(a, b);
  }
  template <quantity_like QA, quantity_like QB>
    requires detail::blade_sum<QA, QB> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr auto operator-(const QA& a, const QB& b)
  {
    return detail::mv_add(a, -b);
  }
  template <quantity_like QA, quantity_like QB>
    requires detail::blade_sum<QA, QB> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr bool operator==(const QA& a, const QB& b)
  {
    return detail::mv_equal(a, b);
  }
  template <num_like V, quantity_like QA>
    requires detail::number_blade_sum<QA> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr auto operator+(const V& v, const QA& a)
  {
    return detail::mv_add(v, a);
  }
  template <quantity_like QA, num_like V>
    requires detail::number_blade_sum<QA> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr auto operator+(const QA& a, const V& v)
  {
    return detail::mv_add(a, v);
  }
  template <num_like V, quantity_like QA>
    requires detail::number_blade_sum<QA> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr auto operator-(const V& v, const QA& a)
  {
    return detail::mv_add(v, -a);
  }
  template <quantity_like QA, num_like V>
    requires detail::number_blade_sum<QA> && detail::geoalg_included<QA>
  [[nodiscard]] constexpr auto operator-(const QA& a, const V& v)
  {
    return detail::mv_add(a, detail::as_part(-v));
  }

  // Products. The geometric product of two quantities is the units' own; these take multivectors.
  template <class A, class B>
    requires detail::mv_operands<A, B>
  [[nodiscard]] constexpr auto operator*(const A& a, const B& b)
  {
    return detail::mv_product<detail::product_rule::geometric>(a, b);
  }
  // Each part times a unit: (3 + 4 i) * si::ohm.
  template <class... P, class Tag>
    requires detail::is_reference_tag_v<Tag>
  [[nodiscard]] constexpr auto operator*(const multivector<P...>& x, Tag t)
  {
    return detail::each_part(x, [t](const auto& p) { return detail::as_part(p * t); });
  }

  // The outer product a ∧ b: the pairs of blades with no basis vector in common.
  template <multivector_like A, multivector_like B>
  [[nodiscard]] constexpr auto wedge(const A& a, const B& b)
  {
    return detail::mv_product<detail::product_rule::wedge>(a, b);
  }
  // The left contraction a ⌋ b (the pairs with A ⊆ B, of grade |B| - |A|) and the right one a ⌊ b (B ⊆ A).
  template <multivector_like A, multivector_like B>
  [[nodiscard]] constexpr auto left_contraction(const A& a, const B& b)
  {
    return detail::mv_product<detail::product_rule::left_contraction>(a, b);
  }
  template <multivector_like A, multivector_like B>
  [[nodiscard]] constexpr auto right_contraction(const A& a, const B& b)
  {
    return detail::mv_product<detail::product_rule::right_contraction>(a, b);
  }
  // The scalar product ⟨a b⟩₀.
  template <multivector_like A, multivector_like B>
  [[nodiscard]] constexpr auto scalar_product(const A& a, const B& b)
  {
    return detail::mv_product<detail::product_rule::scalar>(a, b);
  }


  // The reverse x̃ (grade k times (-1)^(k(k-1)/2)): the conjugate of a complex number or a quaternion.
  template <multivector_like X>
  [[nodiscard]] constexpr auto reverse(const X& x)
  {
    return detail::graded_sign<detail::reverse_sign>(x);
  }
  // The grade involution x̂ ((-1)^k).
  template <multivector_like X>
  [[nodiscard]] constexpr auto involute(const X& x)
  {
    return detail::graded_sign<detail::involute_sign>(x);
  }
  // The Clifford conjugate x̄ ((-1)^(k(k+1)/2)).
  template <multivector_like X>
  [[nodiscard]] constexpr auto conjugate(const X& x)
  {
    return detail::graded_sign<detail::conjugate_sign>(x);
  }
  // The parts of grade K.
  template <int K, multivector_like X>
  [[nodiscard]] constexpr auto grade(const X& x)
  {
    return detail::each_part(
      x,
      []<class P>(const P& p)
      {
        if constexpr (detail::grade_of(detail::part_dim<P>()) == K)
          return p;
        else
          return multivector<>{};
      });
  }
  // The coefficient of blade u (a unit of a blade only, or `one`): the part of that blade divided by u,
  // so 2 m for 2 m e₁ and u = e1, the sign of u's spelling included. The zero when x has no such part.
  template <multivector_like X, unit_key UK>
    requires(detail::same_outside_blade(dimension_of(unit_t<UK>::value), dim_one))
  [[nodiscard]] constexpr auto part(const X& x, unit_t<UK>)
  {
    static constexpr unit_value U{unit_t<UK>::value};
    return detail::each_part(
      x,
      []<class P>(const P& p)
      {
        if constexpr (detail::blade_equal(detail::part_dim<P>(), dimension_of(U)))
          return detail::move_to_blade<dim_one, grid_number{1} / magnitude_of(U).Ratio>(p);
        else
          return multivector<>{};
      });
  }


  // ⟨x x̃⟩₀ = Σ partᵢ·reverse(partᵢ): |z|² of a complex number z, |q|² of a quaternion, |v|² of a Euclidean vector.
  template <multivector_like X>
  [[nodiscard]] constexpr auto squared_norm(const X& x)
  {
    return detail::adjoint_norm<detail::adjoint_kind::reverse>(x);
  }

  // x⁻¹ = α(x) / (x α(x)), α the reverse or the Clifford conjugate: offered when x α(x)
  // is a scalar for every value of x's type (complex numbers, quaternions, rotors, vectors, dual numbers).
  // Like `/`, an expected when the norm's grid holds 0.
  template <multivector_like X>
    requires detail::invertible<X>
  [[nodiscard]] constexpr auto inverse(const X& x)
  {
    constexpr auto k{detail::adjoint_of<std::remove_cvref_t<X>>()};
    return detail::divide_parts(detail::adjoint<k>(x), detail::adjoint_norm<k>(x));
  }
  template <multivector_like X>
    requires(!detail::invertible<X>)
  void inverse(const X&) = delete (
    "units: x times its reverse (or conjugate) is no scalar for every value of this type "
    "- no inverse of the form x~ / (x x~)");

  // a / b: by a part (each part divided), or by a multivector: a·b⁻¹ = a α(b) / (b α(b)), divided once.
  template <class A, class B>
    requires detail::mv_operands<A, B>
  [[nodiscard]] constexpr auto operator/(const A& a, const B& b)
  {
    if constexpr (!detail::is_multivector_v<B>)
      return detail::divide_parts(a, b);
    else
    {
      static_assert(std::ranges::none_of(detail::dims_of<detail::parts_t<B>>(), detail::has_polynomial),
                    "units: the divisor is a polynomial - divmod(p, d) of units/polynomial.hpp divides with a "
                    "remainder");
      static_assert(detail::invertible<B>, "units: the divisor has no inverse of the form x~ / (x x~)");
      constexpr auto k{detail::adjoint_of<std::remove_cvref_t<B>>()};
      return detail::divide_parts(a * detail::adjoint<k>(b), detail::adjoint_norm<k>(b));
    }
  }

  // Versors acting on x.

  namespace detail
  {
    // The parity of X's grades: 0 all even, 1 all odd, -1 both.
    template <class X>
    consteval int parity_of()
    {
      int p{-2};
      for (const dimension& d : dims_of<parts_t<X>>())
      {
        const int g{grade_of(d) % 2};
        if (p == -2)
          p = g;
        else if (p != g)
          return -1;
      }
      return p == -2 ? 0 : p;
    }
    // V x Ṽ for a versor V, x's grades kept, planned at compile time: Σ vᵢ·x_k·ṽⱼ over all i, j, k.
    // The terms (i, j) and (j, i) are ± the same product vᵢ·vⱼ·x_k: they cancel, or add to twice it. A blade all of whose
    // terms cancel is not in the result, and the squares vᵢ² keep their range, both of which V * x * reverse(V) cannot know.
    // A term stands for i ≤ j: Sign·(vᵢ·vⱼ)·x_k, twice where i ≠ j. The terms are in the order of their blades, then of k.
    struct versor_term
    {
      std::size_t I{0}, J{0}, K{0};
      int         Sign{0};
    };
    template <std::size_t N>
    struct versor_plan
    {
      std::array<versor_term, N>     Terms{};
      std::array<std::size_t, N + 1> Start{}; // of each blade's terms
      std::size_t                    Blades{0};
    };
    // Odd: x̂ for x (an odd V).
    template <bool Odd, class PV, class PX>
    consteval auto make_versor_plan()
    {
      constexpr auto        dv{dims_of<PV>()};
      constexpr auto        dx{dims_of<PX>()};
      constexpr std::size_t N{dv.size() * (dv.size() + 1) / 2 * dx.size()};
      std::array<versor_term, N> found{};
      std::array<dimension, N>   dim{};
      std::size_t                n{0};
      for (std::size_t k = 0; k < dx.size(); ++k)
        for (std::size_t i = 0; i < dv.size(); ++i)
          for (std::size_t j = i; j < dv.size(); ++j)
          {
            int f{reverse_sign(grade_of(dv[j])) * blade_sign(dv[i], dx[k], dv[j])};
            if (i != j)
              f += reverse_sign(grade_of(dv[i])) * blade_sign(dv[j], dx[k], dv[i]);
            if (f == 0)
              continue;
            const dimension d{dv[i] * dv[j] * dx[k]};
            if (std::ranges::none_of(dx, [&](const dimension& x) { return grade_of(x) == grade_of(d); }))
              continue; // 0 for a versor
            const int x{Odd ? involute_sign(grade_of(dx[k])) : 1};
            dim[n]     = d;
            found[n++] = {i, j, k, f * x * blade_sign(dv[i], dv[j], dx[k]) > 0 ? 1 : -1};
          }
      versor_plan<N>      p;
      std::array<bool, N> placed{};
      std::size_t         m{0};
      while (m < n)
      {
        std::size_t least{n};
        for (std::size_t t = 0; t < n; ++t)
          if (!placed[t] && (least == n || blade_less(dim[t], dim[least])))
            least = t;
        p.Start[p.Blades++] = m;
        for (std::size_t t = least; t < n; ++t)
          if (!placed[t] && blade_equal(dim[t], dim[least]))
          {
            p.Terms[m++] = found[t];
            placed[t]    = true;
          }
      }
      p.Start[p.Blades] = n;
      return p;
    }

    template <bool Odd, class V, class X>
    constexpr auto versor_product(const V& v, const X& x)
    {
      using PV = parts_t<V>;
      using PX = parts_t<X>;
      static constexpr auto plan = make_versor_plan<Odd, PV, PX>();
      const PV              pv   = parts_of(v);
      const PX              px   = parts_of(x);
      // ±vᵢ·vⱼ of term T.
      const auto pair = [&]<std::size_t T>(std::integral_constant<std::size_t, T>)
      {
        constexpr versor_term t{plan.Terms[T]};
        const auto            w = [&]
        {
          if constexpr (t.I == t.J)
            return part_square(std::get<t.I>(pv));
          else
            return part_product<t.I, t.J>(pv, pv);
        }();
        if constexpr (t.Sign > 0)
          return w;
        else
          return as_part(-w);
      };
      // The terms from T on, before End, of one x_k and with equal (or different) indices: Σ ±vᵢ·vⱼ, times x_k.
      const auto one = [&]<std::size_t First, std::size_t... E>(std::integral_constant<std::size_t, First>,
                                                                std::index_sequence<E...>)
      {
        return as_part(add_parts(pair(std::integral_constant<std::size_t, First + E>{})...)
                       * std::get<plan.Terms[First].K>(px));
      };
      // The sum of a blade's terms: x_k's own blade takes the squares, the other parts of x twice the mixed products.
      const auto sum = [&]<bool Squares, std::size_t First, std::size_t End>(this const auto& self, const auto&... acc)
      {
        if constexpr (First == End)
        {
          if constexpr (sizeof...(acc) == 0)
            return multivector<>{};
          else
            return add_parts(acc...);
        }
        else
        {
          constexpr std::size_t next = []
          {
            std::size_t t{First};
            while (t < End && plan.Terms[t].K == plan.Terms[First].K)
              ++t;
            return t;
          }();
          if constexpr ((plan.Terms[First].I == plan.Terms[First].J) == Squares)
            return self.template operator()<Squares, next, End>(
              acc...,
              one(std::integral_constant<std::size_t, First>{}, std::make_index_sequence<next - First>{}));
          else
            return self.template operator()<Squares, next, End>(acc...);
        }
      };
      const auto blade_part = [&]<std::size_t B>(std::integral_constant<std::size_t, B>)
      {
        constexpr std::size_t first{plan.Start[B]}, end{plan.Start[B + 1]};
        const auto            own  {sum.template operator()<true, first, end>()};
        const auto            mixed{sum.template operator()<false, first, end>()};
        if constexpr (std::same_as<std::remove_const_t<decltype(mixed)>, multivector<>>)
          return own;
        else if constexpr (std::same_as<std::remove_const_t<decltype(own)>, multivector<>>)
          return as_part(point_v<2> * mixed);
        else
          return as_part(own + point_v<2> * mixed);
      };
      return [&]<std::size_t... B>(std::index_sequence<B...>)
      {
        return collapse_nonzero(blade_part(std::integral_constant<std::size_t, B>{})...);
      }(std::make_index_sequence<plan.Blades>{});
    }

    // V x V⁻¹ for a V of one blade B, which is ±x part by part: B B_k B⁻¹ = ±B_k, and V's number cancels.
    template <bool Odd, class V, class X>
    constexpr auto blade_versor(const X& x)
    {
      return each_part(
        x,
        []<class P>(const P& p)
        {
          constexpr dimension b{dims_of<parts_t<V>>()[0]}, a{part_dim<P>()};
          constexpr int       s{blade_sign(b, a, b) * blade_square(b)}; // B⁻¹ = B·B²
          if constexpr (s * (Odd ? involute_sign(grade_of(a)) : 1) > 0)
            return p;
          else
            return as_part(-p);
        });
    }
    // A versor's type: one parity, and geometric basis vectors only.
    template <class V>
    concept versor_type = (parity_of<V>() >= 0) && std::ranges::none_of(dims_of<parts_t<V>>(), has_inner);
  } // namespace detail

  // sandwich(V, x): the versor V acting on x, x's grades kept (the others are 0 for a versor): V x V⁻¹
  // for an even V (a rotor), V x̂ V⁻¹ for an odd one, so sandwich(n, v) reflects v in the plane orthogonal to n.
  // V is invertible by its type (see inverse); like inverse, an expected when the grid of V's norm holds 0.
  // It is (V x Ṽ) / (V Ṽ), divided once: V's parts are all even or all odd, so its reverse is its adjoint.
  template <multivector_like V, multivector_like X>
    requires detail::invertible<V> && detail::versor_type<std::remove_cvref_t<V>>
  [[nodiscard]] constexpr auto sandwich(const V& v, const X& x)
  {
    using W = std::remove_cvref_t<V>;
    constexpr bool odd{detail::parity_of<W>() == 1};
    if constexpr (std::tuple_size_v<detail::parts_t<W>> == 1)
      return detail::unless_zero(std::get<0>(detail::parts_of(v)), detail::blade_versor<odd, W>(x));
    else
      return detail::divide_parts(detail::versor_product<odd>(v, x), squared_norm(v));
  }

  // rotate(R, x): R x R̃ for a rotor R (even, |R| = 1 assumed), x's grades kept: no division, never an expected.
  // A rotor whose parts were rounded scales x by |R|².
  template <multivector_like R, multivector_like X>
    requires detail::versor_type<std::remove_cvref_t<R>> && (detail::parity_of<std::remove_cvref_t<R>>() == 0)
  [[nodiscard]] constexpr auto rotate(const R& r, const X& x)
  {
    return detail::versor_product<false>(r, x);
  }


  // x · I⁻¹ for a pseudoscalar unit I that squares to ±1:
  // the cross product is dual(u ∧ v, e₁₂₃) up to its sign convention.
  template <multivector_like X, unit_key IK>
    requires detail::pseudoscalar<unit_t<IK>::value>
  [[nodiscard]] constexpr auto dual(const X& x, unit_t<IK> i)
  {
    static constexpr unit_value I{unit_t<IK>::value};
    static_assert(detail::blade_square(dimension_of(I)) != 0,
                  "units: dual - the pseudoscalar squares to 0 (a null vector): use complement(x, I)");
    return detail::each_part(x, [i](const auto& p) { return detail::as_part(p / i); });
  }

  // The right complement within the blade of I, without the metric: A ∧ c(A) = I for each basis blade A of I.
  // With null vectors (PGA) it stands in for the dual.
  template <multivector_like X, unit_key IK>
    requires detail::pseudoscalar<unit_t<IK>::value>
  [[nodiscard]] constexpr auto complement(const X& x, unit_t<IK>)
  {
    static constexpr unit_value I{unit_t<IK>::value};
    return detail::each_part(
      x,
      []<class P>(const P& p)
      {
        constexpr dimension a{detail::part_dim<P>()};
        static_assert(detail::blade_within(a, dimension_of(I)), "units: complement - a part outside I's blade");
        constexpr dimension rest{detail::blade_rest(dimension_of(I), a)};
        return detail::move_to_blade<rest, magnitude_of(I).Ratio * grid_number{detail::blade_sign(a, rest)}>(p);
      });
  }
  // The inverse of complement: uncomplement(complement(x, I), I) == x.
  template <multivector_like X, unit_key IK>
    requires detail::pseudoscalar<unit_t<IK>::value>
  [[nodiscard]] constexpr auto uncomplement(const X& x, unit_t<IK>)
  {
    static constexpr unit_value I{unit_t<IK>::value};
    return detail::each_part(
      x,
      []<class P>(const P& p)
      {
        constexpr dimension b{detail::part_dim<P>()};
        static_assert(detail::blade_within(b, dimension_of(I)), "units: uncomplement - a part outside I's blade");
        constexpr dimension a{detail::blade_rest(dimension_of(I), b)};
        return detail::move_to_blade<
          a, grid_number{1} / (magnitude_of(I).Ratio * grid_number{detail::blade_sign(a, b)})>(p);
      });
  }
  // The regressive product a ∨ b = c⁻¹(c(a) ∧ c(b)): the join of PGA.
  template <multivector_like A, multivector_like B, unit_key IK>
    requires detail::pseudoscalar<unit_t<IK>::value>
  [[nodiscard]] constexpr auto regressive(const A& a, const B& b, unit_t<IK> i)
  {
    return uncomplement(wedge(complement(a, i), complement(b, i)), i);
  }

} // namespace q

#endif // LIBQ_UNITS_GEOALG_HPP
