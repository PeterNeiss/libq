// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_UNITS_MDSPAN_HPP
#define LIBQ_UNITS_MDSPAN_HPP

#include <q/id/detail/config.hpp>

#include <q/id/mdspan.hpp>
#include <q/units/core.hpp>

#include <cstddef>
#include <mdspan>
#include <ranges>
#include <type_traits>
#include <utility>

// Opt-in: std::mdspan with quantities. The accessors and algorithms of id/mdspan.hpp,
// which this includes, take quantities too:
//   value_accessor<Q, T>, raw_accessor<Q>   a buffer of numbers or raws seen as quantities of Q
//   sum, dot, matrix_vector_product, matrix_product
//                                           exact totals in the elements' (or products') unit,
//                                           converted to the target's unit and checked once
//   q::view_in(m, u)                        the same quantities read in unit u: q.in(u), the raw unchanged
namespace q::detail
{
  // A quantity's number is its rep. Its total into Q: the exact sum of the numbers in the elements' unit,
  // on Q's range in that unit, then converted to Q (exact, or rounded and checked once by Q's policy).
  template <q::quantity_like Q>
  struct element_traits<Q>
  {
    using number = typename Q::rep;
    template <num_like N>
    using rebind = q::detail::with_rep_t<Q, N>;
    static constexpr const number& number_of(const Q& q) noexcept { return q::detail::value_of(q); }
    static constexpr Q             make(const number& n) { return q::detail::quantity_access::make<Q>(n); }
    // (total: the caller proved the total fits; try_total reports it.)
    template <class Rng>
    static constexpr Q total(Rng&& r)
    {
      using P = std::remove_cvref_t<std::ranges::range_reference_t<Rng>>;
      using N = numbers_of<P>;
      auto numbers{std::forward<Rng>(r) | std::views::transform([](const P& p) { return q::detail::value_of(p); })};
      N    out{};
      auto policy{make_policy<policy_of<N>>()};
      sum_into(numbers, out, policy);
      return Q{q::detail::quantity_access::make<q::detail::with_rep_t<P, N>>(out)};
    }
    template <class Rng>
    static constexpr std::expected<Q, error> try_total(Rng&& r)
    {
      using P = std::remove_cvref_t<std::ranges::range_reference_t<Rng>>;
      using N = numbers_of<P>;
      auto numbers{std::forward<Rng>(r) | std::views::transform([](const P& p) { return q::detail::value_of(p); })};
      return try_store<N, policy_of<N>>([&](N& out, auto&& policy) { sum_into(numbers, out, policy); })
        .transform([](const N& t)
                   { return Q{q::detail::quantity_access::make<q::detail::with_rep_t<P, N>>(t)}; });
    }
    template <class V>
    static constexpr std::expected<Q, error> try_store_of(const V& v)
    {
      if constexpr (requires { { q::value_cast<Q>(v) } -> std::same_as<Q>; })
        return std::expected<Q, error>{q::value_cast<Q>(v)};
      else
        return q::value_cast<Q>(v);
    }

  private:
    // Q's range in the elements' unit, where their numbers add.
    template <class P>
    using numbers_of =
      std::enable_if_t<q::quantity_like<P>, q::detail::rescaled_t<Q::reference, P::reference, number>>;
  };
} // namespace q::detail

namespace q
{
  namespace detail
  {
    // An element of From read in unit U, written back exactly.
    template <class From, unit_value U>
    using in_unit_t = decltype(std::declval<const std::remove_cv_t<From>&>().template in<U>());

    template <class From, unit_value U>
    class in_unit_ref
    {
      From* P;

    public:
      using value_type = in_unit_t<From, U>;
      constexpr explicit in_unit_ref(From* p) noexcept : P{p} {}
      [[nodiscard]] constexpr value_type get() const { return P->template in<U>(); }
      constexpr operator value_type() const { return get(); }
      constexpr const in_unit_ref& operator=(const value_type& v) const
      {
        *P = From{v};
        return *this;
      }
      constexpr const in_unit_ref& operator=(const in_unit_ref& o) const { return *this = o.get(); }
    };

    template <class From, unit_value U>
    struct in_unit_accessor
    {
      using element_type     = in_unit_t<From, U>;
      using data_handle_type = From*;
      using offset_policy    = in_unit_accessor;
      using reference        = std::conditional_t<std::is_const_v<From>, element_type, in_unit_ref<From, U>>;

      [[nodiscard]] constexpr reference access(data_handle_type p, std::size_t i) const
      {
        if constexpr (std::is_const_v<From>)
          return p[i].template in<U>();
        else
          return reference{p + i};
      }
      [[nodiscard]] constexpr data_handle_type offset(data_handle_type p, std::size_t i) const noexcept
      {
        return p + i;
      }
    };
  } // namespace detail

  // m's quantities read in unit u, over the same storage: an element is q.in(u) (exact, the raw unchanged),
  // and a store converts back exactly.
  template <unit_key U, class T, class E, class L>
    requires quantity_like<std::remove_cv_t<T>>
          && requires(const std::remove_cv_t<T>& q) { q.template in<unit_t<U>::value>(); }
  [[nodiscard]] constexpr auto view_in(const std::mdspan<T, E, L, std::default_accessor<T>>& m, unit_t<U>)
  {
    using A = detail::in_unit_accessor<T, unit_t<U>::value>;
    return std::mdspan<typename A::element_type, E, L, A>{m.data_handle(), m.mapping(), A{}};
  }
} // namespace q

#endif // LIBQ_UNITS_MDSPAN_HPP
