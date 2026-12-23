// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_CONSTANT_HPP
#define LIBQ_ID_DETAIL_CONSTANT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/grid.hpp> // grid
#include <q/id/key.hpp>  // key, id

#include <concepts>
#include <type_traits>
#include <utility> // std::constant_wrapper

// std::cw<V> (std::constant_wrapper), a value the code computes while compiling, is the point V in the operators,
// comparisons, compound assignments and constructors: std::cw<N> in a template, std::cw<upper_of<T>>.
// Two wrappers combine by std's own rules: std::cw<1> / std::cw<3> is std::cw<0>.
namespace q::detail
{
  template <class T>
  inline constexpr bool is_constant_wrapper_v = false;
  template <auto X, class T>
  inline constexpr bool is_constant_wrapper_v<std::constant_wrapper<X, T>> = true;

  template <class C>
  using constant_type_t = typename std::remove_cvref_t<C>::value_type;

  // A wrapper of an exact number: an integer (not a bool), a grid number or a rational.
  template <class C>
  concept constant_number = is_constant_wrapper_v<std::remove_cvref_t<C>>
                        && !std::same_as<constant_type_t<C>, bool> && !std::floating_point<constant_type_t<C>>
                        && requires { grid{std::remove_cvref_t<C>::value}; };

  // A wrapper of a double is its binary value, not the decimal written: rejected, as 0.1 is.
  template <class C>
  concept floating_constant =
    is_constant_wrapper_v<std::remove_cvref_t<C>> && std::floating_point<constant_type_t<C>>;

  // The point a wrapper names.
  template <constant_number C>
  using point_of_t = id<key{grid{std::remove_cvref_t<C>::value}}>;

  // An operand as the operators read it: a wrapper's point, anything else itself.
  template <class T>
  constexpr decltype(auto) operand(const T& x)
  {
    if constexpr (constant_number<T>)
      return point_of_t<T>{};
    else
      return (x);
  }

  // Exactly one operand a wrapper: two follow their own rules.
  template <class L, class R>
  concept constant_operands = constant_number<L> != constant_number<R>;
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_CONSTANT_HPP
