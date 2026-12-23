// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// <q/fwd.hpp> alone names the library's types, and defines none of them: compile-only.

#include <q/fwd.hpp>

#if defined(LIBQ_ID_DETAIL_CORE_HPP) || defined(LIBQ_UNITS_DETAIL_ALGEBRA_HPP)
    #error "<q/fwd.hpp> pulled in a definition header"
#endif

#include <concepts>

void store(const q::id<"[0..100] 1/4 clamp">& x);
void track(q::id<"[0..300] [km/h]">* speed);
template <q::unit_key U>
void unit_of(q::unit_t<U>);
template <q::detail::reference_key R>
void reference_of(q::reference_t<R>);

// The keys are complete; every spelling of a grid and policy is one type.
static_assert(std::same_as<q::id<"[0..10] clamp">, q::id<"[0..10]  clamp">>);
static_assert(sizeof(q::unit_key) == 256 && sizeof(q::detail::reference_key) == 512);
