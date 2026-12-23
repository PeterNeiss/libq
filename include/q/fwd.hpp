// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Forward declarations, for a header that only names the library's types:
//
//   void store(const q::id<"[0..100] 1/4 clamp">& x);  // a num
//   q::id<"[0..300] [km/h]">* speed;                    // a quantity
//   template <q::unit_key U> void f(q::unit_t<U>);      // a unit
//
// It holds id, key, grid, grid_number, interval, the policy flags, error and error_set (id/key.hpp),
// and unit_key, unit_t, reference_t, kind_t and origin_t (units/detail/keys.hpp).
// A key is a template argument of class type, so it is complete here; the types it names are not.
// A unit's text is only kept, and read where the units headers are included.
#ifndef LIBQ_FWD_HPP
#define LIBQ_FWD_HPP

#include <q/id/detail/config.hpp>

#include <q/id/key.hpp>
#include <q/units/detail/keys.hpp>

#endif // LIBQ_FWD_HPP
