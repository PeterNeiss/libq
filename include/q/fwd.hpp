// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Forward declarations, as <iosfwd> is for the streams: a header that only names the library's types includes this
// instead of the definitions (id.hpp, units.hpp, math.hpp).
//
//   void store(const q::id<"[0..100] 1/4 clamp">& x);   // a num
//   q::id<"[0..300] [km/h]">* speed;                     // a quantity: its unit's text is kept, read later
//   template <q::unit_key U> void f(q::unit_t<U>);     // a unit tag
//
// It holds id, key, grid, grid_number, interval, the policy flags, q::error and q::error_set (id/key.hpp), and
// unit_key, reference_key, unit_t, reference_t, kind_t and origin_t (units/detail/keys.hpp). A key is a template
// argument of class type, so it is complete here; the types it names are not. A unit's own text (unit_t<"km/h">) is
// read by the units headers.
#ifndef LIBQ_FWD_HPP
#define LIBQ_FWD_HPP

#include <q/id/detail/config.hpp>

#include <q/id/key.hpp>
#include <q/units/detail/keys.hpp>

#endif // LIBQ_FWD_HPP
