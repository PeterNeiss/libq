// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Physical units and quantity kinds on nums, after the model of mp-units. The number is always a num.
//
//   id<"[0..10] [m]"> d{7, si::metre};           // 7 m: a number and its unit
//   auto k = 5_q * si::kilo(si::metre);          // 5 km, a constant
//   auto s = k + d;                              // 5007 m, exact
//   auto v = d.in(si::milli(si::metre));         // 7000 mm, the same raw
//   d.numerical_value_in(si::metre);             // 7: read in a named unit
//   id<"[0..100] [m]{height}"> h{20, si::metre}; // a quantity kind: isq::height
//
// A unit conversion rescales the grid and keeps the raw, so it is exact and free. A sum runs in the common unit
// (the gcd of the magnitudes), so it is exact too. Products and quotients take num's result grids.
//
// Dimensions, magnitudes, units, kinds and references are structural values, combined by consteval functions,
// with no type lists. The names a user writes (si::metre, isq::height) are empty tags whose type carries the value.
//
// A magnitude is an exact rational times a power of π. A conversion with a factor of π (degree ↔ radian)
// has no exact grid: value_cast rounds it once (units/math.hpp).
//
// This header is units/core.hpp (the machinery: quantities, points, units of your own, basis vectors)
// and units/systems.hpp (the catalog: isq, si, percent, per_mille). Headers of their own:
// units/io.hpp (text), units/math.hpp, units/constants.hpp (the physical constants), units/international.hpp,
// units/levels.hpp, units/geoalg.hpp (multivectors), units/polynomial.hpp, units/random.hpp and units/mdspan.hpp.
#ifndef LIBQ_UNITS_HPP
#define LIBQ_UNITS_HPP

#include <q/id/detail/config.hpp>

#include <q/units/core.hpp>    // the machinery
#include <q/units/systems.hpp> // the catalog

#endif // LIBQ_UNITS_HPP
