// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The units machinery without the catalog: dimensions, magnitudes, kinds, units, references,
// quantities and points, and the tools for units of your own (unit, base_unit, kind, origin, base_dimension).
// <q/units.hpp> adds the catalog (units/systems.hpp).
#ifndef LIBQ_UNITS_CORE_HPP
#define LIBQ_UNITS_CORE_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/algebra.hpp>
#include <q/units/detail/quantity.hpp>
#include <q/units/detail/point.hpp>
#include <q/units/detail/define.hpp>

#undef LIBQ_UNITS_WHY_PI
#undef LIBQ_UNITS_WHY_GEOALG
#undef LIBQ_UNITS_WHY_SIGN

#endif // LIBQ_UNITS_CORE_HPP
