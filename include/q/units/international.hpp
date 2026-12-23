// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The international units (yard and pound agreement, 1959), the nautical ones and the degree Fahrenheit,
// in q::units::international, where a quantity's text reads them ([ft], [mi], [kn], [℉]). Not part of <q/units.hpp>.
#ifndef LIBQ_UNITS_INTERNATIONAL_HPP
#define LIBQ_UNITS_INTERNATIONAL_HPP

#include <q/id/detail/config.hpp>

#include <q/units.hpp>

// Each is given by its magnitude and kind (or dimension), which forms no unit to define it
// (tests/units_catalog.test.cpp checks each against its definition by other units).
namespace q::units::international
{
  inline constexpr unit_def yard_def{"yd", detail::mag<9144_g / 10000_g>, isq::length};
  inline constexpr auto     yard = defined_by<yard_def>;
  inline constexpr unit_def foot_def{"ft", detail::mag_of<yard_def> / detail::mag<3>, isq::length};
  inline constexpr auto     foot = defined_by<foot_def>;
  inline constexpr unit_def inch_def{"in", detail::mag_of<foot_def> / detail::mag<12>, isq::length};
  inline constexpr auto     inch = defined_by<inch_def>;
  inline constexpr unit_def mile_def{"mi", detail::mag<1760> * detail::mag_of<yard_def>, isq::length};
  inline constexpr auto     mile = defined_by<mile_def>;
  inline constexpr unit_def nautical_mile_def{"nmi", detail::mag<1852>, isq::length};
  inline constexpr auto     nautical_mile = defined_by<nautical_mile_def>;

  inline constexpr unit_def pound_def{"lb", detail::mag<45359237_g / 100000000_g>, isq::mass};
  inline constexpr auto     pound = defined_by<pound_def>;
  inline constexpr unit_def ounce_def{"oz", detail::mag_of<pound_def> / detail::mag<16>, isq::mass};
  inline constexpr auto     ounce = defined_by<ounce_def>;
  inline constexpr unit_def pound_force_def{"lbf", detail::mag<980665_g / 100000_g> * detail::mag_of<pound_def>,
                                            si::newton_def.Dim}; // g₀·lb
  inline constexpr auto     pound_force = defined_by<pound_force_def>;

  inline constexpr unit_def knot_def{"kn", detail::mag_of<nautical_mile_def> / detail::mag_of<si::hour_def>,
                                     nautical_mile_def.Dim / si::hour_def.Dim}; // nmi/h
  inline constexpr auto     knot = defined_by<knot_def>;

  // 0 ℉ lies 45967/180 K (459.67 ℉) above absolute zero.
  inline constexpr origin_def zeroth_degree_Fahrenheit_def{"zeroth_degree_Fahrenheit", &si::absolute_zero_def,
                                                           45967_g / 180_g};
  inline constexpr auto       zeroth_degree_Fahrenheit = defined_by<zeroth_degree_Fahrenheit_def>;
  inline constexpr unit_def degree_Fahrenheit_def{
    "℉", detail::mag<5_g / 9_g>, isq::thermodynamic_temperature,
    {.ascii = "deg_F", .origin = international::zeroth_degree_Fahrenheit}};
  inline constexpr auto     degree_Fahrenheit = defined_by<degree_Fahrenheit_def>;
} // namespace q::units::international

#endif // LIBQ_UNITS_INTERNATIONAL_HPP
