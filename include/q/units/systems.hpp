// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The catalog: ISQ kinds, SI units and prefixes, and the dimensionless percent and per_mille. Part of <q/units.hpp>.
// (si2019's defining constants are in <q/units/constants.hpp>, the international units in
// <q/units/international.hpp>.)
#ifndef LIBQ_UNITS_SYSTEMS_HPP
#define LIBQ_UNITS_SYSTEMS_HPP

#include <q/id/detail/config.hpp>

#include <q/units/core.hpp>

#include <initializer_list>

// A dimension by its SI base exponents (length, mass, time, electric current, thermodynamic temperature, amount of
// substance, luminous intensity), si_dimension({.L = 2, .M = 1, .T = -3}): the catalog gives a unit without a kind
// of its own by its magnitude and this.
namespace q::detail
{
  struct si_exponents
  {
    int L{0}, M{0}, T{0}, I{0}, Th{0}, N{0}, J{0};
  };
  consteval dimension si_dimension(si_exponents e)
  {
    exponents  x;
    const auto add = [&](const dimension& base, int n)
    {
      if (n != 0)
        x.add(base.Base[0], n);
    };
    add(base_dimension<"length">, e.L);
    add(base_dimension<"mass">, e.M);
    add(base_dimension<"time">, e.T);
    add(base_dimension<"electric_current">, e.I);
    add(base_dimension<"thermodynamic_temperature">, e.Th);
    add(base_dimension<"amount_of_substance">, e.N);
    add(base_dimension<"luminous_intensity">, e.J);
    return x.intern();
  }
} // namespace q::detail

// In q::units, where a text reads its units, kinds and origins; q sees them (si::metre).
namespace q::units
{

  // The catalog: ISQ kinds, SI units and prefixes.
  // Each entry is a named definition and its name, as one of your own can be (units/detail/define.hpp):
  // diagnostics and symbols spell si::volt as (& q::units::si::volt_def).
  // Each unit is given by its magnitude and kind (or dimension), which forms no unit to define it: the forms of
  // one of your own, si::kilogram * si::metre / square(si::second) or 1.8288_q * si::metre, form a unit type and
  // read its text back for each step, more than half the catalog's compile time. tests/units_catalog.test.cpp
  // checks each entry against its definition by other units.

  // Base quantities (ISO 80000-1) and the dimensionless one.
  // The seven base dimensions are declared as one of your own is.
  namespace isq
  {
    inline constexpr kind_def dimensionless_def{"dimensionless", dim_one};
    inline constexpr auto     dimensionless = defined_by<dimensionless_def>;
    inline constexpr kind_def length_def{"length", base_dimension<"length">};
    inline constexpr auto     length = defined_by<length_def>;
    inline constexpr kind_def mass_def{"mass", base_dimension<"mass">};
    inline constexpr auto     mass = defined_by<mass_def>;
    inline constexpr kind_def duration_def{"duration", base_dimension<"time">};
    inline constexpr auto     duration = defined_by<duration_def>;
    inline constexpr kind_def electric_current_def{"electric_current", base_dimension<"electric_current">};
    inline constexpr auto     electric_current = defined_by<electric_current_def>;
    inline constexpr kind_def thermodynamic_temperature_def{"thermodynamic_temperature",
                                                            base_dimension<"thermodynamic_temperature">};
    inline constexpr auto     thermodynamic_temperature = defined_by<thermodynamic_temperature_def>;
    inline constexpr kind_def amount_of_substance_def{"amount_of_substance", base_dimension<"amount_of_substance">};
    inline constexpr auto     amount_of_substance = defined_by<amount_of_substance_def>;
    inline constexpr kind_def luminous_intensity_def{"luminous_intensity", base_dimension<"luminous_intensity">};
    inline constexpr auto     luminous_intensity = defined_by<luminous_intensity_def>;
    inline constexpr auto time = duration;
  } // namespace isq

  // Space and time (ISO 80000-3).
  namespace isq
  {
    inline constexpr kind_def width_def{"width", isq::length};
    inline constexpr auto     width = defined_by<width_def>;
    inline constexpr kind_def thickness_def{"thickness", isq::width};
    inline constexpr auto     thickness = defined_by<thickness_def>;
    inline constexpr kind_def diameter_def{"diameter", isq::width};
    inline constexpr auto     diameter = defined_by<diameter_def>;
    inline constexpr kind_def radius_def{"radius", isq::width};
    inline constexpr auto     radius = defined_by<radius_def>;
    inline constexpr kind_def altitude_def{"altitude", isq::length};
    inline constexpr auto     altitude = defined_by<altitude_def>;
    inline constexpr kind_def height_def{"height", isq::altitude};
    inline constexpr auto     height = defined_by<height_def>;
    inline constexpr kind_def path_length_def{"path_length", isq::length};
    inline constexpr auto     path_length = defined_by<path_length_def>;
    inline constexpr kind_def arc_length_def{"arc_length", isq::path_length};
    inline constexpr auto     arc_length = defined_by<arc_length_def>;
    inline constexpr kind_def distance_def{"distance", isq::path_length};
    inline constexpr auto     distance = defined_by<distance_def>;
    inline constexpr kind_def radial_distance_def{"radial_distance", isq::distance};
    inline constexpr auto     radial_distance = defined_by<radial_distance_def>;
    inline constexpr kind_def wavelength_def{"wavelength", isq::length};
    inline constexpr auto     wavelength = defined_by<wavelength_def>;
    inline constexpr kind_def displacement_def{"displacement", isq::length};
    inline constexpr auto     displacement = defined_by<displacement_def>;
    inline constexpr kind_def position_vector_def{"position_vector", isq::displacement};
    inline constexpr auto     position_vector = defined_by<position_vector_def>;
    inline constexpr kind_def area_def{"area", pow<2>(isq::length)};
    inline constexpr auto     area = defined_by<area_def>;
    inline constexpr kind_def volume_def{"volume", pow<3>(isq::length)};
    inline constexpr auto     volume = defined_by<volume_def>;

    inline constexpr kind_def angular_measure_def{"angular_measure", isq::dimensionless,
                                                  {.distinct = true, .recipe = isq::arc_length / isq::radius}};
    inline constexpr auto     angular_measure = defined_by<angular_measure_def>;
    inline constexpr kind_def rotational_displacement_def{"rotational_displacement", isq::angular_measure,
                                                          {.recipe = isq::path_length / isq::radius}};
    inline constexpr auto     rotational_displacement = defined_by<rotational_displacement_def>;
    inline constexpr kind_def phase_angle_def{"phase_angle", isq::angular_measure, {.distinct = true}};
    inline constexpr auto     phase_angle = defined_by<phase_angle_def>;
    inline constexpr kind_def solid_angular_measure_def{"solid_angular_measure", isq::dimensionless,
                                                        {.distinct = true, .recipe = isq::area / pow<2>(isq::radius)}};
    inline constexpr auto     solid_angular_measure = defined_by<solid_angular_measure_def>;

    inline constexpr kind_def period_duration_def{"period_duration", isq::duration};
    inline constexpr auto     period_duration = defined_by<period_duration_def>;
    inline constexpr kind_def time_constant_def{"time_constant", isq::duration};
    inline constexpr auto     time_constant = defined_by<time_constant_def>;
    inline constexpr kind_def speed_def{"speed", isq::length / isq::duration};
    inline constexpr auto     speed = defined_by<speed_def>;
    inline constexpr kind_def velocity_def{"velocity", isq::speed, {.recipe = isq::displacement / isq::duration}};
    inline constexpr auto     velocity = defined_by<velocity_def>;
    inline constexpr kind_def acceleration_def{"acceleration", isq::velocity / isq::duration};
    inline constexpr auto     acceleration = defined_by<acceleration_def>;
    inline constexpr kind_def acceleration_of_free_fall_def{"acceleration_of_free_fall", isq::acceleration};
    inline constexpr auto     acceleration_of_free_fall = defined_by<acceleration_of_free_fall_def>;
    inline constexpr kind_def angular_velocity_def{"angular_velocity", isq::rotational_displacement / isq::duration};
    inline constexpr auto     angular_velocity = defined_by<angular_velocity_def>;
    inline constexpr kind_def angular_acceleration_def{"angular_acceleration", isq::angular_velocity / isq::duration};
    inline constexpr auto     angular_acceleration = defined_by<angular_acceleration_def>;
    inline constexpr kind_def frequency_def{"frequency", inverse(isq::period_duration)};
    inline constexpr auto     frequency = defined_by<frequency_def>;
    inline constexpr kind_def rotation_def{"rotation", isq::dimensionless};
    inline constexpr auto     rotation = defined_by<rotation_def>;
    inline constexpr kind_def rotational_frequency_def{"rotational_frequency", isq::rotation / isq::duration};
    inline constexpr auto     rotational_frequency = defined_by<rotational_frequency_def>;
    inline constexpr kind_def angular_frequency_def{"angular_frequency", isq::phase_angle / isq::duration};
    inline constexpr auto     angular_frequency = defined_by<angular_frequency_def>;

    // Mechanics (ISO 80000-4).
    inline constexpr kind_def mass_density_def{"mass_density", isq::mass / isq::volume};
    inline constexpr auto     mass_density = defined_by<mass_density_def>;
    inline constexpr kind_def momentum_def{"momentum", isq::mass * isq::velocity};
    inline constexpr auto     momentum = defined_by<momentum_def>;
    inline constexpr kind_def force_def{"force", isq::mass * isq::length / pow<2>(isq::duration)};
    inline constexpr auto     force = defined_by<force_def>;
    inline constexpr kind_def weight_def{"weight", isq::force, {.recipe = isq::mass * isq::acceleration_of_free_fall}};
    inline constexpr auto     weight = defined_by<weight_def>;
    inline constexpr kind_def impulse_def{"impulse", isq::momentum, {.recipe = isq::force * isq::duration}};
    inline constexpr auto     impulse = defined_by<impulse_def>;
    inline constexpr kind_def moment_of_force_def{"moment_of_force", isq::position_vector * isq::force};
    inline constexpr auto     moment_of_force = defined_by<moment_of_force_def>;
    inline constexpr kind_def torque_def{"torque", isq::moment_of_force};
    inline constexpr auto     torque = defined_by<torque_def>;
    inline constexpr kind_def pressure_def{"pressure", isq::force / isq::area};
    inline constexpr auto     pressure = defined_by<pressure_def>;
    inline constexpr kind_def gauge_pressure_def{"gauge_pressure", isq::pressure};
    inline constexpr auto     gauge_pressure = defined_by<gauge_pressure_def>;
    inline constexpr kind_def energy_def{"energy", isq::mass * pow<2>(isq::length) / pow<2>(isq::duration)};
    inline constexpr auto     energy = defined_by<energy_def>;
    inline constexpr kind_def mechanical_work_def{"mechanical_work", isq::energy,
                                                  {.recipe = isq::force * isq::displacement}};
    inline constexpr auto     mechanical_work = defined_by<mechanical_work_def>;
    inline constexpr kind_def mechanical_energy_def{"mechanical_energy", isq::mechanical_work};
    inline constexpr auto     mechanical_energy = defined_by<mechanical_energy_def>;
    inline constexpr kind_def potential_energy_def{"potential_energy", isq::mechanical_energy};
    inline constexpr auto     potential_energy = defined_by<potential_energy_def>;
    inline constexpr kind_def kinetic_energy_def{"kinetic_energy", isq::mechanical_energy,
                                                 {.recipe = isq::mass * pow<2>(isq::speed)}};
    inline constexpr auto     kinetic_energy = defined_by<kinetic_energy_def>;
    inline constexpr kind_def power_def{"power", isq::mass * pow<2>(isq::length) / pow<3>(isq::duration)};
    inline constexpr auto     power = defined_by<power_def>;
    inline constexpr kind_def mechanical_power_def{"mechanical_power", isq::power,
                                                   {.recipe = isq::force * isq::velocity}};
    inline constexpr auto     mechanical_power = defined_by<mechanical_power_def>;
    inline constexpr kind_def action_def{"action", isq::energy * isq::duration};
    inline constexpr auto     action = defined_by<action_def>;
    inline constexpr kind_def mass_flow_rate_def{"mass_flow_rate", isq::mass / isq::duration};
    inline constexpr auto     mass_flow_rate = defined_by<mass_flow_rate_def>;
    inline constexpr kind_def volume_flow_rate_def{"volume_flow_rate", isq::volume / isq::duration};
    inline constexpr auto     volume_flow_rate = defined_by<volume_flow_rate_def>;
    inline constexpr auto work = mechanical_work;
  } // namespace isq

  // Thermodynamics (ISO 80000-5).
  namespace isq
  {
    inline constexpr kind_def internal_energy_def{"internal_energy", isq::energy};
    inline constexpr auto     internal_energy = defined_by<internal_energy_def>;
    inline constexpr kind_def heat_def{"heat", isq::internal_energy};
    inline constexpr auto     heat = defined_by<heat_def>;
    inline constexpr kind_def enthalpy_def{"enthalpy", isq::internal_energy};
    inline constexpr auto     enthalpy = defined_by<enthalpy_def>;
    inline constexpr kind_def heat_capacity_def{"heat_capacity", isq::heat / isq::thermodynamic_temperature};
    inline constexpr auto     heat_capacity = defined_by<heat_capacity_def>;
    inline constexpr kind_def entropy_def{"entropy", isq::heat / isq::thermodynamic_temperature};
    inline constexpr auto     entropy = defined_by<entropy_def>;
    inline constexpr kind_def heat_flow_rate_def{"heat_flow_rate", isq::heat / isq::duration};
    inline constexpr auto     heat_flow_rate = defined_by<heat_flow_rate_def>;

    // Electromagnetism (IEC 80000-6).
    inline constexpr kind_def electric_charge_def{"electric_charge", isq::electric_current * isq::duration};
    inline constexpr auto     electric_charge = defined_by<electric_charge_def>;
    inline constexpr kind_def electric_potential_def{"electric_potential",
                                                     isq::energy / (isq::electric_current * isq::duration)};
    inline constexpr auto     electric_potential = defined_by<electric_potential_def>;
    inline constexpr kind_def voltage_def{"voltage", isq::electric_potential};
    inline constexpr auto     voltage = defined_by<voltage_def>;
    inline constexpr kind_def capacitance_def{"capacitance",
                                              isq::electric_current * isq::duration / isq::electric_potential};
    inline constexpr auto     capacitance = defined_by<capacitance_def>;

    inline constexpr kind_def impedance_def{"impedance", isq::electric_potential / isq::electric_current};
    inline constexpr auto     impedance = defined_by<impedance_def>;
    inline constexpr kind_def resistance_def{"resistance", isq::impedance,
                                             {.recipe = isq::voltage / isq::electric_current}};
    inline constexpr auto     resistance = defined_by<resistance_def>;
    inline constexpr kind_def admittance_def{"admittance", inverse(isq::impedance)};
    inline constexpr auto     admittance = defined_by<admittance_def>;
    inline constexpr kind_def conductance_def{"conductance", isq::admittance, {.recipe = inverse(isq::resistance)}};
    inline constexpr auto     conductance = defined_by<conductance_def>;

    inline constexpr kind_def magnetic_flux_density_def{"magnetic_flux_density",
                                                        isq::mass / (isq::electric_current * pow<2>(isq::duration))};
    inline constexpr auto     magnetic_flux_density = defined_by<magnetic_flux_density_def>;
    inline constexpr kind_def magnetic_flux_def{"magnetic_flux", isq::magnetic_flux_density * isq::area};
    inline constexpr auto     magnetic_flux = defined_by<magnetic_flux_def>;
    inline constexpr kind_def inductance_def{"inductance", isq::magnetic_flux / isq::electric_current};
    inline constexpr auto     inductance = defined_by<inductance_def>;
    inline constexpr kind_def electric_power_def{"electric_power", isq::power};
    inline constexpr auto     electric_power = defined_by<electric_power_def>;

    // Light (ISO 80000-7), photopic vision.
    inline constexpr kind_def luminous_flux_def{"luminous_flux", isq::luminous_intensity * isq::solid_angular_measure};
    inline constexpr auto     luminous_flux = defined_by<luminous_flux_def>;
    inline constexpr kind_def illuminance_def{"illuminance", isq::luminous_flux / isq::area};
    inline constexpr auto     illuminance = defined_by<illuminance_def>;

    // Physical chemistry and ionizing radiation (ISO 80000-9, -10).
    inline constexpr kind_def catalytic_activity_def{"catalytic_activity", isq::amount_of_substance / isq::duration};
    inline constexpr auto     catalytic_activity = defined_by<catalytic_activity_def>;
    inline constexpr kind_def activity_def{"activity", inverse(isq::duration)};
    inline constexpr auto     activity = defined_by<activity_def>;
    inline constexpr kind_def absorbed_dose_def{"absorbed_dose", isq::energy / isq::mass};
    inline constexpr auto     absorbed_dose = defined_by<absorbed_dose_def>;
    inline constexpr kind_def ionizing_radiation_quality_factor_def{"ionizing_radiation_quality_factor",
                                                                    isq::dimensionless};
    inline constexpr auto     ionizing_radiation_quality_factor = defined_by<ionizing_radiation_quality_factor_def>;
    inline constexpr kind_def dose_equivalent_def{"dose_equivalent",
                                                  isq::absorbed_dose * isq::ionizing_radiation_quality_factor};
    inline constexpr auto     dose_equivalent = defined_by<dose_equivalent_def>;
  } // namespace isq

  // SI prefixes. Past 10^±18 a prefix needs a grid number past 64 bits.
  namespace si
  {
    inline constexpr prefix_t<-30> quecto{};
    inline constexpr prefix_t<-27> ronto{};
    inline constexpr prefix_t<-24> yocto{};
    inline constexpr prefix_t<-21> zepto{};
    inline constexpr prefix_t<-18> atto{};
    inline constexpr prefix_t<-15> femto{};
    inline constexpr prefix_t<-12> pico{};
    inline constexpr prefix_t<-9>  nano{};
    inline constexpr prefix_t<-6>  micro{};
    inline constexpr prefix_t<-3>  milli{};
    inline constexpr prefix_t<-2>  centi{};
    inline constexpr prefix_t<-1>  deci{};
    inline constexpr prefix_t<1>   deca{};
    inline constexpr prefix_t<2>   hecto{};
    inline constexpr prefix_t<3>   kilo{};
    inline constexpr prefix_t<6>   mega{};
    inline constexpr prefix_t<9>   giga{};
    inline constexpr prefix_t<12>  tera{};
    inline constexpr prefix_t<15>  peta{};
    inline constexpr prefix_t<18>  exa{};
    inline constexpr prefix_t<21>  zetta{};
    inline constexpr prefix_t<24>  yotta{};
    inline constexpr prefix_t<27>  ronna{};
    inline constexpr prefix_t<30>  quetta{};

    // SI base units.
    inline constexpr unit_def second_def{"s", isq::duration};
    inline constexpr auto     second = defined_by<second_def>;
    inline constexpr unit_def metre_def{"m", isq::length};
    inline constexpr auto     metre = defined_by<metre_def>;
    // (The gram is 1/1000 of the coherent unit of mass, which the kilogram names.)
    inline constexpr unit_def gram_def{"g", detail::mag<0.001_g>, isq::mass};
    inline constexpr auto     gram = defined_by<gram_def>;
    inline constexpr auto kilogram = kilo(gram);

    inline constexpr unit_def ampere_def{"A", isq::electric_current};
    inline constexpr auto     ampere = defined_by<ampere_def>;
    inline constexpr origin_def absolute_zero_def{"absolute_zero", isq::thermodynamic_temperature};
    inline constexpr auto       absolute_zero = defined_by<absolute_zero_def>;
    inline constexpr unit_def kelvin_def{"K", isq::thermodynamic_temperature, {.origin = si::absolute_zero}};
    inline constexpr auto     kelvin = defined_by<kelvin_def>;
    inline constexpr origin_def ice_point_def{"ice_point", &si::absolute_zero_def, 273.15_g};
    inline constexpr auto       ice_point = defined_by<ice_point_def>;
    inline constexpr unit_def mole_def{"mol", isq::amount_of_substance};
    inline constexpr auto     mole = defined_by<mole_def>;
    inline constexpr unit_def candela_def{"cd", isq::luminous_intensity};
    inline constexpr auto     candela = defined_by<candela_def>;

    // SI derived units with special names.
    inline constexpr unit_def radian_def{"rad", isq::angular_measure};
    inline constexpr auto     radian = defined_by<radian_def>;
    inline constexpr unit_def steradian_def{"sr", isq::solid_angular_measure};
    inline constexpr auto     steradian = defined_by<steradian_def>;
    inline constexpr unit_def hertz_def{"Hz", isq::frequency};
    inline constexpr auto     hertz = defined_by<hertz_def>;
    inline constexpr unit_def newton_def{"N", isq::force};
    inline constexpr auto     newton = defined_by<newton_def>;
    inline constexpr unit_def pascal_def{"Pa", isq::pressure};
    inline constexpr auto     pascal = defined_by<pascal_def>;
    inline constexpr unit_def joule_def{"J", isq::energy};
    inline constexpr auto     joule = defined_by<joule_def>;
    inline constexpr unit_def watt_def{"W", detail::mag<1>, detail::si_dimension({.L = 2, .M = 1, .T = -3})};
    inline constexpr auto     watt = defined_by<watt_def>;
    inline constexpr unit_def coulomb_def{"C", detail::mag<1>, detail::si_dimension({.T = 1, .I = 1})};
    inline constexpr auto     coulomb = defined_by<coulomb_def>;
    inline constexpr unit_def volt_def{"V", isq::electric_potential};
    inline constexpr auto     volt = defined_by<volt_def>;
    inline constexpr unit_def farad_def{"F", isq::capacitance};
    inline constexpr auto     farad = defined_by<farad_def>;
    inline constexpr unit_def ohm_def{"Ω", isq::impedance, {.ascii = "ohm"}};
    inline constexpr auto     ohm = defined_by<ohm_def>;
    inline constexpr unit_def siemens_def{"S", isq::admittance};
    inline constexpr auto     siemens = defined_by<siemens_def>;
    inline constexpr unit_def weber_def{"Wb", detail::mag<1>,
                                        detail::si_dimension({.L = 2, .M = 1, .T = -2, .I = -1})};
    inline constexpr auto     weber = defined_by<weber_def>;
    inline constexpr unit_def tesla_def{"T", isq::magnetic_flux_density};
    inline constexpr auto     tesla = defined_by<tesla_def>;
    inline constexpr unit_def henry_def{"H", detail::mag<1>,
                                        detail::si_dimension({.L = 2, .M = 1, .T = -2, .I = -2})};
    inline constexpr auto     henry = defined_by<henry_def>;
    inline constexpr unit_def degree_Celsius_def{"℃", isq::thermodynamic_temperature,
                                                 {.ascii = "deg_C", .origin = si::ice_point}};
    inline constexpr auto     degree_Celsius = defined_by<degree_Celsius_def>;
    inline constexpr unit_def lumen_def{"lm", isq::luminous_flux};
    inline constexpr auto     lumen = defined_by<lumen_def>;
    inline constexpr unit_def lux_def{"lx", isq::illuminance};
    inline constexpr auto     lux = defined_by<lux_def>;
    inline constexpr unit_def becquerel_def{"Bq", isq::activity};
    inline constexpr auto     becquerel = defined_by<becquerel_def>;
    inline constexpr unit_def gray_def{"Gy", isq::absorbed_dose};
    inline constexpr auto     gray = defined_by<gray_def>;
    inline constexpr unit_def sievert_def{"Sv", isq::dose_equivalent};
    inline constexpr auto     sievert = defined_by<sievert_def>;
    inline constexpr unit_def katal_def{"kat", isq::catalytic_activity};
    inline constexpr auto     katal = defined_by<katal_def>;

    // Non-SI units accepted for use with the SI.
    inline constexpr unit_def minute_def{"min", detail::mag<60>, isq::duration};
    inline constexpr auto     minute = defined_by<minute_def>;
    inline constexpr unit_def hour_def{"h", detail::mag<3600>, isq::duration}; // 60 min
    inline constexpr auto     hour = defined_by<hour_def>;
    inline constexpr unit_def day_def{"d", detail::mag<86400>, isq::duration}; // 24 h
    inline constexpr auto     day = defined_by<day_def>;
    inline constexpr unit_def astronomical_unit_def{"au", detail::mag<149'597'870'700>, isq::length};
    inline constexpr auto     astronomical_unit = defined_by<astronomical_unit_def>;
    inline constexpr unit_def degree_def{"°", detail::mag<1_g / 180_g> * detail::mag_pi, isq::angular_measure,
                                         {.ascii = "deg", .space_before = false}};
    inline constexpr auto     degree = defined_by<degree_def>;
    inline constexpr unit_def arcminute_def{"′", detail::mag<1_g / 10800_g> * detail::mag_pi,
                                            isq::angular_measure, {.ascii = "arcmin", .space_before = false}}; // °/60
    inline constexpr auto     arcminute = defined_by<arcminute_def>;
    inline constexpr unit_def arcsecond_def{"″", detail::mag<1_g / 648000_g> * detail::mag_pi,
                                            isq::angular_measure, {.ascii = "arcsec", .space_before = false}}; // ′/60
    inline constexpr auto     arcsecond = defined_by<arcsecond_def>;
    inline constexpr unit_def are_def{"a", detail::mag<100>, detail::si_dimension({.L = 2})};
    inline constexpr auto     are = defined_by<are_def>;
    inline constexpr unit_def litre_def{"L", detail::mag<0.001_g>, detail::si_dimension({.L = 3})};
    inline constexpr auto     litre = defined_by<litre_def>;
    inline constexpr unit_def tonne_def{"t", detail::mag<1000>, isq::mass};
    inline constexpr auto     tonne = defined_by<tonne_def>;
    inline constexpr auto hectare = hecto(are);

    inline constexpr unit_def dalton_def{"Da", detail::mag<1.66053906892e-27_g>, isq::mass}; // CODATA 2022
    inline constexpr auto     dalton = defined_by<dalton_def>;
    inline constexpr unit_def electronvolt_def{"eV", detail::mag<1.602176634e-19_g>, isq::energy};
    inline constexpr auto     electronvolt = defined_by<electronvolt_def>;
  } // namespace si

  // Scaled dimensionless units, as in mp-units: 8 % is the number 2/25.
  inline constexpr unit_def percent_def{"%", detail::mag<0.01_g>, dim_one};
  inline constexpr auto     percent = defined_by<percent_def>;
  inline constexpr unit_def per_mille_def{"‰", detail::mag<0.001_g>, dim_one, {.ascii = "permille"}};
  inline constexpr auto     per_mille = defined_by<per_mille_def>;

} // namespace q::units

// The catalog's units, kinds and origins, read once here after the catalog: a quantity type's unit, kind and origin
// are looked up here first (units/detail/unit_key.hpp), so a type of the catalog's searches nothing else.
// Its tags are in q::units itself (percent, per_mille), q::units::isq and q::units::si; <q/units/constants.hpp>
// adds the tables of q::units::si2019 and q::units::codata2022 after it.
namespace q::detail::catalog_index
{
  // The units (each with its prefix), kinds and origins of the tags in q::units (not in its namespaces),
  // q::units::isq and q::units::si, each once, in the order the walk over them finds them
  // (collect_tags(^^q::units, t, false, false), then collect_tags(^^q::units::isq, t), then
  // collect_tags(^^q::units::si, t)). Written out: that walk by reflection took about 0.1 s of every translation unit
  // that includes <q/units.hpp>. tests/units_catalog.test.cpp walks the namespaces and checks this list against what
  // it finds, entry by entry, so a tag added to the catalog is added here too.
  consteval tag_vectors catalog_tags()
  {
    const auto u = [](const unit_def& d, int prefix = 0)
    {
      return detail::unit_atom{&d, static_cast<std::int8_t>(prefix), 1};
    };
    return {.Units   = {u(percent_def), u(per_mille_def), u(si::second_def), u(si::metre_def), u(si::gram_def),
                        u(si::gram_def, 3), u(si::ampere_def), u(si::kelvin_def), u(si::mole_def), u(si::candela_def),
                        u(si::radian_def), u(si::steradian_def), u(si::hertz_def), u(si::newton_def), u(si::pascal_def),
                        u(si::joule_def), u(si::watt_def), u(si::coulomb_def), u(si::volt_def), u(si::farad_def),
                        u(si::ohm_def), u(si::siemens_def), u(si::weber_def), u(si::tesla_def), u(si::henry_def),
                        u(si::degree_Celsius_def), u(si::lumen_def), u(si::lux_def), u(si::becquerel_def),
                        u(si::gray_def), u(si::sievert_def), u(si::katal_def), u(si::minute_def), u(si::hour_def),
                        u(si::day_def), u(si::astronomical_unit_def), u(si::degree_def), u(si::arcminute_def),
                        u(si::arcsecond_def), u(si::are_def), u(si::litre_def), u(si::tonne_def), u(si::are_def, 2),
                        u(si::dalton_def), u(si::electronvolt_def)},
            .Kinds   = {&isq::dimensionless_def, &isq::length_def, &isq::mass_def, &isq::duration_def,
                        &isq::electric_current_def, &isq::thermodynamic_temperature_def, &isq::amount_of_substance_def,
                        &isq::luminous_intensity_def, &isq::width_def, &isq::thickness_def, &isq::diameter_def,
                        &isq::radius_def, &isq::altitude_def, &isq::height_def, &isq::path_length_def,
                        &isq::arc_length_def, &isq::distance_def, &isq::radial_distance_def, &isq::wavelength_def,
                        &isq::displacement_def, &isq::position_vector_def, &isq::area_def, &isq::volume_def,
                        &isq::angular_measure_def, &isq::rotational_displacement_def, &isq::phase_angle_def,
                        &isq::solid_angular_measure_def, &isq::period_duration_def, &isq::time_constant_def,
                        &isq::speed_def, &isq::velocity_def, &isq::acceleration_def,
                        &isq::acceleration_of_free_fall_def, &isq::angular_velocity_def, &isq::angular_acceleration_def,
                        &isq::frequency_def, &isq::rotation_def, &isq::rotational_frequency_def,
                        &isq::angular_frequency_def, &isq::mass_density_def, &isq::momentum_def, &isq::force_def,
                        &isq::weight_def, &isq::impulse_def, &isq::moment_of_force_def, &isq::torque_def,
                        &isq::pressure_def, &isq::gauge_pressure_def, &isq::energy_def, &isq::mechanical_work_def,
                        &isq::mechanical_energy_def, &isq::potential_energy_def, &isq::kinetic_energy_def,
                        &isq::power_def, &isq::mechanical_power_def, &isq::action_def, &isq::mass_flow_rate_def,
                        &isq::volume_flow_rate_def, &isq::internal_energy_def, &isq::heat_def, &isq::enthalpy_def,
                        &isq::heat_capacity_def, &isq::entropy_def, &isq::heat_flow_rate_def, &isq::electric_charge_def,
                        &isq::electric_potential_def, &isq::voltage_def, &isq::capacitance_def, &isq::impedance_def,
                        &isq::resistance_def, &isq::admittance_def, &isq::conductance_def,
                        &isq::magnetic_flux_density_def, &isq::magnetic_flux_def, &isq::inductance_def,
                        &isq::electric_power_def, &isq::luminous_flux_def, &isq::illuminance_def,
                        &isq::catalytic_activity_def, &isq::activity_def, &isq::absorbed_dose_def,
                        &isq::ionizing_radiation_quality_factor_def, &isq::dose_equivalent_def},
            .Origins = {&si::absolute_zero_def, &si::ice_point_def}};
  }

  // The widely used prefixed units, which a quantity's text names by their symbols (km, ms, kHz, mV). No other
  // prefix is read into a symbol: a prefixed unit of your own is named by a tag of it
  // (inline constexpr auto kftm = si::kilo(ftm)).
  // (Appended as they are: none is among catalog_tags(), which the test checks; tag_vectors::add would compare each
  // with every unit there, a third of the table's cost.)
  consteval void add_prefixed(tag_vectors& t, const unit_def& u, std::initializer_list<int> powers)
  {
    for (const int p : powers)
      t.Units.push_back(detail::unit_atom{&u, static_cast<std::int8_t>(p), 1});
  }

  inline constexpr catalog_sets table = []
  {
    tag_vectors tags{catalog_tags()};
    add_prefixed(tags, si::metre_def, {3, -2, -3, -6, -9, -12});
    add_prefixed(tags, si::gram_def, {-3, -6, -9});
    add_prefixed(tags, si::second_def, {-3, -6, -9, -12});
    add_prefixed(tags, si::litre_def, {-1, -2, -3, -6});
    add_prefixed(tags, si::hertz_def, {3, 6, 9, 12});
    add_prefixed(tags, si::watt_def, {-6, -3, 3, 6, 9});
    add_prefixed(tags, si::volt_def, {-6, -3, 3, 6});
    add_prefixed(tags, si::ampere_def, {-9, -6, -3, 3});
    add_prefixed(tags, si::ohm_def, {-3, 3, 6});
    add_prefixed(tags, si::siemens_def, {-6, -3});
    add_prefixed(tags, si::farad_def, {-12, -9, -6, -3});
    add_prefixed(tags, si::henry_def, {-9, -6, -3});
    add_prefixed(tags, si::newton_def, {-3, 3, 6});
    add_prefixed(tags, si::joule_def, {3, 6, 9});
    add_prefixed(tags, si::pascal_def, {2, 3, 6, 9});
    add_prefixed(tags, si::coulomb_def, {-9, -6, -3});
    add_prefixed(tags, si::mole_def, {-9, -6, -3});
    add_prefixed(tags, si::kelvin_def, {-3});
    add_prefixed(tags, si::becquerel_def, {3, 6, 9});
    add_prefixed(tags, si::gray_def, {-3});
    add_prefixed(tags, si::sievert_def, {-6, -3});
    add_prefixed(tags, si::tesla_def, {-9, -6, -3});
    add_prefixed(tags, si::radian_def, {-6, -3});
    add_prefixed(tags, si::electronvolt_def, {3, 6, 9, 12});
    return intern_tags(tags);
  }();
} // namespace q::detail::catalog_index

#endif // LIBQ_UNITS_SYSTEMS_HPP
