// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_UNITS_CONSTANTS_HPP
#define LIBQ_UNITS_CONSTANTS_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>
#include <q/units.hpp>

// units/constants.hpp: physical constants in q::constants, quantities of their ISQ kind, each the number 1 of the
// constant's own unit, so products stay exact and .in(u) gives the SI number.
// The mathematical constants (pi, e, …) are in <q/math/constants.hpp>, without units.
//
// Exact: the SI 2019 defining constants and what follows from them (ħ, R, F, K_J, R_K, G₀, Φ₀, σ, c₁, c₂),
// standard gravity and the standard atmosphere.
// Measured: the CODATA 2022 recommended values (codata2022::), held exactly as published;
// their uncertainty is not represented.
namespace q
{
  // The defining constants of the SI (2019) and standard gravity, as units:
  // 1_q * si2019::speed_of_light_in_vacuum is c, exactly, and .in(m/s) gives its number.
  // h, e, k and N_A need grid numbers past 64 bits.
  // Each is given by its magnitude and dimension, which forms no unit to define it (tests/units_catalog.test.cpp
  // checks each against its definition by other units).
  namespace units::si2019
  {
    inline constexpr unit_def hyperfine_structure_transition_frequency_of_cs_def{
      "Δν_Cs", detail::mag<9'192'631'770>, isq::frequency, {.ascii = "dv_Cs"}};
    inline constexpr auto     hyperfine_structure_transition_frequency_of_cs =
      defined_by<hyperfine_structure_transition_frequency_of_cs_def>;
    inline constexpr unit_def speed_of_light_in_vacuum_def{
      "c", detail::mag<299'792'458>, detail::si_dimension({.L = 1, .T = -1}), {.ascii = "c_0"}}; // (c is a cent's)
    inline constexpr auto     speed_of_light_in_vacuum = defined_by<speed_of_light_in_vacuum_def>;
    inline constexpr unit_def luminous_efficacy_def{
      "K_cd", detail::mag<683>, detail::si_dimension({.L = -2, .M = -1, .T = 3, .J = 1})}; // lm/W
    inline constexpr auto     luminous_efficacy = defined_by<luminous_efficacy_def>;
    inline constexpr unit_def standard_gravity_def{
      "g₀", detail::mag<980665_g / 100000_g>, detail::si_dimension({.L = 1, .T = -2}), {.ascii = "g_0"}};
    inline constexpr auto     standard_gravity = defined_by<standard_gravity_def>;
    inline constexpr unit_def planck_constant_def{
      "h", detail::mag<6.62607015e-34_g>, detail::si_dimension({.L = 2, .M = 1, .T = -1}), {.ascii = "h_P"}}; // J·s
    inline constexpr auto     planck_constant = defined_by<planck_constant_def>;
    inline constexpr unit_def elementary_charge_def{
      "e", detail::mag<1.602176634e-19_g>, detail::si_dimension({.T = 1, .I = 1})}; // C
    inline constexpr auto     elementary_charge = defined_by<elementary_charge_def>;
    inline constexpr unit_def boltzmann_constant_def{
      "k", detail::mag<1.380649e-23_g>, detail::si_dimension({.L = 2, .M = 1, .T = -2, .Th = -1}),
      {.ascii = "k_B"}}; // J/K (k is a quaternion's)
    inline constexpr auto     boltzmann_constant = defined_by<boltzmann_constant_def>;
    inline constexpr unit_def avogadro_constant_def{
      "N_A", detail::mag<6.02214076e23_g>, detail::si_dimension({.N = -1})}; // 1/mol
    inline constexpr auto     avogadro_constant = defined_by<avogadro_constant_def>;
  } // namespace units::si2019

  // Read once here, so that the constants below read these symbols in their texts: after the catalog's table
  // (units/systems.hpp), whose prefixes c, e and k they would otherwise be read as.
  namespace detail::catalog_index
  {
    inline constexpr catalog_sets si2019_table = []
    {
      tag_vectors tags;
      collect_tags(^^q::units::si2019, tags);
      return intern_tags(tags);
    }();
  } // namespace detail::catalog_index

  // The constants' units. Each is a named unit whose magnitude is the constant, in the namespace of its source,
  // after si2019's defining constants (in q::units, where a text reads them). One that follows from the defining
  // constants is written out, its exact magnitude (a rational times a power of π) and its dimension, with its formula
  // beside it: as a formula, σ alone took 0.15 s of every translation unit with this header.
  // tests/units_catalog.test.cpp defines each by its formula and checks every field.
  namespace units::si2019
  {
    inline constexpr unit_def standard_atmosphere_def{"atm", detail::mag<101'325>, isq::pressure};
    inline constexpr auto     standard_atmosphere = defined_by<standard_atmosphere_def>;
    inline constexpr unit_def reduced_planck_constant_def{
      "ħ", detail::mag_t<magnitude{3.313035075e-34_g, -1}>{}, planck_constant_def.Dim, {.ascii = "hbar"}}; // h/(2π)
    inline constexpr auto     reduced_planck_constant = defined_by<reduced_planck_constant_def>;
    inline constexpr unit_def molar_gas_constant_def{
      "R", detail::mag<8.31446261815324_g>,
      detail::si_dimension({.L = 2, .M = 1, .T = -2, .Th = -1, .N = -1})}; // N_A·k
    inline constexpr auto     molar_gas_constant = defined_by<molar_gas_constant_def>;
    inline constexpr unit_def faraday_constant_def{
      "F", detail::mag<96485.3321233100184_g>, detail::si_dimension({.T = 1, .I = 1, .N = -1}),
      {.ascii = "F_Faraday"}}; // N_A·e (F is the farad)
    inline constexpr auto     faraday_constant = defined_by<faraday_constant_def>;
    inline constexpr unit_def josephson_constant_def{
      "K_J", detail::mag<2136235512e13_g / 44173801_g>,
      detail::si_dimension({.L = -2, .M = -1, .T = 2, .I = 1})}; // 2e/h
    inline constexpr auto     josephson_constant = defined_by<josephson_constant_def>;
    inline constexpr unit_def von_klitzing_constant_def{
      "R_K", detail::mag<5521725125e12_g / 213914163877964163_g>,
      detail::si_dimension({.L = 2, .M = 1, .T = -3, .I = -2})}; // h/e²
    inline constexpr auto     von_klitzing_constant = defined_by<von_klitzing_constant_def>;
    inline constexpr unit_def conductance_quantum_def{
      "G₀", detail::mag<213914163877964163_g / 27608625625e11_g>,
      detail::si_dimension({.L = -2, .M = -1, .T = 3, .I = 2}), {.ascii = "G_0"}}; // 2e²/h
    inline constexpr auto     conductance_quantum = defined_by<conductance_quantum_def>;
    inline constexpr unit_def magnetic_flux_quantum_def{
      "Φ₀", detail::mag<44173801_g / 2136235512e13_g>, detail::si_dimension({.L = 2, .M = 1, .T = -2, .I = -1}),
      {.ascii = "Phi_0"}}; // h/(2e)
    inline constexpr auto     magnetic_flux_quantum = defined_by<magnetic_flux_quantum_def>;
    inline constexpr unit_def stefan_boltzmann_constant_def{
      "σ", detail::mag_t<magnitude{5454781984210512994952e6_g / 29438455734650141042413712126365436049_g, 5}>{},
      detail::si_dimension({.M = 1, .T = -3, .Th = -4}), {.ascii = "sigma"}}; // 2π⁵k⁴/(15h³c²)
    inline constexpr auto     stefan_boltzmann_constant = defined_by<stefan_boltzmann_constant_def>;
    inline constexpr unit_def first_radiation_constant_def{
      "c₁", detail::mag_t<magnitude{1.1910429723971884140794892e-16_g, 1}>{},
      detail::si_dimension({.L = 4, .M = 1, .T = -3}), {.ascii = "c_1"}}; // 2πhc²
    inline constexpr auto     first_radiation_constant = defined_by<first_radiation_constant_def>;
    inline constexpr unit_def second_radiation_constant_def{
      "c₂", detail::mag<272115870842319_g / 18913e12_g>, detail::si_dimension({.L = 1, .Th = 1}),
      {.ascii = "c_2"}}; // hc/k
    inline constexpr auto     second_radiation_constant = defined_by<second_radiation_constant_def>;
  } // namespace units::si2019

  // CODATA 2022 recommended values (Mohr et al., Rev. Mod. Phys. 97, 025002).
  namespace units::codata2022
  {
    inline constexpr unit_def gravitational_constant_def{
      "G", detail::mag<6.67430e-11_g>, detail::si_dimension({.L = 3, .M = -1, .T = -2})}; // N·m²/kg²
    inline constexpr auto     gravitational_constant = defined_by<gravitational_constant_def>;
    inline constexpr unit_def fine_structure_constant_def{
      "α", detail::mag<7.2973525643e-3_g>, dim_one, {.ascii = "alpha"}};
    inline constexpr auto     fine_structure_constant = defined_by<fine_structure_constant_def>;
    inline constexpr unit_def rydberg_constant_def{
      "R_∞", detail::mag<10'973'731.568157_g>, detail::si_dimension({.L = -1}), {.ascii = "R_inf"}}; // 1/m
    inline constexpr auto     rydberg_constant = defined_by<rydberg_constant_def>;
    inline constexpr unit_def vacuum_magnetic_permeability_def{
      "μ₀", detail::mag<1.25663706127e-6_g>, detail::si_dimension({.L = 1, .M = 1, .T = -2, .I = -2}),
      {.ascii = "mu_0"}}; // N/A²
    inline constexpr auto     vacuum_magnetic_permeability = defined_by<vacuum_magnetic_permeability_def>;
    inline constexpr unit_def characteristic_impedance_of_vacuum_def{
      "Z₀", detail::mag<376.730313412_g>, isq::impedance, {.ascii = "Z_0"}};
    inline constexpr auto     characteristic_impedance_of_vacuum = defined_by<characteristic_impedance_of_vacuum_def>;
    inline constexpr unit_def electron_mass_def{"m_e", detail::mag<9.1093837139e-31_g>, isq::mass};
    inline constexpr auto     electron_mass = defined_by<electron_mass_def>;
    inline constexpr unit_def proton_mass_def{"m_p", detail::mag<1.67262192595e-27_g>, isq::mass};
    inline constexpr auto     proton_mass = defined_by<proton_mass_def>;
    inline constexpr unit_def neutron_mass_def{"m_n", detail::mag<1.67492750056e-27_g>, isq::mass};
    inline constexpr auto     neutron_mass = defined_by<neutron_mass_def>;
    inline constexpr unit_def atomic_mass_constant_def{"m_u", detail::mag<1.66053906892e-27_g>, isq::mass};
    inline constexpr auto     atomic_mass_constant = defined_by<atomic_mass_constant_def>;
    inline constexpr unit_def bohr_radius_def{"a₀", detail::mag<5.29177210544e-11_g>, isq::length, {.ascii = "a_0"}};
    inline constexpr auto     bohr_radius = defined_by<bohr_radius_def>;
    inline constexpr unit_def vacuum_electric_permittivity_def{
      "ε₀", detail::mag<8.8541878188e-12_g>, detail::si_dimension({.L = -3, .M = -1, .T = 4, .I = 2}),
      {.ascii = "epsilon_0"}}; // F/m
    inline constexpr auto     vacuum_electric_permittivity = defined_by<vacuum_electric_permittivity_def>;
  } // namespace units::codata2022

  // The constants declared here, read once after them (before any quantity of them is formed), after the catalog's
  // tables (units/detail/unit_key.hpp).
  namespace detail::catalog_index
  {
    inline constexpr catalog_sets constants_table = []
    {
      tag_vectors tags;
      collect_tags(^^q::units::si2019, tags);
      collect_tags(^^q::units::codata2022, tags);
      return intern_tags(tags);
    }();
  } // namespace detail::catalog_index

  // The constants as quantities: the number 1 of the constant's unit, under its ISQ kind where the kind is
  // unambiguous.
  namespace constants
  {
    // SI 2019 defining constants, standard gravity and the standard atmosphere.
    inline constexpr auto hyperfine_structure_transition_frequency_of_cs =
      1_q * isq::frequency[si2019::hyperfine_structure_transition_frequency_of_cs];
    inline constexpr auto speed_of_light_in_vacuum = 1_q * isq::speed[si2019::speed_of_light_in_vacuum];
    inline constexpr auto luminous_efficacy = 1_q * si2019::luminous_efficacy;
    inline constexpr auto standard_gravity = 1_q * isq::acceleration_of_free_fall[si2019::standard_gravity];
    inline constexpr auto standard_atmosphere = 1_q * isq::pressure[si2019::standard_atmosphere];
    inline constexpr auto planck_constant = 1_q * isq::action[si2019::planck_constant];
    inline constexpr auto reduced_planck_constant = 1_q * isq::action[si2019::reduced_planck_constant];
    inline constexpr auto elementary_charge = 1_q * isq::electric_charge[si2019::elementary_charge];
    inline constexpr auto boltzmann_constant = 1_q * si2019::boltzmann_constant;
    inline constexpr auto avogadro_constant = 1_q * si2019::avogadro_constant;
    inline constexpr auto molar_gas_constant = 1_q * si2019::molar_gas_constant;
    inline constexpr auto faraday_constant = 1_q * si2019::faraday_constant;
    inline constexpr auto josephson_constant = 1_q * si2019::josephson_constant;
    inline constexpr auto von_klitzing_constant = 1_q * isq::resistance[si2019::von_klitzing_constant];
    inline constexpr auto conductance_quantum = 1_q * isq::conductance[si2019::conductance_quantum];
    inline constexpr auto magnetic_flux_quantum = 1_q * isq::magnetic_flux[si2019::magnetic_flux_quantum];

    inline constexpr auto stefan_boltzmann_constant = 1_q * si2019::stefan_boltzmann_constant;
    inline constexpr auto first_radiation_constant = 1_q * si2019::first_radiation_constant;
    inline constexpr auto second_radiation_constant = 1_q * si2019::second_radiation_constant;

    // CODATA 2022 recommended values.
    inline constexpr auto gravitational_constant = 1_q * codata2022::gravitational_constant;
    inline constexpr auto fine_structure_constant = 1_q * codata2022::fine_structure_constant;
    inline constexpr auto rydberg_constant = 1_q * codata2022::rydberg_constant;
    inline constexpr auto vacuum_magnetic_permeability = 1_q * codata2022::vacuum_magnetic_permeability;
    inline constexpr auto characteristic_impedance_of_vacuum =
      1_q * isq::impedance[codata2022::characteristic_impedance_of_vacuum];
    inline constexpr auto electron_mass = 1_q * isq::mass[codata2022::electron_mass];
    inline constexpr auto proton_mass = 1_q * isq::mass[codata2022::proton_mass];
    inline constexpr auto neutron_mass = 1_q * isq::mass[codata2022::neutron_mass];
    inline constexpr auto atomic_mass_constant = 1_q * isq::mass[codata2022::atomic_mass_constant];
    inline constexpr auto bohr_radius = 1_q * isq::radius[codata2022::bohr_radius];
    inline constexpr auto vacuum_electric_permittivity = 1_q * codata2022::vacuum_electric_permittivity;
  } // namespace constants

} // namespace q

#endif // LIBQ_UNITS_CONSTANTS_HPP
