// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The catalog gives each unit by its magnitude and its kind or dimension (units/systems.hpp, units/constants.hpp,
// units/international.hpp), which forms no unit to define one. Here each entry is defined as it was before, by other
// units (si::kilogram * si::metre / square(si::second), 1_g / 3_g * international::yard), and every field of the two
// must be the same: symbols, dimension, magnitude, kind, origin and the space before the symbol.

#include <q/units.hpp>
#include <q/units/constants.hpp>
#include <q/units/international.hpp>

#include <gtest/gtest.h>

namespace q::units::by_other_units
{
    // Every field of a definition (detail::same leaves out the space before a unit's symbol).
    consteval bool same_unit(const unit_def& a, const unit_def& b)
    {
        return q::detail::same(&a, &b) && a.SpaceBefore == b.SpaceBefore;
    }
    consteval bool same_origin(const origin_def& a, const origin_def& b) { return q::detail::same(&a, &b); }

    // The definitions by other units.
    inline constexpr unit_def si_second{"s", isq::duration};
    inline constexpr unit_def si_metre{"m", isq::length};
    inline constexpr unit_def si_gram{"g", detail::mag<1_g / 1000_g>, isq::mass};
    inline constexpr unit_def si_ampere{"A", isq::electric_current};
    inline constexpr origin_def si_absolute_zero{"absolute_zero", isq::thermodynamic_temperature};
    inline constexpr unit_def si_kelvin{"K", isq::thermodynamic_temperature, {.origin = si::absolute_zero}};
    inline constexpr origin_def si_ice_point{"ice_point", si::absolute_zero + 273.15_q * si::kelvin};
    inline constexpr unit_def si_mole{"mol", isq::amount_of_substance};
    inline constexpr unit_def si_candela{"cd", isq::luminous_intensity};
    inline constexpr unit_def si_radian{"rad", si::metre / si::metre, {.kind = isq::angular_measure}};
    inline constexpr unit_def si_steradian{
        "sr", square(si::metre) / square(si::metre), {.kind = isq::solid_angular_measure}};
    inline constexpr unit_def si_hertz{"Hz", one / si::second, {.kind = isq::frequency}};
    inline constexpr unit_def si_newton{"N", si::kilogram * si::metre / square(si::second), {.kind = isq::force}};
    inline constexpr unit_def si_pascal{"Pa", si::newton / square(si::metre), {.kind = isq::pressure}};
    inline constexpr unit_def si_joule{"J", si::newton * si::metre, {.kind = isq::energy}};
    inline constexpr unit_def si_watt{"W", si::joule / si::second};
    inline constexpr unit_def si_coulomb{"C", si::ampere * si::second};
    inline constexpr unit_def si_volt{"V", si::watt / si::ampere, {.kind = isq::electric_potential}};
    inline constexpr unit_def si_farad{"F", si::coulomb / si::volt, {.kind = isq::capacitance}};
    inline constexpr unit_def si_ohm{"Ω", si::volt / si::ampere, {.ascii = "ohm", .kind = isq::impedance}};
    inline constexpr unit_def si_siemens{"S", one / si::ohm, {.kind = isq::admittance}};
    inline constexpr unit_def si_weber{"Wb", si::volt * si::second};
    inline constexpr unit_def si_tesla{"T", si::weber / square(si::metre), {.kind = isq::magnetic_flux_density}};
    inline constexpr unit_def si_henry{"H", si::weber / si::ampere};
    inline constexpr unit_def si_degree_Celsius{"℃", si::kelvin, {.ascii = "deg_C", .origin = si::ice_point}};
    inline constexpr unit_def si_lumen{"lm", si::candela * si::steradian, {.kind = isq::luminous_flux}};
    inline constexpr unit_def si_lux{"lx", si::lumen / square(si::metre), {.kind = isq::illuminance}};
    inline constexpr unit_def si_becquerel{"Bq", one / si::second, {.kind = isq::activity}};
    inline constexpr unit_def si_gray{"Gy", si::joule / si::kilogram, {.kind = isq::absorbed_dose}};
    inline constexpr unit_def si_sievert{"Sv", si::joule / si::kilogram, {.kind = isq::dose_equivalent}};
    inline constexpr unit_def si_katal{"kat", si::mole / si::second, {.kind = isq::catalytic_activity}};
    inline constexpr unit_def si_minute{"min", detail::mag<60> * si::second};
    inline constexpr unit_def si_hour{"h", detail::mag<60> * si::minute};
    inline constexpr unit_def si_day{"d", detail::mag<24> * si::hour};
    inline constexpr unit_def si_astronomical_unit{"au", detail::mag<149'597'870'700> * si::metre};
    inline constexpr unit_def si_degree{
        "°", detail::mag<1_g / 180_g> * detail::mag_pi * si::radian, {.ascii = "deg", .space_before = false}};
    inline constexpr unit_def si_arcminute{
        "′", detail::mag<1_g / 60_g> * si::degree, {.ascii = "arcmin", .space_before = false}};
    inline constexpr unit_def si_arcsecond{
        "″", detail::mag<1_g / 60_g> * si::arcminute, {.ascii = "arcsec", .space_before = false}};
    inline constexpr unit_def si_are{"a", detail::mag<100> * square(si::metre)};
    inline constexpr unit_def si_litre{"L", detail::mag<1_g / 1000_g> * cubic(si::metre)};
    inline constexpr unit_def si_tonne{"t", detail::mag<1000> * si::kilogram};
    inline constexpr unit_def si_dalton{"Da", detail::mag<1.66053906892e-27_g> * si::kilogram};
    inline constexpr unit_def si_electronvolt{"eV", detail::mag<1.602176634e-19_g> * si::joule};
    inline constexpr unit_def si2019_hyperfine_structure_transition_frequency_of_cs{
        "Δν_Cs", detail::mag<9'192'631'770> * si::hertz, {.ascii = "dv_Cs"}};
    inline constexpr unit_def si2019_speed_of_light_in_vacuum{
        "c", detail::mag<299'792'458> * (si::metre / si::second), {.ascii = "c_0"}};
    inline constexpr unit_def si2019_luminous_efficacy{"K_cd", detail::mag<683> * (si::lumen / si::watt)};
    inline constexpr unit_def si2019_standard_gravity{
        "g₀", detail::mag<980665_g / 100000_g> * (si::metre / square(si::second)), {.ascii = "g_0"}};
    inline constexpr unit_def si2019_planck_constant{
        "h", detail::mag<6.62607015e-34_g> * si::joule * si::second, {.ascii = "h_P"}};
    inline constexpr unit_def si2019_elementary_charge{"e", detail::mag<1.602176634e-19_g> * si::coulomb};
    inline constexpr unit_def si2019_boltzmann_constant{
        "k", detail::mag<1.380649e-23_g> * (si::joule / si::kelvin), {.ascii = "k_B"}};
    inline constexpr unit_def si2019_avogadro_constant{"N_A", detail::mag<6.02214076e23_g> / si::mole};
    inline constexpr unit_def international_yard{"yd", detail::mag<9144_g / 10000_g> * si::metre};
    inline constexpr unit_def international_foot{"ft", detail::mag<1_g / 3_g> * international::yard};
    inline constexpr unit_def international_inch{"in", detail::mag<1_g / 12_g> * international::foot};
    inline constexpr unit_def international_mile{"mi", detail::mag<1760> * international::yard};
    inline constexpr unit_def international_nautical_mile{"nmi", detail::mag<1852> * si::metre};
    inline constexpr unit_def international_pound{"lb", detail::mag<45359237_g / 100000000_g> * si::kilogram};
    inline constexpr unit_def international_ounce{"oz", detail::mag<1_g / 16_g> * international::pound};
    inline constexpr unit_def international_pound_force{
        "lbf", detail::mag<980665_g / 100000_g> * (international::pound * si::metre / square(si::second))};
    inline constexpr unit_def international_knot{"kn", international::nautical_mile / si::hour};
    inline constexpr origin_def international_zeroth_degree_Fahrenheit{
        "zeroth_degree_Fahrenheit", si::absolute_zero + "45967/180"_q * si::kelvin};
    inline constexpr unit_def international_degree_Fahrenheit{
        "℉", detail::mag<5_g / 9_g> * si::kelvin,
        {.ascii = "deg_F", .origin = international::zeroth_degree_Fahrenheit}};
    inline constexpr unit_def percent{"%", detail::mag<0.01_g> * one};
    inline constexpr unit_def per_mille{"‰", detail::mag<0.001_g> * one, {.ascii = "permille"}};
    inline constexpr unit_def si2019_standard_atmosphere{"atm", detail::mag<101'325> * si::pascal};
    inline constexpr unit_def si2019_reduced_planck_constant{
        "ħ", si2019::planck_constant / (detail::mag<2> * detail::mag_pi), {.ascii = "hbar"}};
    inline constexpr unit_def si2019_molar_gas_constant{"R", si2019::avogadro_constant * si2019::boltzmann_constant};
    inline constexpr unit_def si2019_faraday_constant{
        "F", si2019::avogadro_constant * si2019::elementary_charge, {.ascii = "F_Faraday"}};
    inline constexpr unit_def si2019_josephson_constant{
        "K_J", detail::mag<2> * si2019::elementary_charge / si2019::planck_constant};
    inline constexpr unit_def si2019_von_klitzing_constant{
        "R_K", si2019::planck_constant / square(si2019::elementary_charge)};
    inline constexpr unit_def si2019_conductance_quantum{
        "G₀", detail::mag<2> * square(si2019::elementary_charge) / si2019::planck_constant, {.ascii = "G_0"}};
    inline constexpr unit_def si2019_magnetic_flux_quantum{
        "Φ₀", si2019::planck_constant / (detail::mag<2> * si2019::elementary_charge), {.ascii = "Phi_0"}};
    inline constexpr unit_def si2019_stefan_boltzmann_constant{
        "σ",
        detail::mag_t<magnitude{2, 5}>{} * square(square(si2019::boltzmann_constant))
            / (detail::mag<15> * cubic(si2019::planck_constant)
               * square(si2019::speed_of_light_in_vacuum)),
        {.ascii = "sigma"}};
    inline constexpr unit_def si2019_first_radiation_constant{
        "c₁", detail::mag<2> * detail::mag_pi * si2019::planck_constant * square(si2019::speed_of_light_in_vacuum),
        {.ascii = "c_1"}};
    inline constexpr unit_def si2019_second_radiation_constant{
        "c₂", si2019::planck_constant * si2019::speed_of_light_in_vacuum / si2019::boltzmann_constant,
        {.ascii = "c_2"}};
    inline constexpr unit_def codata2022_gravitational_constant{
        "G", detail::mag<6.67430e-11_g> * cubic(si::metre) / (si::kilogram * square(si::second))};
    inline constexpr unit_def codata2022_fine_structure_constant{
        "α", detail::mag<7.2973525643e-3_g> * one, {.ascii = "alpha"}};
    inline constexpr unit_def codata2022_rydberg_constant{
        "R_∞", detail::mag<10'973'731.568157_g> / si::metre, {.ascii = "R_inf"}};
    inline constexpr unit_def codata2022_vacuum_magnetic_permeability{
        "μ₀", detail::mag<1.25663706127e-6_g> * si::newton / square(si::ampere), {.ascii = "mu_0"}};
    inline constexpr unit_def codata2022_characteristic_impedance_of_vacuum{
        "Z₀", detail::mag<376.730313412_g> * si::ohm, {.ascii = "Z_0"}};
    inline constexpr unit_def codata2022_electron_mass{"m_e", detail::mag<9.1093837139e-31_g> * si::kilogram};
    inline constexpr unit_def codata2022_proton_mass{"m_p", detail::mag<1.67262192595e-27_g> * si::kilogram};
    inline constexpr unit_def codata2022_neutron_mass{"m_n", detail::mag<1.67492750056e-27_g> * si::kilogram};
    inline constexpr unit_def codata2022_atomic_mass_constant{"m_u", detail::mag<1.66053906892e-27_g> * si::kilogram};
    inline constexpr unit_def codata2022_bohr_radius{
        "a₀", detail::mag<5.29177210544e-11_g> * si::metre, {.ascii = "a_0"}};
    inline constexpr unit_def codata2022_vacuum_electric_permittivity{
        "ε₀", detail::mag<8.8541878188e-12_g> * si::farad / si::metre, {.ascii = "epsilon_0"}};

    // The catalog's entries are the same.
    static_assert(same_unit(si::second_def, si_second));
    static_assert(same_unit(si::metre_def, si_metre));
    static_assert(same_unit(si::gram_def, si_gram));
    static_assert(same_unit(si::ampere_def, si_ampere));
    static_assert(same_origin(si::absolute_zero_def, si_absolute_zero));
    static_assert(same_unit(si::kelvin_def, si_kelvin));
    static_assert(same_origin(si::ice_point_def, si_ice_point));
    static_assert(same_unit(si::mole_def, si_mole));
    static_assert(same_unit(si::candela_def, si_candela));
    static_assert(same_unit(si::radian_def, si_radian));
    static_assert(same_unit(si::steradian_def, si_steradian));
    static_assert(same_unit(si::hertz_def, si_hertz));
    static_assert(same_unit(si::newton_def, si_newton));
    static_assert(same_unit(si::pascal_def, si_pascal));
    static_assert(same_unit(si::joule_def, si_joule));
    static_assert(same_unit(si::watt_def, si_watt));
    static_assert(same_unit(si::coulomb_def, si_coulomb));
    static_assert(same_unit(si::volt_def, si_volt));
    static_assert(same_unit(si::farad_def, si_farad));
    static_assert(same_unit(si::ohm_def, si_ohm));
    static_assert(same_unit(si::siemens_def, si_siemens));
    static_assert(same_unit(si::weber_def, si_weber));
    static_assert(same_unit(si::tesla_def, si_tesla));
    static_assert(same_unit(si::henry_def, si_henry));
    static_assert(same_unit(si::degree_Celsius_def, si_degree_Celsius));
    static_assert(same_unit(si::lumen_def, si_lumen));
    static_assert(same_unit(si::lux_def, si_lux));
    static_assert(same_unit(si::becquerel_def, si_becquerel));
    static_assert(same_unit(si::gray_def, si_gray));
    static_assert(same_unit(si::sievert_def, si_sievert));
    static_assert(same_unit(si::katal_def, si_katal));
    static_assert(same_unit(si::minute_def, si_minute));
    static_assert(same_unit(si::hour_def, si_hour));
    static_assert(same_unit(si::day_def, si_day));
    static_assert(same_unit(si::astronomical_unit_def, si_astronomical_unit));
    static_assert(same_unit(si::degree_def, si_degree));
    static_assert(same_unit(si::arcminute_def, si_arcminute));
    static_assert(same_unit(si::arcsecond_def, si_arcsecond));
    static_assert(same_unit(si::are_def, si_are));
    static_assert(same_unit(si::litre_def, si_litre));
    static_assert(same_unit(si::tonne_def, si_tonne));
    static_assert(same_unit(si::dalton_def, si_dalton));
    static_assert(same_unit(si::electronvolt_def, si_electronvolt));
    static_assert(same_unit(si2019::hyperfine_structure_transition_frequency_of_cs_def,
                            si2019_hyperfine_structure_transition_frequency_of_cs));
    static_assert(same_unit(si2019::speed_of_light_in_vacuum_def, si2019_speed_of_light_in_vacuum));
    static_assert(same_unit(si2019::luminous_efficacy_def, si2019_luminous_efficacy));
    static_assert(same_unit(si2019::standard_gravity_def, si2019_standard_gravity));
    static_assert(same_unit(si2019::planck_constant_def, si2019_planck_constant));
    static_assert(same_unit(si2019::elementary_charge_def, si2019_elementary_charge));
    static_assert(same_unit(si2019::boltzmann_constant_def, si2019_boltzmann_constant));
    static_assert(same_unit(si2019::avogadro_constant_def, si2019_avogadro_constant));
    static_assert(same_unit(international::yard_def, international_yard));
    static_assert(same_unit(international::foot_def, international_foot));
    static_assert(same_unit(international::inch_def, international_inch));
    static_assert(same_unit(international::mile_def, international_mile));
    static_assert(same_unit(international::nautical_mile_def, international_nautical_mile));
    static_assert(same_unit(international::pound_def, international_pound));
    static_assert(same_unit(international::ounce_def, international_ounce));
    static_assert(same_unit(international::pound_force_def, international_pound_force));
    static_assert(same_unit(international::knot_def, international_knot));
    static_assert(same_origin(international::zeroth_degree_Fahrenheit_def, international_zeroth_degree_Fahrenheit));
    static_assert(same_unit(international::degree_Fahrenheit_def, international_degree_Fahrenheit));
    static_assert(same_unit(percent_def, percent));
    static_assert(same_unit(per_mille_def, per_mille));
    static_assert(same_unit(si2019::standard_atmosphere_def, si2019_standard_atmosphere));
    static_assert(same_unit(si2019::reduced_planck_constant_def, si2019_reduced_planck_constant));
    static_assert(same_unit(si2019::molar_gas_constant_def, si2019_molar_gas_constant));
    static_assert(same_unit(si2019::faraday_constant_def, si2019_faraday_constant));
    static_assert(same_unit(si2019::josephson_constant_def, si2019_josephson_constant));
    static_assert(same_unit(si2019::von_klitzing_constant_def, si2019_von_klitzing_constant));
    static_assert(same_unit(si2019::conductance_quantum_def, si2019_conductance_quantum));
    static_assert(same_unit(si2019::magnetic_flux_quantum_def, si2019_magnetic_flux_quantum));
    static_assert(same_unit(si2019::stefan_boltzmann_constant_def, si2019_stefan_boltzmann_constant));
    static_assert(same_unit(si2019::first_radiation_constant_def, si2019_first_radiation_constant));
    static_assert(same_unit(si2019::second_radiation_constant_def, si2019_second_radiation_constant));
    static_assert(same_unit(codata2022::gravitational_constant_def, codata2022_gravitational_constant));
    static_assert(same_unit(codata2022::fine_structure_constant_def, codata2022_fine_structure_constant));
    static_assert(same_unit(codata2022::rydberg_constant_def, codata2022_rydberg_constant));
    static_assert(same_unit(codata2022::vacuum_magnetic_permeability_def, codata2022_vacuum_magnetic_permeability));
    static_assert(same_unit(codata2022::characteristic_impedance_of_vacuum_def,
                            codata2022_characteristic_impedance_of_vacuum));
    static_assert(same_unit(codata2022::electron_mass_def, codata2022_electron_mass));
    static_assert(same_unit(codata2022::proton_mass_def, codata2022_proton_mass));
    static_assert(same_unit(codata2022::neutron_mass_def, codata2022_neutron_mass));
    static_assert(same_unit(codata2022::atomic_mass_constant_def, codata2022_atomic_mass_constant));
    static_assert(same_unit(codata2022::bohr_radius_def, codata2022_bohr_radius));
    static_assert(same_unit(codata2022::vacuum_electric_permittivity_def, codata2022_vacuum_electric_permittivity));
} // namespace q::units::by_other_units

// The catalog's table is written out (units/systems.hpp, catalog_tags): it must hold what the walk over its namespaces
// finds (detail::collect_tags), entry by entry and in the same order, and each unit once.
namespace q::units::catalog_tables
{
    namespace d = q::detail;

    consteval bool same_atom(const detail::unit_atom& a, const detail::unit_atom& b)
    {
        return d::same(a.U, b.U) && a.Prefix == b.Prefix && a.Exp == b.Exp;
    }
    // A walk and a table: the same units, kinds and origins, in the same order.
    consteval bool walk_is_table(const d::tag_vectors& walk, const d::tag_vectors& table)
    {
        if (walk.Units.size() != table.Units.size() || walk.Kinds.size() != table.Kinds.size()
            || walk.Origins.size() != table.Origins.size())
            return false;
        for (std::size_t i = 0; i < walk.Units.size(); ++i)
            if (!same_atom(walk.Units[i], table.Units[i]))
                return false;
        for (std::size_t i = 0; i < walk.Kinds.size(); ++i)
            if (!d::same(walk.Kinds[i], table.Kinds[i]))
                return false;
        for (std::size_t i = 0; i < walk.Origins.size(); ++i)
            if (!d::same(walk.Origins[i], table.Origins[i]))
                return false;
        return true;
    }

    consteval bool catalog_tags_are_the_walk()
    {
        d::tag_vectors walk;
        d::collect_tags(^^q::units, walk, false, false);
        d::collect_tags(^^q::units::isq, walk);
        d::collect_tags(^^q::units::si, walk);
        return walk_is_table(walk, d::catalog_index::catalog_tags());
    }
    static_assert(catalog_tags_are_the_walk());

    // The table: catalog_tags(), then the prefixed units, appended as they are, so none may be among them.
    consteval bool table_holds_each_unit_once()
    {
        const d::catalog_sets& t{d::catalog_index::table};
        for (std::size_t i = 0; i < t.Units.Size; ++i)
            for (std::size_t j = 0; j < i; ++j)
                if (same_atom(t.Units[i], t.Units[j]))
                    return false;
        const d::tag_vectors tags{d::catalog_index::catalog_tags()};
        return t.Kinds.Size == tags.Kinds.size() && t.Origins.Size == tags.Origins.size()
               && t.Units.Size > tags.Units.size();
    }
    static_assert(table_holds_each_unit_once());
} // namespace q::units::catalog_tables

TEST(UnitsCatalogTest, every_entry_is_its_definition_by_other_units)
{
    // The comparisons are the static_asserts above, made while compiling; this names them among the tests.
    SUCCEED();
}

TEST(UnitsCatalogTest, the_written_out_table_is_what_the_walk_finds)
{
    // The static_asserts in q::units::catalog_tables, made while compiling.
    SUCCEED();
}
