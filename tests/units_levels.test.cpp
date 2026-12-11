// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Levels (<q/units/levels.hpp>): the kinds and units, reference levels, and to_linear / to_level, each rounded once.

#include <q/units/io.hpp>
#include <q/units/levels.hpp>

#include <gtest/gtest.h>

#include <cmath>
#include <string>

namespace q::units::units_levels_tests {
using namespace q;

namespace {
using gain       = id<"[-60..60] 1/2 [dB]{field_level} round_half_away">;
using power_gain = id<"[-60..60] 1/10 [dB]{power_level} round_half_away">;
using level      = id<"[-60..60] 1/2 [dB]">;
using bels       = id<"[-6..6] 1/20 [B]{power_level} round_half_away">;
using ratio      = id<"(0..1024] 1/65536 round_half_away">;
using number     = id<"[0..10] [1]">;
using dbm        = id<"[-100..30] 1/10 [dBm] @one_milliwatt round_half_away">;
using dbw        = id<"[-130..0] 1/10 [dBW] @one_watt round_half_away">;
using dbv        = id<"[-100..40] 1/10 [dBV] @one_volt round_half_away">;
using dbuv       = id<"[0..200] 1/10 [dBuV] @one_microvolt round_half_away">;
using dbspl      = id<"[0..140] 1/10 [dBSPL] @twenty_micropascal round_half_away">;
using milliwatts = id<"(0..1000] 1/1000 [mW] round_half_away">;
using volts      = id<"[0..10] 1/1000000 [V] round_half_away">;
using pascals    = id<"(0..200] 1/100000 [Pa] round_half_away">;
using octaves    = id<"[0..10] 1/1200 [oct]">;

template <class A, class B>
concept can_add = requires(A a, B b) { a + b; };
template <class A, class B>
concept can_subtract = requires(A a, B b) { a - b; };
template <class A, class B>
concept can_store = requires(A a, B b) { a = b; };
template <class Out, class L>
concept to_linear_takes = requires(L l) { to_linear<Out>(l); };

template <class T>
std::string show(const T& v) {
    if constexpr (requires { v.has_value(); })
        return v ? to_string(*v) : "error " + std::to_string(static_cast<int>(v.error()));
    else
        return to_string(v);
}
} // namespace

// A level is no plain number, and a power level is no field level: their sum is a plain level, which no
// conversion to linear takes.
TEST(UnitsLevelsTest, kinds_keep_levels_apart) {
    static_assert(!can_store<gain, power_gain> && !can_store<power_gain, gain>);
    static_assert(can_add<gain, power_gain>);
    static_assert(!to_linear_takes<ratio, level> && to_linear_takes<ratio, gain>);
    static_assert(!can_add<gain, number> && !can_store<gain, number>);
    EXPECT_EQ(show(gain{-6, isq::field_level[decibel]} / (20_q * isq::field_level[decibel])), "-0.300");
}

TEST(UnitsLevelsTest, units_convert_exactly) {
    EXPECT_EQ(1_q * bel, 10_q * decibel);
    EXPECT_EQ(show(bels{3, isq::power_level[decibel]}), "0.30 B");
    EXPECT_EQ(show(octaves{12, semitone}), "1 oct");
    EXPECT_EQ(show(octaves{1200, cent}), "1 oct");
    EXPECT_EQ(show(octaves{"1/12"_q, octave}), "1/12 oct");
}

// A reference level is a point: its difference is a level, a level added to it a point of the same reference, and
// another reference of the same absolute one converts (0 dBm = −30 dBW). Another absolute reference does not.
TEST(UnitsLevelsTest, reference_levels_are_points) {
    EXPECT_EQ((dbm{0, dBm}.point_for(one_watt)), (dbw{-30, dBW}));
    EXPECT_EQ((dbm{10, dBm} - dbm{4, dBm}), 6_q * isq::power_level[decibel]);
    EXPECT_EQ((dbm{10, dBm} + 3_q * isq::power_level[decibel]), (dbm{13, dBm}));
    static_assert(!can_subtract<dbv, dbspl>); // another absolute reference
    static_assert(!can_subtract<dbm, dbv>);   // another kind
    EXPECT_EQ((dbuv{60, dBuV}.point_for(one_volt)), (dbv{-60, dBV}));
}

TEST(UnitsLevelsTest, levels_read_and_print) {
    EXPECT_EQ(show(dbm{"12.5"_q, dBm}), "12.5 dBm");
    EXPECT_EQ(show(*parse<dbm>("12.5 dBm")), "12.5 dBm");
    EXPECT_EQ(show(*parse<gain>("-6 dB")), "-6 dB");
    EXPECT_EQ(show(*parse<dbuv>("60 dBuV")), "60.0 dBµV");
    EXPECT_EQ(show(*parse<dbuv>("60 dBµV")), "60.0 dBµV");
    EXPECT_EQ(show(*parse<bels>("0.3 B")), "0.30 B");
    EXPECT_EQ(parse<gain>("-6 dBm").error(), error::incompatible_unit); // a reference level is no relative one
}

// Each conversion rounds once: to_linear is pow_base of the exact L / k, to_level log10 onto the level's grid in
// lg steps; over the whole gain range the round trip comes back.
TEST(UnitsLevelsTest, conversions_round_once) {
    using lg = id<"[-3..3] 1/40">;
    for (cursor<gain, "1/2"_q> l; l != end(l); ++l) {
        const auto r{to_linear<ratio>(*l)};
        EXPECT_EQ(r, (math::pow_base<10, ratio>(lg{*l / (20_q * isq::field_level[decibel])})));
        EXPECT_EQ(to_level<gain>(r), *l) << show(*l);
    }
    EXPECT_EQ(show(to_linear<ratio>(power_gain{3, isq::power_level[decibel]})), "1.995269775390625");
    EXPECT_EQ(show(to_linear<ratio>(bels{"3/10"_q, bel})), "1.995269775390625");
    EXPECT_EQ(show(to_level<gain>(ratio{"1/2"_q})), "-6 dB");
    EXPECT_EQ(to_level<gain>(ratio{"1/65536"_q}).error(), error::overflow); // −96 dB: past the gain's range
}

TEST(UnitsLevelsTest, reference_levels_convert_to_their_quantities) {
    EXPECT_EQ(show(to_linear<milliwatts>(dbm{10, dBm})), "10.000 mW");
    EXPECT_EQ(show(to_linear<milliwatts>(dbm{0, dBm})), "1.000 mW");
    EXPECT_EQ(show(to_linear<milliwatts>(dbw{0, dBW})), "1000.000 mW");
    EXPECT_EQ(show(to_level<dbm>(milliwatts{100, si::milli(si::watt)})), "20.0 dBm");
    EXPECT_EQ(show(to_linear<volts>(dbuv{60, dBuV})), "0.001000 V");
    EXPECT_EQ(show(to_level<dbspl>(pascals{1, si::pascal})), "94.0 dBSPL");
}
// power_sum rounds once: each sum is the grid point nearest the exact 10·lg(10^(a/10) + 10^(b/10)) (a long double
// reference, where it lies clearly off a midpoint), symmetric, within [max, max + 10·lg 2], and monotonic.
TEST(UnitsLevelsTest, power_sum_rounds_once) {
    using in  = id<"[-20..20] 1/2 [dB]{power_level} round_half_away">;
    using sum = id<"[-20..24] 1/1000 [dB]{power_level} round_half_away">;
    const auto L{isq::power_level[decibel]};
    int        checked{0};
    for (cursor<in, "1/2"_q> a; a != end(a); ++a)
        for (cursor<in, "1/2"_q> b; b != end(b); ++b) {
            const sum         s{power_sum<sum>(*a, *b)};
            const long double x{(*a).numerical_value_in(decibel).to<long double>()};
            const long double y{(*b).numerical_value_in(decibel).to<long double>()};
            const long double exact{10 * std::log10(std::pow(10.0L, x / 10) + std::pow(10.0L, y / 10))};
            const long double scaled{exact * 1000};
            if (std::fabs(scaled - std::floor(scaled) - 0.5L) > 1e-9L) {
                EXPECT_EQ(std::llround(s.numerical_value_in(decibel).to<long double>() * 1000), std::llround(scaled))
                    << show(*a) << " ⊕ " << show(*b);
                ++checked;
            }
            EXPECT_EQ(s, (power_sum<sum>(*b, *a)));
            EXPECT_TRUE(s >= (*a < *b ? *b : *a)) << show(*a) << " ⊕ " << show(*b);
            EXPECT_TRUE(s <= (*a < *b ? *b : *a) + "3.0103"_q * L) << show(*a) << " ⊕ " << show(*b);
        }
    EXPECT_GT(checked, 6000);
    EXPECT_EQ(show(power_sum<sum>(in{0, L}, in{0, L})), "3.010 dB");
    EXPECT_EQ(show(power_sum<sum>(in{-20, L}, in{20, L})), "20.000 dB");
    EXPECT_TRUE(power_sum<sum>(in{1, L}, in{0, L}) < power_sum<sum>(in{"1.5"_q, L}, in{0, L}));
}

// Onto a grid that does not pass through 0: -20.5 dB, -19.5 dB, …
TEST(UnitsLevelsTest, power_sum_onto_an_offset_grid) {
    using in  = id<"[-20..20] 1/2 [dB]{power_level} round_half_away">;
    using sum = id<"[-20.5..24.5] 1 [dB]{power_level} round_half_away">;
    for (cursor<in, 1_q> a; a != end(a); ++a)
        for (cursor<in, 1_q> b; b != end(b); ++b) {
            const long double x{(*a).numerical_value_in(decibel).to<long double>()};
            const long double y{(*b).numerical_value_in(decibel).to<long double>()};
            const long double exact{10 * std::log10(std::pow(10.0L, x / 10) + std::pow(10.0L, y / 10))};
            const sum         s{power_sum<sum>(*a, *b)};
            EXPECT_LE(std::fabs(s.numerical_value_in(decibel).to<long double>() - exact), 0.5L + 1e-9L)
                << show(*a) << " ⊕ " << show(*b);
        }
}
TEST(UnitsLevelsTest, power_sum_of_reference_levels_and_its_range) {
    using dbm_sum = id<"[-30..34] 1/100 [dBm] @one_milliwatt round_half_away">;
    using dbm_low = id<"[-30..30] 1/100 [dBm] @one_milliwatt round_half_away">; // no room for the + 3 dB
    EXPECT_EQ(show(power_sum<dbm_sum>(dbm{10, dBm}, dbm{10, dBm})), "13.01 dBm");
    EXPECT_EQ(show(power_sum<dbm_sum>(dbm{0, dBm}, dbw{-30, dBW})), "3.01 dBm"); // 1 mW + 1 mW
    EXPECT_EQ(show(power_sum<dbm_low>(dbm{29, dBm}, dbm{29, dBm})), "error 3");  // 32 dBm: past the range
    EXPECT_EQ(show(power_sum<dbm_low, clamp>(dbm{29, dBm}, dbm{29, dBm})), "30.00 dBm");
}
} // namespace q::units::units_levels_tests
