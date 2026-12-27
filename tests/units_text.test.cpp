// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Quantities and points read from text with their units: parse, parse_exact, >> into an expected.

#include <q/units.hpp>
#include <q/units/constants.hpp>
#include <q/units/international.hpp>
#include <q/units/io.hpp>

#include "units_text_other.hpp"

#include <gtest/gtest.h>

#include <expected>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>

namespace q::units::units_text_tests {
using namespace q;

namespace {
using metres   = id<"[0..100'000] 1/1000 [m]">;
using minutes  = id<"[0..1000] 1/10 [min]">;
using speeds   = id<"[0..100] 1/100 [m/s]">;
using areas    = id<"[0..1'000'000] 1/1000 [m^2]">;
using energies = id<"[0..1'000'000] 1/1000 [J]">;
using percents = id<"[0..100] 1/10 [%]">;
using ones     = id<"[0..10] 1/4 [1]">;
using hertzes  = id<"[0..100] [Hz]">;
using becqs    = id<"[0..100] [Bq]">;
using radians  = id<"[0..7] 1/1000 [rad] round_half_away">;
using degrees  = id<"[0..360] [deg]">;
using kelvins  = id<"[0..100] 1/10 [K]">;
using rounding = id<"[0..100] 1/100 [m] round_half_away">;
using celsius  = id<"[-300..300] <180> [deg_C] @ice_point">;

inline constexpr auto level_kind = kind<"level", isq::dimensionless, {.distinct = true}>;
inline constexpr auto dB         = unit<"dB", one, {.kind = level_kind}>;
using levels                     = id<"[-100..100] 1/10 [dB]">;

// Seen by this translation unit only (units_text_other.cpp does not see it).
inline constexpr auto cent = unit<"¢", 0.01_q * units_text_other::USD, {.ascii = "c"}>;
inline constexpr auto ftm  = unit<"ftm", 1.8288_q * si::metre>;
// Two units of one's own with one symbol and different definitions: the symbol names neither.
inline constexpr auto dup_two   = unit<"dup", 2_q * si::metre>;
inline constexpr auto dup_three = unit<"dup", 3_q * si::metre>;

template <class Q, class Tag>
concept can_parse_in = requires(Tag u) { parse<Q>("1", u); };

template <class Q>
std::string read(std::string_view text) {
    const auto r = parse<Q>(text);
    return r ? to_string(*r) : std::string{"error: "} + error_message(r.error());
}
} // namespace

TEST(UnitsTextTest, to_string_reads_back) {
    const auto check = [](const auto& q) {
        using Q      = std::remove_cvref_t<decltype(q)>;
        const auto r = parse<Q>(to_string(q));
        ASSERT_TRUE(r) << to_string(q);
        EXPECT_TRUE(*r == q) << to_string(q);
        const auto a = parse<Q>(to_string(q, text_encoding::ascii));
        ASSERT_TRUE(a) << to_string(q, text_encoding::ascii);
        EXPECT_TRUE(*a == q) << to_string(q, text_encoding::ascii);
    };
    check(metres{12.5, si::metre});
    check(speeds{12.34_q, si::metre / si::second});
    check(areas{2.5, square(si::metre)});
    check(energies{5, si::joule});
    check(percents{12.5, percent});
    check(degrees{90, si::degree});
    check(levels{-3.5, dB});
    check(id<"[0..300] [km/h]">{120, si::kilo(si::metre) / si::hour});
    check(id<quantity_key<units_text_other::USD / units_text_other::item, id<"[0..100] 1/100">>>{
        19.99_q, units_text_other::USD / units_text_other::item});
    check(id<"[0..1000] [us]">{250, si::micro(si::second)});
    check(celsius{21.5, si::degree_Celsius});
    check(id<"[0..600] [deg_F] @zeroth_degree_Fahrenheit">{350, international::degree_Fahrenheit});
    // The common unit of a sum: a scaled unit, [1/381 ft].
    check(international::foot + si::metre);
    // Unit one prints no unit, and reads a bare number.
    check(ones{2.25, one});
}

TEST(UnitsTextTest, any_unit_that_converts_exactly) {
    EXPECT_EQ(read<metres>("12.5 km"), "12500.000 m");
    EXPECT_EQ(read<metres>("12000 µm"), "0.012 m");
    EXPECT_EQ(read<metres>("12000 um"), "0.012 m");
    EXPECT_EQ(read<metres>("1 mi"), "1609.344 m");
    EXPECT_EQ(read<metres>("5 ftm"), "9.144 m"); // a unit of your own
    EXPECT_EQ(read<minutes>("1.5 h"), "90.0 min");
    EXPECT_EQ(read<minutes>("90 s"), "1.5 min");
    EXPECT_EQ(read<speeds>("36 km/h"), "10.00 m/s");
    EXPECT_EQ(read<speeds>("36 km h^-1"), "10.00 m/s");
    EXPECT_EQ(read<speeds>("36 km h⁻¹"), "10.00 m/s");
    EXPECT_EQ(read<areas>("0.003 km²"), "3000.000 m²");
    EXPECT_EQ(read<areas>("2.5 m^2"), "2.500 m²");
    EXPECT_EQ(read<energies>("5 kJ"), "5000.000 J");
    EXPECT_EQ(read<energies>("5 kg m²/s²"), "5.000 J");
    EXPECT_EQ(read<energies>("5 kg·m²/s²"), "5.000 J");
    EXPECT_EQ(read<energies>("5 N*m"), "5.000 J");
    EXPECT_EQ(read<energies>("5 kg m^2 s^-2"), "5.000 J");
    EXPECT_EQ(read<percents>("150 ‰"), "15.0 %");
    EXPECT_EQ(read<percents>("150 permille"), "15.0 %");
    EXPECT_EQ(read<hertzes>("5 1/s"), "5 Hz"); // a compound unit's kind is the target's
    EXPECT_EQ(read<kelvins>("5 ℃"), "5.0 K");  // a quantity is a difference: no origin
    EXPECT_EQ(read<units_text_other::dollars>("1999 ¢"), "19.99 USD");
    EXPECT_EQ(read<units_text_other::dollars>("1999 c"), "19.99 USD");
}

TEST(UnitsTextTest, the_two_apart_and_a_unit_in_code) {
    EXPECT_EQ(to_string(*parse<metres>("12.5", "km")), "12500.000 m");
    EXPECT_EQ(to_string(*parse<metres>("12.5", si::kilo(si::metre))), "12500.000 m");
    EXPECT_EQ(to_string(*parse<celsius>("350", international::degree_Fahrenheit)), "530/3 ℃");
    EXPECT_EQ(parse<metres>("12.5", "").error(), error::missing_unit);
    // A unit named in code that does not convert exactly does not compile.
    static_assert(can_parse_in<metres, decltype(si::kilo(si::metre))>);
    static_assert(!can_parse_in<metres, decltype(si::second)>);
    static_assert(!can_parse_in<radians, decltype(si::degree)>);
    static_assert(!can_parse_in<celsius, decltype(si::metre)>);
}

TEST(UnitsTextTest, errors_name_the_cause) {
    EXPECT_EQ(parse<metres>("12.5").error(), error::missing_unit);
    EXPECT_EQ(parse<metres>("12.5 zz").error(), error::unknown_unit);
    EXPECT_EQ(parse<metres>("12.5 km/").error(), error::unknown_unit);
    EXPECT_EQ(parse<metres>("12.5 m^99").error(), error::unknown_unit);
    EXPECT_EQ(parse<metres>("12.5 m m m m m m m").error(), error::unknown_unit); // more than 6 symbols
    EXPECT_EQ(parse<metres>("12.5 s").error(), error::incompatible_unit);
    EXPECT_EQ(parse<metres>("1 min").error(), error::incompatible_unit); // the minute, no milli-inch
    EXPECT_EQ(parse<becqs>("5 Hz").error(), error::incompatible_unit);   // a frequency is no activity
    EXPECT_EQ(parse<levels>("15 %").error(), error::incompatible_unit);  // a level is no plain ratio
    EXPECT_EQ(parse<radians>("90°").error(), error::incompatible_unit);  // a factor of π
    EXPECT_EQ(parse<celsius>("5 m").error(), error::incompatible_unit);
    EXPECT_EQ(parse<metres>("12.5x m").error(), error::invalid_format);
    EXPECT_EQ(parse<metres>(" m").error(), error::invalid_format);
    EXPECT_EQ(parse<metres>("200 km").error(), error::overflow);
}

// A unit reads as a type's text reads it: whole symbols (the catalog's prefixed units in wide use, tags of one's
// own), the catalog first, its constants too; no prefix is read into a symbol.
TEST(UnitsTextTest, whole_symbols_as_a_types_text) {
    EXPECT_EQ(to_string(*parse<metres>("12.5 km")), "12500.000 m");
    EXPECT_EQ(parse<metres>("5 Mm").error(), error::unknown_unit);  // no megametre in the catalog
    EXPECT_EQ(parse<id<"[0..10] [d]">>("5 rd").error(), error::unknown_unit); // no ronto-day
    EXPECT_EQ(parse<metres>("1 dup").error(), error::unknown_unit); // two units have it
    EXPECT_EQ(to_string(*parse<id<"[0..1'000'000'000] [m/s]">>("1 c_0")), "299792458 m/s");
    EXPECT_EQ(to_string(*parse<id<"[0..100] 1/100000 [m/s^2]">>("1 g_0")), "9.80665 m/s²");
}

TEST(UnitsTextTest, the_number_type_stores) {
    EXPECT_EQ(parse<metres>("1.0005 m").error(), error::rounding_error); // no rounding mode
    EXPECT_EQ(to_string(*parse<rounding>("1.005 m")), "1.01 m");          // rounded once, by the type
    EXPECT_EQ(parse_exact<rounding>("1.005 m").error(), error::rounding_error);
    EXPECT_EQ(to_string(*parse_exact<rounding>("100 cm")), "1.00 m");
    EXPECT_EQ(to_string(*parse<metres>("200 km", clamp)), "100000.000 m");
}

// A number reaches the number type three ways: in the quantity's own unit by the num's parser, through a factor of
// one limb as a 64-bit rational, and through a wider factor exactly (m*s/s and m*au/au convert by 1, km*au/au by
// 1000). The three agree on every text, in value and in error.
TEST(UnitsTextTest, the_three_stores_agree) {
    constexpr std::pair<const char*, const char*> units[]{{" m", " m*s/s"}, {" m", " m*au/au"}, {" km", " km*au/au"}};
    for (const std::string n : {"12.5", "", "-", ".", "1.", ".5", "1/0", "1/3", "1/4", "0x10", "1e3", "1e999", "-1",
                                "200000", "100000.001", "1.0005", "200000.0005", "-1.0005", "12.5x", " 12", "inf",
                                "0.0000005", "99.9999995", "-0.0000005"}) {
        for (const auto& [a, b] : units) {
            EXPECT_EQ(parse<metres>(n + a), parse<metres>(n + b)) << n << a;
            EXPECT_EQ(parse_exact<metres>(n + a), parse_exact<metres>(n + b)) << n << a;
            EXPECT_EQ((parse<metres>(n + a, clamp)), (parse<metres>(n + b, clamp))) << n << a;
        }
    }
}

TEST(UnitsTextTest, points_shift_exactly) {
    EXPECT_EQ(to_string(*parse<celsius>("21.5 ℃")), "21.5 ℃");
    EXPECT_EQ(to_string(*parse<celsius>("21.5 deg_C")), "21.5 ℃");
    EXPECT_EQ(to_string(*parse<celsius>("350 ℉")), "530/3 ℃");
    EXPECT_EQ(to_string(*parse<celsius>("300 K")), "26.85 ℃");
    EXPECT_EQ(to_string(*parse<celsius>("300000 mK")), "26.85 ℃");
}

// The arcminute and the arcsecond have ASCII names of their own (' is a digit separator), and a word takes a space.
TEST(UnitsTextTest, arcminutes_read_back) {
    using arcminutes = id<"[0..60] [arcmin]">;
    const arcminutes m{30, si::arcminute};
    EXPECT_EQ(to_string(m), "30′");
    EXPECT_EQ(to_string(m, text_encoding::ascii), "30 arcmin");
    EXPECT_EQ(to_string(*parse<arcminutes>("30 arcmin")), "30′");
    EXPECT_EQ(to_string(*parse<arcminutes>("30′")), "30′");
    EXPECT_EQ(to_string(id<"[0..360] [deg]">{90, si::degree}, text_encoding::ascii), "90 deg");
    EXPECT_EQ(to_string(*parse<id<"[0..60] [arcsec]">>("15 arcsec")), "15″");
}

TEST(UnitsTextTest, a_stream_reads_into_an_expected) {
    std::istringstream           in{"12.5 km 90° 7 zz 3"};
    std::expected<metres, error> m;
    in >> m;
    EXPECT_TRUE(m && to_string(*m) == "12500.000 m");
    std::expected<degrees, error> d;
    in >> d;
    EXPECT_TRUE(d && to_string(*d) == "90°");
    in >> m;
    EXPECT_EQ(m.error(), error::unknown_unit);
    EXPECT_TRUE(in.good()); // a parse error stays in the expected
    in >> m;
    EXPECT_EQ(m.error(), error::missing_unit);
    EXPECT_TRUE(in.fail()); // the input ran out

    // A compound unit prints as one token (its factors joined by ·), so >> reads what << writes.
    constexpr auto                 kg_m2_s2 = si::kilogram * square(si::metre) / square(si::second);
    const energies                 e{5, si::joule};
    std::stringstream              io;
    io << id<quantity_key<kg_m2_s2, id<"[0..10]">>>{5, kg_m2_s2} << " " << e;
    std::expected<energies, error> a, b;
    io >> a >> b;
    EXPECT_EQ(io.str(), "5 kg·m²/s² 5.000 J");
    EXPECT_TRUE(a && *a == e);
    EXPECT_TRUE(b && *b == e);
}

TEST(UnitsTextTest, constant_expressions) {
    static_assert(*parse<metres>("1.5 km") == 1500_q * si::metre);
    static_assert(parse<metres>("1.5 s").error() == error::incompatible_unit);
}

// Within one translation unit too: the second call sees a unit declared after the first
// (so the units a call sees are no static constexpr variable of readable_units).
static_assert(parse<metres>("1 late").error() == error::unknown_unit);
namespace {
inline constexpr auto late = unit<"late", 2_q * si::metre>;
}
static_assert(*parse<metres>("1 late") == 2_q * si::metre);

TEST(UnitsTextTest, each_call_sees_the_units_declared_before_it) {
    // units_text_other.cpp parses the same type without seeing the cent: its own specialization.
    EXPECT_EQ(to_string(*parse<units_text_other::dollars>("150 ¢")), "1.50 USD");
    EXPECT_EQ(units_text_other::parse_dollars("150 ¢").error(), error::unknown_unit);
    EXPECT_EQ(to_string(*units_text_other::parse_dollars("1.5 USD")), "1.50 USD");
}

TEST(UnitsTextTest, a_denominator_in_parentheses) {
    using pressures = id<"[0..1000] 1/1000 [kg/(m*s^2)]">;
    EXPECT_TRUE(parse<pressures>("5 kg/(m*s^2)").value() == 5_q * si::pascal);
    EXPECT_TRUE(parse<pressures>("5 Pa").value() == 5_q * si::pascal);
    EXPECT_EQ(parse<pressures>("5 kg/(m*s^2").error(), error::unknown_unit);
}

TEST(UnitsTextTest, points_print_to_a_stream) {
    std::ostringstream os;
    os << point<si::degree_Celsius>(id<"[-50..50] 1/10">{20.5_q});
    EXPECT_EQ(os.str(), to_string(point<si::degree_Celsius>(id<"[-50..50] 1/10">{20.5_q})));
}
} // namespace q::units::units_text_tests
