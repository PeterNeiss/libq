// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// dynid against the ids whose texts it reads (dynid_reference.cpp): every operator and store gives the id's value and
// the id's type. Compiled with several LIBQ_DYNID_TYPE_BITS.
#include "dynid_reference.hpp"

#include <gtest/gtest.h>
#include <q/dynid.hpp>
#include <q/units.hpp>
#include <q/units/international.hpp>

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <format>
#include <cmath>
#include <limits>
#include <memory>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <typeinfo>
#include <vector>

using namespace q;

namespace q::units {
inline constexpr auto EUR = base_unit<"EUR", "euro">;
inline constexpr auto e1  = basis_vector<"e1", geometric<+1>>;
}

namespace {

dynid value_of(const std::string& type, const std::string& value) {
    const auto x = dynid::parse(type, value);
    EXPECT_TRUE(x) << type << " " << value;
    return x ? *x : dynid{};
}

std::string shown(const dynid::result& r) {
    return r ? to_string(*r) + " " + std::string{r->type_text()} : error_message(r.error());
}

// What differs from the ids, or nothing.
std::string difference(const operator_case& c) {
    const dynid a = value_of(c.type_a, c.a), b = value_of(c.type_b, c.b);
    const auto  what = c.a + " " + c.type_a + " " + c.op + " " + c.b + " " + c.type_b + ": ";
    if (to_string(a) != c.a || a.type_text() != c.type_a)
        return what + "read as " + shown(a);
    if (c.op == '<') {
        const auto order = a <=> b;
        const bool same  = (order < 0 ? "-1" : order > 0 ? "1" : order == 0 ? "0" : "?") == c.value
                       && (a == b) == (c.value == "0");
        return same ? "" : what + "not " + c.value;
    }
    const dynid::result r = c.op == '+'   ? a + b
                            : c.op == '-' ? a - b
                            : c.op == '*' ? a * b
                            : c.op == '/' ? a / b
                                          : a % b;
    const bool          same = r ? r->type_text() == c.type && to_string(*r) == c.value : c.type.empty();
    return same ? "" : what + shown(r) + ", not " + c.value + " " + c.type;
}

dynid::result stored(const store_case& c, const auto& source) {
    dynid x{c.target_type};
    if (const auto at = c.flags.find('='); at != std::string::npos) { // "12.5 km/h|+=round_floor"
        if constexpr (std::same_as<std::remove_cvref_t<decltype(source)>, dynid>) {
            x                 = value_of(c.target_type, c.flags.substr(0, at - 2));
            const auto assign = [&](auto... f) {
                error ec{};
                switch (c.flags[at - 1]) {
                case '+': x.on_error(ec, f...) += source; break;
                case '-': x.on_error(ec, f...) -= source; break;
                case '*': x.on_error(ec, f...) *= source; break;
                case '/': x.on_error(ec, f...) /= source; break;
                default:  x.on_error(ec, f...) %= source;
                }
                return ec;
            };
            if (const error ec = c.flags.ends_with('=') ? assign() : assign(round_floor); ec != error{})
                return std::unexpected{ec};
        }
        return x;
    }
    const auto with = [&](auto... f) -> dynid::result {
        const auto status = [&]() -> dynid::status {
            if constexpr (std::is_arithmetic_v<std::remove_cvref_t<decltype(source)>>) {
                if (c.unit == "km/h")
                    return x.store(source, si::kilo(si::metre) / si::hour, f...);
                if (c.unit == "m")
                    return x.store(source, si::metre, f...);
                if (c.unit == "K")
                    return x.store(source, si::kelvin, f...);
                if (c.unit == "deg_C")
                    return x.store(source, si::degree_Celsius, f...);
                if (c.unit == "deg")
                    return x.store(source, si::degree, f...);
            }
            return x.store(source, f...);
        }();
        if (!status)
            return std::unexpected{status.error()};
        return x;
    };
    if (c.flags == "clamp")
        return with(clamp);
    if (c.flags == "wrap")
        return with(wrap);
    if (c.flags == "round_floor")
        return with(round_floor);
    if (c.flags == "round_ceil")
        return with(round_ceil);
    if (c.flags == "round_half_even")
        return with(round_half_even);
    if (c.flags == "clamp|round_half_away")
        return with(clamp | round_half_away);
    if (c.flags == "wrap|round_toward_zero")
        return with(wrap | round_toward_zero);
    EXPECT_EQ(c.flags, "");
    return with();
}
std::string difference(const store_case& c) {
    const dynid::result r = c.source_type == "int"      ? stored(c, static_cast<std::int64_t>(std::stoll(c.source)))
                            : c.source_type == "double" ? stored(c, std::strtod(c.source.c_str(), nullptr))
                                                        : stored(c, value_of(c.source_type, c.source));
    const bool same = r ? to_string(*r) == c.value && c.error.empty() : error_message(r.error()) == c.error;
    return same ? ""
                : c.source + " " + c.source_type + " " + c.unit + " into " + c.target_type + " under '" + c.flags
                      + "': " + shown(r) + ", not " + c.value + c.error;
}

// The first differences of all, and how many there are.
template <class Case>
void check_all(const std::vector<Case>& cases) {
    EXPECT_GT(cases.size(), 1000u);
    std::string first;
    int         failed = 0;
    for (const Case& c : cases)
        if (const std::string d = difference(c); !d.empty() && ++failed <= 20)
            first += d + "\n";
    EXPECT_EQ(failed, 0) << "of " << cases.size() << "\n" << first;
}

} // namespace

TEST(DynidTest, operators_give_the_ids_results_and_types) {
    check_all(operator_cases_0());
    check_all(operator_cases_1());
}

TEST(DynidTest, stores_give_the_ids_values_and_errors) {
    check_all(store_cases_0());
    check_all(store_cases_1());
    check_all(store_cases_2());
    check_all(store_cases_3());
}

TEST(DynidTest, quantities_give_the_ids_results_types_and_errors) {
    check_all(unit_operator_cases_0());
    check_all(unit_operator_cases_1());
    check_all(unit_store_cases());
}

// ---- The class ----

TEST(DynidTest, is_eight_bytes_and_starts_as_an_id_does) {
    static_assert(sizeof(dynid) == 8);
    EXPECT_EQ(dynid{}, 0);
    EXPECT_EQ(dynid{}.type_text(), "[0]");
    EXPECT_EQ(dynid{"[0..100] 1/4 clamp"}, 0);
    EXPECT_EQ(dynid{"[5..10]"}, 5);
    EXPECT_EQ(dynid{"[-10..-5]"}, -10);
    EXPECT_EQ(to_string(dynid{"[1/7..5/3] <21>"}), "1/7");
    EXPECT_EQ(dynid{0.25_q}.type_text(), key{"[1/4]"}.text());
    const id<"[0..100] 1/4 clamp"> n{42.5};
    EXPECT_EQ(dynid{n}, n);
    EXPECT_EQ(dynid{n}.type_text(), "[0..100] 1/4 clamp");
}

TEST(DynidTest, a_copy_takes_value_and_type_and_a_store_keeps_the_type) {
    dynid x{"[0..100] 1/4 clamp"};
    dynid y{"[-10..10] 1/10"};
    ASSERT_TRUE(y.store(-2.5_q));
    ASSERT_TRUE(x.store(y));
    EXPECT_EQ(x, 0); // clamped
    EXPECT_EQ(x.type_text(), "[0..100] 1/4 clamp");
    x = y;
    EXPECT_EQ(x, y);
    EXPECT_EQ(x.type_text(), "[-10..10] 1/10");
    dynid z{std::move(x)};
    EXPECT_EQ(x, 0); // NOLINT: a moved-from dynid is the number 0
    EXPECT_EQ(x.type_text(), "[0]");
    swap(x, z);
    EXPECT_EQ(x, y);
}

TEST(DynidTest, a_store_reports_and_leaves_the_value) {
    dynid x{"[0..100] 1/4"};
    ASSERT_TRUE(x.store(12));
    EXPECT_EQ(x.store(101).error(), error::overflow);
    EXPECT_EQ(x.store(0.1).error(), error::rounding_error);
    EXPECT_EQ(x.store(std::numeric_limits<double>::quiet_NaN()).error(), error::not_finite);
    EXPECT_EQ((x += 1000_q).error(), error::overflow);
    EXPECT_EQ((x /= 0_q).error(), error::division_by_zero);
    EXPECT_EQ(x, 12);
    EXPECT_TRUE(x.with(clamp) = 101);
    EXPECT_EQ(x, 100);
    error ec{};
    x.on_error(ec, round_floor) = 7.9;
    EXPECT_EQ(x, 7.75_q);
    EXPECT_EQ(ec, error{});
    x.on_error(ec) = 101;
    x.on_error(ec) = 0.1;
    EXPECT_EQ(ec, error::overflow); // the first
    EXPECT_EQ(x, 7.75_q);
    error_set all;
    x.on_error(all) = 101;
    x.on_error(all) += 0.1_q;
    EXPECT_TRUE(all.contains(error::overflow) && all.contains(error::rounding_error));
    EXPECT_TRUE(x.with(wrap) += 100_q); // a period of 100.25
    EXPECT_EQ(x, 7.5_q);
}

TEST(DynidTest, results_pass_through_operators) {
    const auto a = dynid::try_make("[0..100]", 7), b = dynid::try_make("[0..100]", 2), bad = dynid::try_make("[0..");
    EXPECT_EQ(*(a * b + 1_q - *a), 8);
    EXPECT_EQ((a + bad).error(), error::invalid_format);
    EXPECT_EQ((bad * a / b).error(), error::invalid_format);
    dynid x{"[0..10]"};
    EXPECT_EQ(x.store(a / b).error(), error::rounding_error);
    EXPECT_TRUE(x.store(a % b));
    EXPECT_EQ(x, 1);
    EXPECT_EQ(x.store(bad).error(), error::invalid_format);
    EXPECT_EQ((x + *a / dynid{"[0..1]"}).error(), error::division_by_zero);
    EXPECT_EQ((dynid{"[0..1] <7>"} % *a).error(), error::domain_error);
}

TEST(DynidTest, stores_every_integer_type) {
    const auto check = []<class T>(T) {
        for (const T v : {std::numeric_limits<T>::min(), T{0}, T{1}, T{77}, std::numeric_limits<T>::max()}) {
            dynid x{"[-9223372036854775808..18446744073709551615]"};
            ASSERT_TRUE(x.store(v));
            EXPECT_EQ(x, v);
            EXPECT_EQ(x.template to<T>(), v);
            EXPECT_EQ(to_string(x), std::to_string(v));
        }
    };
    check(std::int8_t{});
    check(std::uint8_t{});
    check(short{});
    check(0);
    check(0u);
    check(0l);
    check(0ul);
    check(0ll);
    check(0ull);
}

TEST(DynidTest, reads_out_as_numbers) {
    const dynid x{*dynid::try_make("[-100..100] 1/8", -2.625)};
    EXPECT_EQ(x.to<double>(), -2.625);
    EXPECT_EQ(x.to<float>(), -2.625f);
    EXPECT_EQ(x.to<int>().error(), error::rounding_error);
    EXPECT_EQ(x.to<int>(round_floor), -3);
    EXPECT_EQ(x.to<unsigned>(round_floor).error(), error::overflow);
    EXPECT_EQ((x.to<id<"[0..10] 1/8">>(clamp)), (id<"[0..10] 1/8">{0}));
    EXPECT_EQ((x.to<id<"[-5..5] 1/8">>()), (id<"[-5..5] 1/8">{-2.625}));
    EXPECT_EQ((x.to<id<"[-5..5] <100>">>()), (id<"[-5..5] <100>">{-2.625}));
    EXPECT_EQ((dynid{*dynid::try_make("[0..18446744073709551615]", 18446744073709551615u)}.to<std::uint64_t>()),
              18446744073709551615u);
    const auto third = *dynid::parse("[0..1] <3>", "1/3");
    EXPECT_EQ(third.to<double>(), 1.0 / 3);
    EXPECT_EQ(third.to<float>(), 1.0f / 3);
}

TEST(DynidTest, prints_as_its_id) {
    const dynid x{*dynid::try_make("[0..100] 1/100", 42.5)};
    EXPECT_EQ(to_string(x), "42.50");
    EXPECT_EQ(to_string(*dynid::try_make("[0..100] 1/4", 42.5)), "42.5");
    EXPECT_EQ(std::format("{:>8}|", x), "   42.50|");
    std::ostringstream s;
    s << x;
    EXPECT_EQ(s.str(), "42.50");
}

TEST(DynidTest, values_and_types_of_any_size) {
    const auto big = dynid::parse("[0..1e40]", "123456789012345678901234567890");
    ASSERT_TRUE(big);
    EXPECT_EQ(to_string(*(*big * *big)), "15241578753238836750495351562536198787501905199875019052100");
    EXPECT_EQ((*big - *big)->type_text(), key{"[-1e40..1e40]"}.text());
    EXPECT_EQ(big->to<double>(), 123456789012345678901234567890.0);
    dynid copy{*big};
    EXPECT_TRUE(copy += 1_q);
    EXPECT_EQ(copy <=> *big, std::strong_ordering::greater);
    copy = *big;
    const dynid& itself = copy;
    copy                = itself;
    EXPECT_EQ(copy, *big);
}

// ---- Texts ----

TEST(DynidTest, bad_texts) {
    EXPECT_EQ(dynid::try_make("").error(), error::invalid_format);
    EXPECT_EQ(dynid::try_make("[0..100").error(), error::invalid_format);
    EXPECT_EQ(dynid::try_make("[3..1]").error(), error::invalid_format);
    EXPECT_EQ(dynid::try_make("[0..100] 3").error(), error::invalid_format); // 100 is no multiple of 3
    EXPECT_EQ(dynid::try_make("[0..1] 1/4 clamp|wrap").error(), error::invalid_format);
    EXPECT_EQ(dynid::parse("[0..100]", "7x").error(), error::invalid_format);
    EXPECT_EQ(dynid::parse("[0..100]", "7/0").error(), error::division_by_zero);
    EXPECT_EQ(dynid::parse("[0..100]", "101").error(), error::overflow);
    EXPECT_EQ(id_text_error("[0..100] 1/4 clamp"), "");
    EXPECT_NE(id_text_error("[0..100] 1/4 clam"), "");
}

TEST(DynidTest, texts_with_units) {
    const auto text = [](const char* t) { return std::string{dynid{t}.type_text()}; };
    EXPECT_EQ(text("[0..300] 1/10 [km/h]"), key{"[0..300] 1/10 [km/h]"}.text());
    EXPECT_EQ(text("[0..5] [kg m^2/s^2]"), key{"[0..5] [kg m^2/s^2]"}.text());
    EXPECT_EQ(text("[0..500] [m]{height}"), key{"[0..500] [m]{height}"}.text());
    EXPECT_EQ(text("[0..400] [K] @absolute_zero"), key{"[0..400] [K] @absolute_zero"}.text());
    EXPECT_EQ(text("[0..9] 1/100 [EUR/kg]"), "[0..9] 1/100 [EUR/kg]"); // a unit of this file
    for (const char* t : {"[0..3] [fo]", "[0..3] [m", "[0..3] [m]{mass}", "[0..3] [m] @ice_point", "[0..3] [m/]",
                          "[0..3] [m^0]", "[0..3] [m^99]", "[0..3] [m^100000000000]", "[0..3] [e1]", "[0..3] [m*e1]", "[0..3] []",
                          "[0..3] [m*m*s*kg*A*K*mol*cd*rad*bit]"}) {
        EXPECT_FALSE(dynid::try_make(t)) << t;
        EXPECT_NE(id_text_error(t), "") << t;
    }
    EXPECT_EQ(dynid::try_make("[0..3] [fo]").error(), error::unknown_unit);
}

TEST(DynidTest, values_with_units) {
    constexpr auto kmh = si::kilo(si::metre) / si::hour;
    dynid          v{"[0..300] 1/10 [km/h]"};
    ASSERT_TRUE(v.store(10, si::metre / si::second));
    EXPECT_EQ(to_string(v), "36.0 km/h");
    EXPECT_EQ(std::format("{:>12}|", v), "   36.0 km/h|");
    EXPECT_EQ(v.to<double>(kmh), 36.0);
    EXPECT_EQ(v.to<float>(si::metre / si::second), 10.0f);
    EXPECT_EQ(v.to<double>().error(), error::incompatible_unit); // a number has no unit
    EXPECT_EQ(v.to<double>(si::second).error(), error::incompatible_unit);
    EXPECT_EQ(v.store(3).error(), error::incompatible_unit);
    EXPECT_EQ((v += 1_q).error(), error::incompatible_unit);
    using speed = id<"[0..100] 1/10 [m/s]">;
    EXPECT_EQ(v.to<speed>(), (speed{10, si::metre / si::second}));
    EXPECT_EQ(v, (speed{10, si::metre / si::second}));
    EXPECT_EQ(dynid{speed{}}.type_text(), key{"[0..100] 1/10 [m/s]"}.text());
    EXPECT_EQ(v.to<id<"[0..9] [h]">>().error(), error::incompatible_unit);

    // What does not compare is neither less, equal nor greater.
    const dynid h{"[0..9] [h]"};
    EXPECT_TRUE((v <=> h) == std::partial_ordering::unordered);
    EXPECT_FALSE(v == h || v < h || v > h || v == 36);

    EXPECT_EQ(to_string(*dynid::parse("[0..300] 1/10 [km/h]", "10 m/s")), "36.0 km/h");
    EXPECT_EQ(dynid::parse("[0..300] 1/10 [km/h]", "10").error(), error::missing_unit);
    EXPECT_EQ(dynid::parse("[0..300] 1/10 [km/h]", "10 s").error(), error::incompatible_unit);
    EXPECT_EQ(dynid::parse("[0..300] 1/10 [km/h]", "10 fo").error(), error::unknown_unit);
    EXPECT_EQ(dynid::parse("[0..50] [Hz]", "10 Bq").error(), error::incompatible_unit);
    EXPECT_EQ(to_string(*dynid::try_make("[0..9] 1/100 [EUR/kg]", 2.5, units::EUR / si::kilogram)), "2.50 EUR/kg");

    // Points count from an origin; a builtin number from its unit's own.
    dynid t{"[0..400] 1/100 [K] @absolute_zero"};
    ASSERT_TRUE(t.store(20, si::degree_Celsius));
    EXPECT_EQ(to_string(t), "293.15 K");
    EXPECT_EQ(to_string(*dynid::parse("[-50..150] 1/10 [deg_C] @ice_point", "293.15 K")), "20.0 ℃");
    EXPECT_EQ(t.to<double>(si::degree_Celsius), 20.0);
    EXPECT_EQ((t + t).error(), error::incompatible_unit);
    EXPECT_EQ((-t).error(), error::incompatible_unit);
    EXPECT_EQ(to_string(*(t - dynid{"[-50..150] 1/10 [deg_C] @ice_point"})), "20.00 K");

    // As many units and exponents as a unit holds, then an error.
    dynid::result p{dynid{"[1..2] [m^6/s^6]"}};
    int           n = 0;
    for (; p && n < 100; ++n)
        p = *p * *p;
    EXPECT_EQ(p.error(), error::incompatible_unit);
    EXPECT_GT(n, 1);
}

template <class A, class B>
concept addable = requires(const A& a, const B& b) { a + b; };

TEST(DynidTest, mixes_with_quantities_and_points_on_either_side) {
    using speed = id<"[0..100] 1/10 [m/s]">;
    const speed s{10, si::metre / si::second};
    const dynid v{*dynid::parse("[0..300] 1/10 [km/h]", "36 km/h")};
    EXPECT_TRUE(s == v && v == s && s <= v && !(s < v) && v >= s);
    EXPECT_EQ(s + v, v + s);
    EXPECT_EQ((s + v)->type_text(), (v + s)->type_text());
    EXPECT_EQ(s - v, dynid{"[0] [m/s]"});
    EXPECT_EQ(*(s * v), s * s);
    EXPECT_EQ(*(v / s), 1);
    EXPECT_EQ((2_q * v) - s, v);
    dynid sum{v};
    EXPECT_TRUE(sum += s);
    EXPECT_EQ(to_string(sum), "72.0 km/h");

    const id<"[0..50] [deg_C] @ice_point"> t{20, si::degree_Celsius};
    const dynid                             k{*dynid::parse("[-10..10] [K]", "5 K")};
    EXPECT_EQ(to_string(*(t + k)), "25 ℃");
    EXPECT_EQ(k + t, t + k);
    EXPECT_EQ(to_string(*(dynid{t} - t)), "0 ℃");
    EXPECT_EQ(dynid{t}, t);

    static_assert(!addable<dynid, int> && !addable<double, dynid>);
    static_assert(!std::constructible_from<dynid, decltype(1_q * units::e1)>); // it has a direction
}

// Every short change of a good text: refused, or a type whose text is read again as the same type.
TEST(DynidTest, changed_texts) {
    std::mt19937_64   rng{3};
    const std::string good[] = {"[0..100] 1/4 clamp", "[-1..1) 0x1p-15 round_half_away", "(0.5..10.5] <12> wrap",
                                "[7/3] unsafe", "[-1e3..1e3] 1e-3 clamp|round_floor",
                                "[0..300] 1/10 [km/h] clamp", "[0..9] [kg*m^2/s^2]{energy}",
                                "[0..400] 1/100 [K] @absolute_zero", "[0..3] [[pi*s]]", "[0..3] [[1/381*ft]]"};
    const char        some[] = "0123456789.-+/<>[]()|xpe cw_*^@{}msKgk";
    int               read   = 0;
    for (int i = 0; i < 40000; ++i) {
        std::string t = good[rng() % std::size(good)];
        for (auto n = 1 + rng() % 3; n != 0; --n) {
            const auto at = rng() % t.size();
            const char c  = some[rng() % (sizeof some - 1)];
            switch (rng() % 3) {
            case 0: t[at] = c; break;
            case 1: t.insert(at, 1, c); break;
            default: t.erase(at, 1);
            }
            if (t.empty())
                break;
        }
        const auto x = dynid::try_make(t);
        ASSERT_EQ(x.has_value(), id_text_error(t).empty()) << t;
        if (x) {
            ++read;
            const auto y = dynid::try_make(x->type_text());
            ASSERT_TRUE(y) << t << " as " << x->type_text();
            ASSERT_EQ(x->type_text(), y->type_text()) << t;
            ASSERT_EQ(*x, *y) << t;
        }
    }
    EXPECT_GT(read, 100);
}

// ---- The plans against the exact path ----

namespace {

detail::dyn_word word_of(const dynid& x) {
    detail::dyn_word w;
    std::memcpy(&w, static_cast<const void*>(&x), sizeof w);
    return w;
}
std::expected<detail::dyn_word, error> exact_binary(detail::arith_op op, detail::dyn_word a, detail::dyn_word b) {
    const detail::run_time_numbers numbers;
    return detail::exact_binary(op, a, b, detail::result_fit(op, detail::type_of(a), detail::type_of(b)));
}
std::string shown(const std::expected<detail::dyn_word, error>& w) {
    if (!w)
        return error_message(w.error());
    const detail::run_time_numbers numbers;
    const auto                     s = to_string(detail::exact_value(*w));
    const std::string              t{detail::details(detail::type_of(*w)).Text};
    detail::free_word(*w);
    return s + " " + t;
}
std::string exactly(const dynid::result& r) {
    return r ? shown(std::expected<detail::dyn_word, error>{detail::copy_word(word_of(*r))}) : error_message(r.error());
}

// Values around the limits of a type and of 2^k notches from 0.
std::vector<dynid> edges(const std::string& type, std::mt19937_64& rng) {
    std::vector<dynid> v{dynid{type}};
    for (int k : {1, 8, 20, 25, 26, 27, 31, 41, 42, 43, 51, 52, 53, 57, 58, 59, 62, 63, 64, 90})
        for (const char* s : {"", "-"})
            for (int d : {-1, 0, 1}) {
                // 2^k + d notches
                const detail::run_time_numbers numbers;
                const grid&            g = detail::details(detail::type_of(word_of(v[0]))).Grid;
                const auto n = grid_number::add(grid_number{detail::grid_int::shl(1, k)}, d);
                const auto x = grid_number::mul(*s != 0 ? grid_number::neg(n) : n, g.Notch.is_zero() ? 1 : g.Notch);
                if (const auto r = dynid::parse(type, to_string(x), clamp | round_floor); r)
                    v.push_back(*r);
            }
    std::ranges::shuffle(v, rng);
    if (v.size() > 14)
        v.resize(14);
    return v;
}

} // namespace

TEST(DynidTest, plans_equal_the_exact_path) {
    using detail::arith_op;
    std::mt19937_64   rng{11};
    const std::string types[] = {
        "[-4503599627370496..4503599627370496]",
        "[-9223372036854775808..9223372036854775807] round_half_even",
        "[0..18446744073709551615] wrap",
        "[-0x1p70..0x1p70] clamp",
        "[-1000000..1000000] 1/3 round_half_away",
        "[-0x1p40..0x1p40] 1/1024 clamp|round_floor",
        "[-7e17..7e17] 7 wrap|round_ceil",
        "[1/3..99999991/3] 5 clamp|round_half_even",
        "[-1000000..1000000] <1000000> round_half_even",
        "[0x1p62..0x1p63] 1",
        "[17]",
        "[-3/4]",
    };
    for (const auto& s : types)
        for (const auto& t : types) {
            const auto as = edges(s, rng), bs = edges(t, rng);
            for (const dynid& a : as)
                for (const dynid& b : bs) {
                    const auto what = to_string(a) + " " + s + " and " + to_string(b) + " " + t;
                    const auto wa = word_of(a), wb = word_of(b);
                    ASSERT_EQ(exactly(a + b), shown(exact_binary(arith_op::add, wa, wb))) << what;
                    ASSERT_EQ(exactly(a - b), shown(exact_binary(arith_op::sub, wa, wb))) << what;
                    ASSERT_EQ(exactly(a * b), shown(exact_binary(arith_op::mul, wa, wb))) << what;
                    ASSERT_EQ(exactly(a / b), shown(exact_binary(arith_op::div, wa, wb))) << what;
                    ASSERT_EQ(exactly(a % b), shown(exact_binary(arith_op::mod, wa, wb))) << what;
                    const detail::run_time_numbers numbers;
                    const auto                     x = detail::exact_value(wa), y = detail::exact_value(wb);
                    ASSERT_TRUE((a <=> b) == (x <=> y)) << what;
                    const auto& into  = detail::type_of(wa);
                    const auto  check = [&](const char* name, const auto& exact, auto store, auto... flags) {
                        std::string want;
                        if (exact) {
                            const auto p = detail::override_flags(into.Policy, (policy_flag{0} | ... | flags));
                            const auto r = detail::exact_store(into, *exact, p);
                            want         = r ? to_string(*r) : error_message(r.error());
                        } else
                            want = error_message(exact.error());
                        dynid      z{a};
                        const auto status = store(z);
                        const auto got =
                            status ? to_string(detail::exact_value(word_of(z))) : error_message(status.error());
                        ASSERT_EQ(got, want) << name << ", " << what;
                    };
                    using R = std::expected<grid_number, error>;
                    check("store", R{y}, [&](dynid& z) { return z.store(b); });
                    check("clamp", R{y}, [&](dynid& z) { return z.store(b, clamp | round_half_even); },
                          clamp | round_half_even);
                    check("wrap", R{y}, [&](dynid& z) { return z.store(b, wrap | round_ceil); }, wrap | round_ceil);
                    check("+=", detail::exact_operation(arith_op::add, x, y), [&](dynid& z) { return z += b; });
                    check("-=", detail::exact_operation(arith_op::sub, x, y), [&](dynid& z) { return z -= b; });
                    check("*=", detail::exact_operation(arith_op::mul, x, y),
                          [&](dynid& z) -> dynid::status { return z.with(round_half_away) *= b; }, round_half_away);
                    check("/=", detail::exact_operation(arith_op::div, x, y),
                          [&](dynid& z) -> dynid::status { return z.with(clamp | round_toward_zero) /= b; },
                          clamp | round_toward_zero);
                    if (!into.Continuous && !detail::type_of(wb).Continuous)
                        check("%=", detail::exact_operation(arith_op::mod, x, y, into.Policy),
                              [&](dynid& z) { return z %= b; });
                }
        }
}

// The same with units: sums and comparisons in a common unit, products, and stores by a factor and a shift.
TEST(DynidTest, plans_with_units_equal_the_exact_path) {
    using detail::arith_op;
    std::mt19937_64   rng{14};
    const std::string types[] = {
        "[-0x1p60..0x1p60] 1/10 [km/h] clamp|round_half_even",
        "[-1000000..1000000] 1/3 [m/s] round_floor",
        "[-0x1p50..0x1p50] [mi/h] wrap|round_ceil",
        "[-1000000..1000000] <1000000> [m/s] round_half_away",
        "[-0x1p60..0x1p60] 1/100 [deg_C] @ice_point clamp",
        "[-0x1p55..0x1p55] 1/64 [deg_C] @absolute_zero round_half_away",
        "[-0x1p60..0x1p60] [mK] @absolute_zero clamp|round_half_even",
        "[-0x1p50..0x1p50] 1/8 [K]",
        "[-0x1p62..0x1p62]",
        "[-0x1p40..0x1p40] 1/4 [%] round_floor",
    };
    for (const auto& s : types)
        for (const auto& t : types) {
            const auto as = edges(s, rng), bs = edges(t, rng);
            for (const dynid& a : as)
                for (const dynid& b : bs) {
                    const auto what = to_string(a) + " " + s + " and " + to_string(b) + " " + t;
                    const auto wa = word_of(a), wb = word_of(b);
                    ASSERT_EQ(exactly(a + b), shown(exact_binary(arith_op::add, wa, wb))) << what;
                    ASSERT_EQ(exactly(a - b), shown(exact_binary(arith_op::sub, wa, wb))) << what;
                    ASSERT_EQ(exactly(a * b), shown(exact_binary(arith_op::mul, wa, wb))) << what;
                    ASSERT_EQ(exactly(a / b), shown(exact_binary(arith_op::div, wa, wb))) << what;
                    ASSERT_EQ(exactly(a % b), shown(exact_binary(arith_op::mod, wa, wb))) << what;

                    const detail::run_time_numbers numbers;
                    const auto &ta = detail::type_of(wa), &tb = detail::type_of(wb);
                    const auto  x = detail::exact_value(wa), y = detail::exact_value(wb);
                    const auto  c = detail::comparison_fit(&ta, &tb);
                    ASSERT_TRUE((a <=> b)
                                == (c.Code != error{} ? std::partial_ordering::unordered
                                                      : detail::moved(x, c.FA, c.SA) <=> detail::moved(y, c.FB, c.SB)))
                        << what;
                    const auto stored = [&](const detail::dyn_fit& f, const auto& exact, auto store) {
                        std::string want = error_message(f.Code != error{} ? f.Code : error::overflow);
                        if (f.Code == error{}) {
                            const auto r = detail::exact_store(ta, exact(), ta.Policy);
                            want         = r ? to_string(*r) : error_message(r.error());
                        }
                        dynid      z{a};
                        const auto status = store(z);
                        ASSERT_EQ(status ? to_string(detail::exact_value(word_of(z))) : error_message(status.error()),
                                  want)
                            << what;
                    };
                    const auto into = detail::conversion_fit(&tb, ta);
                    stored(into, [&] { return detail::moved(y, into.FA, into.SA); },
                           [&](dynid& z) { return z.store(b); });
                    const auto by = detail::compound_fit(arith_op::add, ta, &tb);
                    stored(by, [&] { return grid_number::add(x, detail::moved(y, by.FB, by.SB)); },
                           [&](dynid& z) { return z += b; });
                }
        }
}

TEST(DynidTest, doubles_equal_the_exact_path) {
    std::mt19937_64 rng{12};
    const char*     types[] = {"[-1000000..1000000] 1/4 clamp", "[-100..100] 1/10", "[-0x1p60..0x1p60] clamp",
                               "[-0x1p50..0x1p50] 1/3 clamp", "[0..1] 0x1p-52 clamp", "[-9000..9000] 7.5 clamp",
                               "[0.5..99.5] 1 clamp", "[-1..1] 1e-15 wrap"};
    for (const char* type : types) {
        const dynid zero{type};
        const auto& t = detail::type_of(word_of(zero));
        for (int i = 0; i < 4000; ++i) {
            // A value on, near and between the notches and their halves.
            const auto n = static_cast<double>(static_cast<std::int64_t>(rng()) >> (rng() % 60));
            double     v = (n + 0.5 * static_cast<double>(rng() % 3)) / (i % 2 != 0 ? 4 : 10);
            for (auto k = rng() % 3; k != 0; --k)
                v = std::nextafter(v, i % 4 < 2 ? 1e300 : -1e300);
            const auto check = [&](policy_flag f, auto... flags) {
                const detail::run_time_numbers numbers;
                const auto  r = detail::exact_store(t, grid_number{v}, detail::override_flags(t.Policy, f));
                dynid       x{zero};
                const auto  s    = x.store(v, flags...);
                const auto  got  = s ? to_string(detail::exact_value(word_of(x))) : error_message(s.error());
                const auto  want = r ? to_string(*r) : error_message(r.error());
                ASSERT_EQ(got, want) << std::hexfloat << v << " into " << type << " under " << f;
            };
            check(0);
            check(round_floor, round_floor);
            check(round_ceil, round_ceil);
            check(round_toward_zero, round_toward_zero);
            check(round_half_away, round_half_away);
            check(round_half_even, round_half_even);
        }
    }
}

// Every value reads as the double nearest to it.
TEST(DynidTest, doubles_out) {
    std::mt19937_64 rng{13};
    for (const char* type : {"[-0x1p70..0x1p70]", "[-0x1p62..0x1p62] 1/3", "[-1000000..1000000] <1000000>",
                             "[0..1] 1e-30"})
        for (const dynid& x : edges(type, rng)) {
            const detail::run_time_numbers numbers;
            EXPECT_EQ(x.to<double>(), detail::nearest_of<double>(detail::exact_value(word_of(x)))) << x << " " << type;
        }
}

// ---- LIBQ_DYNID_TYPE_BITS ----

std::string other_dynid_name(); // dynid_other_bits.cpp
std::string other_dynid_sum();

TEST(DynidTest, the_type_bits_are_part_of_the_name) {
    EXPECT_NE(typeid(dynid).name(), other_dynid_name());
    EXPECT_EQ(other_dynid_sum(), "85 [0..200] 1/4");
}

// ---- Many types, and threads ----

// More types than 10 bits number, made by several threads at once: the same type is one type, and all compute alike.
TEST(DynidTest, types_past_the_inline_ones_from_several_threads) {
    constexpr int            threads = 4, types = 1500;
    std::vector<std::string> out(threads);
    {
        std::vector<std::jthread> run;
        for (int t = 0; t < threads; ++t)
            run.emplace_back([&out, t] {
                dynid sum{"[0..1000000]"};
                for (int i = 0; i < types; ++i) {
                    const dynid x{*dynid::try_make("[0.." + std::to_string(1000 + i) + "]", i % 1000)};
                    if (!(sum += x) || !(sum += *(x * 2_q) - *(x + x)))
                        return;
                    if (x.type_text() != "[0.." + std::to_string(1000 + i) + "]")
                        return;
                }
                out[static_cast<std::size_t>(t)] = to_string(sum);
            });
    }
    for (const auto& s : out)
        EXPECT_EQ(s, "624250"); // 0 + … + 999, and 0 + … + 499
}
