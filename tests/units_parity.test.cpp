// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Parity between num and quantity: every public function of q
// declared outside the units headers (the number's; quantities share the
// namespace), and every public member function of a num, either has a
// quantity form (checked below with a requires-expression) or is listed with
// the reason it has none; and the same between a quantity and a point.
// Reflection lists the functions, so a new one without either fails this test.

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/mdspan.hpp>
#include <q/id/random.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>
#include <q/units/mdspan.hpp>
#include <q/units/random.hpp>

#include "support.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <meta>
#include <random>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

using namespace q;

namespace {
using num     = id<"[0..100]">;
using metres  = id<"[0..100] [m]">;
using km      = id<"[0..10] [km]">;
using seconds = id<"[1..10] [s]">;
using ratio   = id<"[0..100] [%]">;
using celsius = id<"[-40..60] 1/10 [deg_C] @ice_point">;
using kelvin  = id<"[0..500] 1/100 [K] @absolute_zero">;
constexpr auto deg_C = si::degree_Celsius;

// Functions with a quantity form, each checked by a requires-expression.
constexpr std::array with_quantity_form{
    std::string_view{"exact_cast"},
    std::string_view{"conversion_loses"},
    std::string_view{"conversion_overflows"},
    std::string_view{"conversion_rounds"},
    std::string_view{"cross"},
    std::string_view{"div"},
    std::string_view{"divmod"},
    std::string_view{"dot"},
    std::string_view{"end"},
    std::string_view{"lerp"},
    std::string_view{"matrix_product"},
    std::string_view{"matrix_vector_product"},
    std::string_view{"max"},
    std::string_view{"midpoint"},
    std::string_view{"min"},
    std::string_view{"mod"},
    std::string_view{"mul"},
    std::string_view{"parse"},
    std::string_view{"parse_exact"},
    std::string_view{"sum"},
    std::string_view{"to"},
    std::string_view{"to_string"},
    std::string_view{"transform_into"},
    std::string_view{"uniform"},
};

// Functions without one, and why.
struct exception {
    std::string_view Name;
    std::string_view Reason;
};
constexpr std::array num_only{
    // Grids and intervals, not values.
    exception{"hull", "grid algebra"},
    exception{"includes", "grid algebra"},
    exception{"excludes", "grid algebra"},
    exception{"overlaps", "grid algebra"},
    // Vocabulary both share.
    exception{"error_message", "shared vocabulary"},
    exception{"get_error_handler", "shared vocabulary"},
    exception{"set_error_handler", "shared vocabulary"},
    exception{"has_flag", "shared vocabulary"},
    exception{"make_policy", "shared vocabulary"},
    // The raw and the grid of a num; a quantity's is its number's.
    exception{"to_string_debug", "a num's raw and grid"},
    // Index tuples of an mdspan's extents: no values.
    exception{"indices", "index tuples, no values"},
    // Deleted for nums and quantities alike: the functions are math::abs and so on.
    exception{"abs", "deleted, names math::abs"},
    exception{"floor", "deleted, names math::floor"},
    exception{"ceil", "deleted, names math::ceil"},
    exception{"round", "deleted, names math::round"},
    exception{"trunc", "deleted, names math::trunc"},
    exception{"sqrt", "deleted, names math::sqrt"},
};

// Member functions of a num without a quantity counterpart: properties of
// the number in one unit (5 km and 5000 m have other raws and numerators). A quantity's number is numerical_value_in(u), and these are
// its members.
constexpr std::array member_only{
    std::string_view{"raw"},
    std::string_view{"from_raw"},
    std::string_view{"numerator"},
    std::string_view{"denominator"},
};

// The functions with a point form, checked below, and why the others have none.
constexpr std::array with_point_form{
    std::string_view{"exact_cast"},
    std::string_view{"conversion_loses"},
    std::string_view{"conversion_overflows"},
    std::string_view{"conversion_rounds"},
    std::string_view{"end"},
    std::string_view{"lerp"},
    std::string_view{"max"},
    std::string_view{"midpoint"},
    std::string_view{"min"},
    std::string_view{"parse"},
    std::string_view{"parse_exact"},
    std::string_view{"to_string"},
    std::string_view{"uniform"},
};
constexpr std::array quantity_only{
    exception{"sum", "two points have no sum"},
    exception{"mul", "a point has no multiple"},
    exception{"div", "a point has no multiple"},
    exception{"mod", "a point has no multiple"},
    exception{"divmod", "a point has no multiple"},
    exception{"cross", "a point has no multiple"},
    exception{"dot", "a point has no multiple"},
    exception{"matrix_product", "a point has no multiple"},
    exception{"matrix_vector_product", "a point has no multiple"},
    exception{"to", "a point is no number"},
    exception{"transform_into", "its elements are nums and quantities"},
};
constexpr std::array quantity_member_only{
    exception{"numerical_value", "deleted: a number alone has no unit"},
    exception{"numerical_value_in", "p.quantity_from(origin) has it: a point's number needs an origin"},
    exception{"to", "a point is no number"},
};

template <class Q>
concept has_as = requires(const Q& q) { q.template to<int>(); };
template <class A, class B>
concept has_min = requires(const A& a, const B& b) { min(a, b); };
template <class P, class X>
concept can_exact_cast = requires(const X& x) { exact_cast<P>(x); };
template <class P>
concept can_try_make_in_kelvin = requires { P::try_make(300, si::kelvin); };

template <std::size_t N>
constexpr bool listed(const std::array<std::string_view, N>& names, std::string_view n) {
    return std::ranges::find(names, n) != names.end();
}
constexpr bool excepted(std::string_view n) {
    return std::ranges::any_of(num_only, [n](const exception& e) { return e.Name == n; });
}

// Declared in a units header: a quantity's function, not the number's.
consteval bool in_units_header(std::meta::info m) {
    return std::string_view{std::meta::source_location_of(m).file_name()}.contains("/units/");
}

template <std::meta::info Scope, bool Members>
std::vector<std::string> function_names() {
    std::vector<std::string> names;
    template for (constexpr auto m :
                  std::define_static_array(std::meta::members_of(Scope, std::meta::access_context::current()))) {
        if constexpr ((std::meta::is_function_template(m) || std::meta::is_function(m)) &&
                      std::meta::has_identifier(m) && (Members || !in_units_header(m)))
            if constexpr (!Members || std::meta::is_public(m))
                // (Reserved names are the compiler's: GCC lists deduction
                // guides as __dguide_<class>.)
                if (!std::meta::identifier_of(m).starts_with("__"))
                    names.emplace_back(std::meta::identifier_of(m));
    }
    if constexpr (Members) // (a quantity and a point have the members they share from a base)
        template for (constexpr auto b : std::define_static_array(
                          std::meta::bases_of(std::meta::dealias(Scope), std::meta::access_context::current())))
            names.append_range(function_names<std::meta::type_of(b), true>());
    std::ranges::sort(names);
    names.erase(std::ranges::unique(names).begin(), names.end());
    return names;
}
} // namespace

TEST(UnitsParityTest, every_num_function_has_a_quantity_form_or_a_reason) {
    for (const auto& n : function_names<^^q, false>())
        EXPECT_TRUE(listed(with_quantity_form, n) || excepted(n))
            << "q::" << n << " has no quantity form: add one (and list it here) or list why not";
}

TEST(UnitsParityTest, every_num_member_has_a_quantity_member_or_a_reason) {
    const auto quantity_members = function_names<^^metres, true>();
    for (const auto& n : function_names<^^num, true>())
        EXPECT_TRUE(std::ranges::find(quantity_members, n) != quantity_members.end() || listed(member_only, n))
            << "num::" << n << " has no quantity member: add one or list why not";
}

template <std::size_t N>
constexpr bool has_reason(const std::array<exception, N>& names, std::string_view n) {
    return std::ranges::any_of(names, [n](const exception& e) { return e.Name == n; });
}

TEST(UnitsParityTest, every_quantity_function_has_a_point_form_or_a_reason) {
    for (const auto& n : with_quantity_form)
        EXPECT_TRUE(listed(with_point_form, n) || has_reason(quantity_only, n))
            << "q::" << n << " has no point form: add one (and list it here) or list why not";
}

TEST(UnitsParityTest, every_quantity_member_has_a_point_member_or_a_reason) {
    const auto point_members = function_names<^^celsius, true>();
    for (const auto& n : function_names<^^metres, true>())
        EXPECT_TRUE(std::ranges::find(point_members, n) != point_members.end() || has_reason(quantity_member_only, n))
            << "quantity::" << n << " has no point member: add one or list why not";
}

// Each listed quantity form compiles.
TEST(UnitsParityTest, the_quantity_forms_compile) {
    std::mt19937_64 rng{42};
    metres          m{40, si::metre};
    km              k{1, si::kilo(si::metre)};
    error           ec{};

    // Members: the one-shot policy, the policy handles and the hooks.
    static_assert(requires { metres{150, si::metre, clamp}; });
    static_assert(requires { metres{k, clamp}; });
    static_assert(requires { m.with(clamp) = k; });
    static_assert(requires { m.with(clamp) += k; });
    static_assert(requires { m.with(clamp) *= 2_q; });
    static_assert(requires { m.on_error(ec) = k; });
    static_assert(requires { m.on_clamp([](auto&, auto) {}) *= 2_q; });
    static_assert(requires { metres::try_make(5, si::metre); });
    static_assert(requires(ratio r) { r.to<int>(round_floor); });
    static_assert(requires(ratio r) { r.to<int>(); });
    static_assert(requires(ratio r) { to<int>(r, round_floor); });
    static_assert(requires(ratio r) { to<double>(r); });
    static_assert(!has_as<metres>); // a length is no number

    // Free functions.
    static_assert(requires { exact_cast<metres>(5_q * si::metre); });
    static_assert(requires { exact_cast<metres>(k); });
    static_assert(requires { min(m, k); });
    static_assert(requires { max(m, k); });
    static_assert(requires { midpoint(m, k); });
    static_assert(!has_min<metres, seconds>); // other dimensions
    static_assert(requires { conversion_overflows<metres>(5, si::metre); });
    static_assert(requires { conversion_rounds<metres>(5, si::metre); });
    static_assert(requires { conversion_loses<metres>(5, si::metre); });
    static_assert(requires(std::vector<metres> v) { sum<id<"[0..1000] [m]">>(v); });
    static_assert(requires { mul<metres>(m, 2_q); });
    static_assert(requires { div<metres>(m, 2_q); });
    static_assert(requires { divmod(m, k); });
    static_assert(requires { mod(k, m); });
    static_assert(requires(seconds s) { div(m, s, round_floor); });
    static_assert(requires(seconds s) { div(m, s, ec); });
    static_assert(requires { div(m, 2_q, round_floor); });
    static_assert(requires(seconds s) { div(2_q, s, round_floor); });
    static_assert(requires { lerp(m, k, 0.5_q); });
    static_assert(requires { parse<metres>("5"); });
    static_assert(requires { parse_exact<metres>("5"); });
    static_assert(requires { to_string(m); });
    static_assert(requires { uniform<metres>(rng); });
    static_assert(requires(cursor<metres, 10> c) { end(c); });

    // mdspan: the algorithms take quantity elements (units/mdspan.hpp).
    using vec   = std::mdspan<metres, std::extents<std::size_t, 2>>;
    using mat   = std::mdspan<metres, std::extents<std::size_t, 2, 2>>;
    using area  = std::mdspan<id<"[0..100000] [m^2]">, std::extents<std::size_t, 2>>;
    using areas = std::mdspan<id<"[0..100000] [m^2]">, std::extents<std::size_t, 2, 2>>;
    static_assert(requires(vec v) { sum(v); });
    static_assert(requires(vec v) { dot(v, v); });
    static_assert(requires(mat a, vec v, area y) { matrix_vector_product(a, v, y); });
    static_assert(requires(mat a, areas c) { matrix_product(a, a, c); });
    static_assert(requires(vec v) { transform_into(v, v, [](metres x) { return x; }); });
}

// The new forms do what the num forms do.
TEST(UnitsParityTest, the_new_forms_work) {
    metres m{40, si::metre};
    km     k{1, si::kilo(si::metre)};

    // Unary + on a quantity and on a num: the value itself.
    static_assert(std::same_as<decltype(+m), metres>);
    EXPECT_TRUE(+m == m);
    EXPECT_TRUE(+num{7} == num{7});

    m.with(clamp) = k; // 1 km is 1000 m: clamped to 100 m
    EXPECT_TRUE(m == 100_q * si::metre);
    m.with(clamp) *= 0_q;
    EXPECT_TRUE(m == 0_q * si::metre);
    m.with(wrap) += 105_q * si::metre; // the period is 101
    EXPECT_TRUE(m == 4_q * si::metre);

    error ec{};
    m.on_error(ec) = k;
    EXPECT_EQ(ec, error::overflow);
    EXPECT_TRUE(m == 4_q * si::metre);

    EXPECT_TRUE(exact_cast<metres>(7_q * si::metre) == 7_q * si::metre);
    EXPECT_EQ(exact_cast<metres>(k).error(), error::overflow);

    EXPECT_TRUE(min(m, k) == 4_q * si::metre);
    EXPECT_TRUE(max(m, k) == k);
    EXPECT_TRUE(midpoint(m, k) == 502_q * si::metre);

    const ratio r{25, percent}; // 25 %: the number 1/4
    EXPECT_EQ(r.to<double>(), 0.25);
    EXPECT_EQ((r.to<int>(round_half_away)), 0);
    EXPECT_EQ((to<int>(r, round_ceil)), 1);
    EXPECT_EQ(r.to<int>().error(), error::rounding_error); // 1/4 is no int without a rounding

    std::mt19937_64 rng{7};
    for (int i = 0; i < 100; ++i) {
        const auto u = uniform<metres>(rng);
        EXPECT_TRUE(u >= 0_q * si::metre && u <= 100_q * si::metre);
    }
}

// mod and div with a per-call policy: remainders in the common unit, quotients
// with the units divided, a number scaling; a hook is rejected.
template <class A, class B, class H>
concept mod_with = requires(const A& a, const B& b, H h) { mod(a, b, h); };

TEST(UnitsParityTest, per_call_arithmetic) {
    const metres m{40, si::metre};
    const km     k{1, si::kilo(si::metre)};
    using per_s = id<"[1..10] [s]">;
    const per_s s{3, si::second};

    EXPECT_TRUE(mod(k, m) == 0_q * si::metre);
    EXPECT_TRUE(div(m, s, round_floor) == 13_q * si::metre / si::second);
    EXPECT_TRUE(div(m, s, round_ceil) == 14_q * si::metre / si::second);
    EXPECT_TRUE(div(m, id<"[1..10]">{3}, round_floor) == 13_q * si::metre);
    EXPECT_TRUE(div(30_q, s, round_floor) == 10_q / si::second);

    error      ec{};
    const auto z = div(m, id<"[0..10] [s]">{0, si::second}, ec);
    EXPECT_EQ(ec, error::division_by_zero);
    (void)z;

    static_assert(!mod_with<metres, km, decltype(q::detail::on_clamp([](auto&, auto) {}))>);
}

// cursor<Q, Step>, values<Q> and end(t) on a quantity: the number's grid,
// yielding quantities; Step is a number in Q's unit.
TEST(UnitsParityTest, cursors_and_values_over_quantities) {
    using s_t = id<"[0..2] 1/4 [s] round_half_away">;
    std::vector<s_t> seen;
    for (cursor<s_t, rational{1, 2}> t; t != end(t); ++t)
        seen.push_back(*t);
    ASSERT_EQ(seen.size(), 5u);
    EXPECT_TRUE(seen.front() == 0_q * si::second);
    EXPECT_TRUE(seen.back() == 2_q * si::second);
    EXPECT_TRUE((seen[1] == 0.5_q * si::second));

    static_assert(std::ranges::random_access_range<decltype(values<s_t>)>);
    static_assert(std::ranges::borrowed_range<decltype(values<s_t>)>);
    static_assert(std::same_as<std::ranges::range_value_t<decltype(values<s_t>)>, s_t>);
    EXPECT_EQ(values<s_t>.size(), 9u);
    EXPECT_TRUE(values<s_t>.back() == 2_q * si::second);
    EXPECT_EQ(std::ranges::find(values<s_t>, s_t{rational{3, 4}, si::second}) - values<s_t>.begin(), 3);

    // A quantity's ++ steps one notch of its number, as a num's does.
    id<"[0..2] 1/4 [s] round_half_away|clamp"> q{
        0, si::second}; // (++ names its range handling)
    ++q;
    EXPECT_TRUE((q == 0.25_q * si::second));
}

// std::hash and std::numeric_limits of a quantity: its number's, the limits
// as quantities.
TEST(UnitsParityTest, hash_and_numeric_limits) {
    std::unordered_set<metres> set{metres{3, si::metre}, metres{4, si::metre}, metres{3, si::metre}};
    EXPECT_EQ(set.size(), 2u);
    EXPECT_EQ(std::hash<metres>{}(metres{7, si::metre}), std::hash<num>{}(num{7}));

    using lim = std::numeric_limits<metres>;
    static_assert(lim::is_specialized && lim::is_integer && lim::is_exact && !lim::is_signed);
    static_assert(std::same_as<decltype(lim::max()), metres>);
    EXPECT_TRUE(lim::max() == 100_q * si::metre);
    EXPECT_TRUE(lim::lowest() == 0_q * si::metre);
    EXPECT_TRUE(lim::epsilon() == 0_q * si::metre);
    EXPECT_EQ(lim::digits, std::numeric_limits<num>::digits);
}

// A quantity's on_clamp passes the overshoot as a quantity in its unit and
// kind, exactly; on_wrap's carry stays a count of periods.
TEST(UnitsParityTest, clamp_overshoot_is_a_quantity) {
    metres m{40, si::metre};
    bool   exact = false;
    m.on_clamp([&](metres& self, auto over) {
        static_assert(quantity_like<decltype(over)>);
        static_assert(decltype(over)::reference == metres::reference);
        exact = &self == &m && over == 900_q * si::metre; // 1 km is 1000 m: 900 m past 100 m
    })           = km{1, si::kilo(si::metre)};
    EXPECT_TRUE(exact);
    EXPECT_TRUE(m == 100_q * si::metre);

    using turn = id<"[0..59] [s] wrap">;
    turn t{0, si::second};
    t.on_wrap([&](auto&, auto carry) {
        static_assert(!quantity_like<decltype(carry)>);
        exact = carry == 2;
    }) = 125_q * si::second;
    EXPECT_TRUE(exact);
}

// A number on a finer notch reports; one that can never fit does not compile (nums: conversions.test.cpp, MayStoreTest).
template <class T, class X, class U>
constexpr bool can_try_make = requires(X x, U u) { T::try_make(x, u); };
template <class T, class X>
constexpr bool can_try_make_alone = requires(X x) { T::try_make(x); };
template <class T, class X>
constexpr bool can_report = requires(T t, X x, error& e) { t.on_error(e) = x; };
template <class T, class X>
constexpr bool can_cast_exactly = requires(X x) { exact_cast<T>(x); };
template <class T, class X>
constexpr bool can_value_cast = requires(X x) { value_cast<T>(x); };

TEST(UnitsParityTest, a_finer_quantity_or_point_reports) {
    using halves = id<"[0..100] 1/2">;
    using odd    = id<"[0.5..99.5] 1">; // never whole
    const halves on{4}, off{4.5_q};
    EXPECT_TRUE((metres::try_make(on, si::metre) == metres{4, si::metre}));
    EXPECT_EQ(metres::try_make(off, si::metre).error(), error::rounding_error);
    metres m{7, si::metre};
    error  ec{};
    m.on_error(ec) = off * si::metre;
    EXPECT_TRUE(ec == error::rounding_error && m == 7_q * si::metre);
    ec = {};
    m.on_error(ec) = on * si::metre;
    EXPECT_TRUE(ec == error{} && m == 4_q * si::metre);
    EXPECT_EQ(value_cast<metres>(off * si::metre).error(), error::rounding_error);
    // A quantity has its unit already: value_cast stores it, try_make takes a number.
    static_assert(can_value_cast<metres, metres> && !can_try_make_alone<metres, metres>
                  && !can_try_make<metres, metres, decltype(clamp)>);

    static_assert(!can_try_make<metres, odd, decltype(si::metre)>);
    static_assert(!can_try_make<metres, decltype(550_q), decltype(si::centi(si::metre))>);
    static_assert(can_try_make<metres, decltype(500_q), decltype(si::centi(si::metre))>);
    using odd_metres = decltype(odd{} * si::metre);
    static_assert(!can_report<metres, odd_metres> && !can_cast_exactly<metres, odd_metres>);
    static_assert(!can_value_cast<metres, odd_metres>);

    using fine = id<"[-40..60] 1/100 [deg_C] @ice_point">; // celsius: tenths
    using miss = id<"[-39.95..59.95] 1/10 [deg_C] @ice_point">;
    celsius    c{0, deg_C};
    const fine x{21.25_q, deg_C}, y{21.5_q, deg_C};
    c.on_error(ec) = x;
    EXPECT_TRUE(ec == error::rounding_error && (c == celsius{0, deg_C}));
    EXPECT_TRUE((exact_cast<celsius>(y) == celsius{21.5_q, deg_C}));
    static_assert(!can_report<celsius, miss> && !can_cast_exactly<celsius, miss>);
}

// Points store, report and hook as quantities do; a point in another unit or from another origin converts exactly
// first.
TEST(UnitsParityTest, points_store_as_quantities_do) {
    // A run-time number, checked.
    double reading = 21.5;
    const auto ok = celsius::try_make(reading, deg_C);
    static_assert(std::same_as<decltype(ok), const std::expected<celsius, error>>);
    ASSERT_TRUE(ok.has_value());
    EXPECT_TRUE((*ok == celsius{21.5_q, deg_C}));
    EXPECT_EQ(celsius::try_make(reading + 100, deg_C).error(), error::overflow);
    EXPECT_EQ(celsius::try_make(21.25, deg_C).error(), error::rounding_error);
    EXPECT_TRUE((*celsius::try_make(reading + 100, deg_C, clamp) == celsius{60, deg_C}));
    EXPECT_TRUE((*celsius::try_make(21.25, deg_C, clamp | round_floor) == celsius{21.2_q, deg_C}));
    EXPECT_EQ(celsius::try_make(std::numeric_limits<double>::quiet_NaN(), deg_C).error(), error::not_finite);

    // One assignment under other flags; the source is a kelvin point.
    celsius      p{0, deg_C};
    const kelvin hot{400, si::kelvin}, cool{293.17_q, si::kelvin}; // 126.85 and 20.02 degrees
    p.with(clamp | round_floor) = hot;
    EXPECT_TRUE((p == celsius{60, deg_C}));
    p.with(clamp | round_floor) = cool;
    EXPECT_TRUE((p == celsius{20, deg_C}));
    p.with(clamp) += 80_q * si::kelvin;
    EXPECT_TRUE((p == celsius{60, deg_C}));
    p.with(make_policy<wrap>()) += 0.1_q * si::kelvin; // one notch past the top
    EXPECT_TRUE((p == celsius{-40, deg_C}));

    // The channels: an error&, an error_set, a function.
    error ec{};
    p.on_error(ec, round_floor) = hot;
    EXPECT_EQ(ec, error::overflow);
    EXPECT_TRUE((p == celsius{-40, deg_C})); // a failed store changes nothing
    ec = error{};
    p.on_error(ec) -= 1_q * si::kelvin;
    EXPECT_EQ(ec, error::overflow);
    error_set errors;
    p.on_error(errors) -= 1_q * si::kelvin;
    EXPECT_TRUE(errors.contains(error::overflow));
    p.on_error([](celsius& self, error e, auto) {
        EXPECT_EQ(e, error::overflow);
        self = celsius{1, deg_C};
    }) -= 1_q * si::kelvin;
    EXPECT_TRUE((p == celsius{1, deg_C}));

    // The hooks get the point, then the overshoot (a difference) or the carry.
    bool seen = false;
    p.on_clamp([&](celsius& self, auto over) {
        static_assert(quantity_like<decltype(over)>);
        seen = &self == &p && over == 1_q * si::kelvin;
    }) += 60_q * si::kelvin;
    EXPECT_TRUE((seen && p == celsius{60, deg_C}));
    seen = false;
    p.on_wrap([&](celsius& self, auto carry) { seen = &self == &p && carry == 1; }) += 0.1_q * si::kelvin;
    EXPECT_TRUE((seen && p == celsius{-40, deg_C}));

    // Construction and casts from another point.
    EXPECT_TRUE((celsius{hot, clamp | round_floor} == celsius{60, deg_C}));
    EXPECT_TRUE((celsius{cool, clamp | round_ceil} == celsius{20.1_q, deg_C}));
    EXPECT_EQ(exact_cast<celsius>(cool).error(), error::rounding_error);
    EXPECT_TRUE((*exact_cast<celsius>(kelvin{293.15_q, si::kelvin}) == celsius{20, deg_C}));
    using rounded = id<"[-40..60] 1/10 [deg_C] @ice_point round_half_away">;
    EXPECT_TRUE((*value_cast<rounded>(cool) == celsius{20, deg_C}));
    EXPECT_EQ(value_cast<rounded>(hot).error(), error::overflow);
    static_assert(!std::constructible_from<celsius, kelvin> && !std::convertible_to<kelvin, celsius>);
    // Points of two absolute origins never meet.
    using height = id<"[0..100] [m] @0">;
    static_assert(!can_exact_cast<celsius, height>);
    static_assert(!has_min<height, celsius>);
    static_assert(!can_try_make_in_kelvin<celsius>); // 300 K from the ice point?
}

TEST(UnitsParityTest, the_point_forms_work) {
    const celsius a{20, deg_C}, b{25.5_q, deg_C};
    const kelvin  k{295.15_q, si::kelvin}; // 22 degrees

    EXPECT_TRUE(min(a, b) == a && max(a, b) == b);
    EXPECT_TRUE(min(a, k) == a && max(a, k) == k && min(k, a) == a);
    static_assert(decltype(min(a, k))::origin->Name == "ice_point"); // the first one's origin
    static_assert(decltype(min(k, a))::origin->Name == "absolute_zero");
    EXPECT_TRUE((midpoint(a, b) == point<deg_C>(22.75_q)));
    EXPECT_TRUE((midpoint(a, k) == point<deg_C>(21_q)));
    EXPECT_TRUE((lerp(a, b, "1/11"_q) == point<deg_C>(20.5_q)));

    EXPECT_TRUE(conversion_overflows<celsius>(61, deg_C) && !conversion_overflows<celsius>(60, deg_C));
    EXPECT_TRUE(conversion_rounds<celsius>(0.25, deg_C) && conversion_loses<celsius>(0.25, deg_C));

    // Every value, and a cursor over them.
    using day = id<"[-1..1] 1/2 [deg_C] @ice_point">;
    static_assert(std::ranges::random_access_range<decltype(values<day>)>);
    static_assert(std::same_as<std::ranges::range_value_t<decltype(values<day>)>, day>);
    EXPECT_EQ(values<day>.size(), 5u);
    EXPECT_TRUE((values<day>.front() == day{-1, deg_C} && values<day>.back() == day{1, deg_C}));
    std::vector<day> seen;
    for (cursor<day> c; c != end(c); ++c)
        seen.push_back(*c);
    EXPECT_TRUE(std::ranges::equal(seen, values<day>));
    int coarse = 0;
    for (cursor<day, 1> c; c != end(c); ++c)
        ++coarse;
    EXPECT_EQ(coarse, 3);
    id<"[-1..1] 1/2 [deg_C] @ice_point clamp"> step{1, deg_C};
    --step;
    EXPECT_TRUE((step == day{0.5_q, deg_C}));

    std::mt19937_64 rng{7};
    bool            low = false, high = false;
    for (int i = 0; i < 200; ++i) {
        const auto u = uniform<day>(rng);
        low |= u == day{-1, deg_C};
        high |= u == day{1, deg_C};
    }
    EXPECT_TRUE(low && high);
    EXPECT_TRUE(parse<celsius>("21.5 deg_C").has_value() && parse_exact<celsius>("21.5 deg_C").has_value());
}

TEST(UnitsParityTest, hash_and_numeric_limits_of_points) {
    using lim = std::numeric_limits<celsius>;
    static_assert(lim::is_specialized && lim::is_exact && lim::is_signed);
    static_assert(std::same_as<decltype(lim::max()), celsius>);
    EXPECT_TRUE((lim::max() == celsius{60, deg_C}));
    EXPECT_TRUE((lim::lowest() == celsius{-40, deg_C}));
    EXPECT_TRUE((lim::min() == celsius{std::numeric_limits<celsius::quantity_type>::min()}));
    std::unordered_set<celsius> set{celsius{3, deg_C}, celsius{4, deg_C}, celsius{3, deg_C}};
    EXPECT_EQ(set.size(), 2u);
}

// The limits and the notch of a type with a unit carry it: quantities, and a point's limits points.
template <class T>
concept has_grid = requires { grid_of<T>; };
template <class T>
concept has_limits = requires {
    lower_of<T>;
    upper_of<T>;
    notch_of<T>;
};
TEST(UnitsParityTest, limits_have_the_unit) {
    static_assert(has_limits<num> && has_limits<metres> && has_limits<celsius> && !has_limits<int>);
    static_assert(has_grid<num> && !has_grid<metres> && !has_grid<celsius>); // a grid has no unit: grid_of<Q::rep>
    static_assert(std::same_as<decltype(lower_of<num>), const grid_number>);
    static_assert(lower_of<metres> == 0_q * si::metre && upper_of<metres> == 100_q * si::metre);
    static_assert(upper_of<const metres&> == upper_of<metres>);
    static_assert(upper_of<km> == 10'000_q * si::metre && notch_of<km> == 1_q * si::kilo(si::metre));
    static_assert(point_like<decltype(upper_of<celsius>)> && quantity_like<decltype(notch_of<celsius>)>);
    static_assert(upper_of<celsius> == point<deg_C>(60_q) && lower_of<celsius> == point<deg_C>(-40_q));
    static_assert(notch_of<celsius> == 0.1_q * si::kelvin);
    EXPECT_TRUE(upper_of<metres> == std::numeric_limits<metres>::max());
    EXPECT_TRUE(upper_of<celsius> == std::numeric_limits<celsius>::max());

    // policy_of too: it answered "no flags" for a type with a unit.
    static_assert(has_flag(policy_of<id<"[0..9] [m] clamp">>, clamp) && policy_of<metres> == checked);
    static_assert(has_flag(policy_of<id<"[0..9] [K] @absolute_zero wrap">>, wrap));
    static_assert(!has_flag(policy_of<id<"[0..9] [m] unsafe">>, checked));
}

TEST(UnitsParityTest, steps_of_quantities_and_points) {
    static_assert(step_count_of<metres> == 100 && step_count_of<celsius> == 1000);
    static_assert(std::same_as<step_t<metres>, step_t<num>>);
    const metres m{7, si::metre};
    EXPECT_TRUE(m.step() == 7);
    static_assert(std::same_as<decltype(metres::from_step(m.step())), metres>); // every step is a value
    EXPECT_TRUE(metres::from_step(m.step()) == m);
    EXPECT_EQ(metres::from_step(101).error(), error::overflow);
    EXPECT_TRUE(metres::from_step(101, clamp) == upper_of<metres>);
    const celsius c{-39.5, deg_C};
    EXPECT_TRUE(c.step() == 5);
    EXPECT_TRUE(celsius::from_step(c.step()) == c);
    EXPECT_TRUE(*celsius::from_step(1000) == upper_of<celsius>);
}

template <class A, class B>
concept can_mod_assign = requires(A& a, const B& b) { a %= b; };
TEST(UnitsParityTest, modulo_assignment) {
    metres m{17, si::metre};
    m %= 5_q * si::metre;
    EXPECT_TRUE(m == 2_q * si::metre);
    m = metres{17, si::metre};
    m %= si::metre; // a unit is one of itself
    EXPECT_TRUE(m == 0_q * si::metre);
    // A divisor whose grid holds 0 names a channel, as on a num.
    static_assert(!can_mod_assign<metres, metres> && !can_mod_assign<num, num>);
    static_assert(!can_mod_assign<metres, seconds> && !can_mod_assign<metres, num>);
    error ec{};
    m = metres{17, si::metre};
    m.on_error(ec) %= metres{0, si::metre};
    EXPECT_EQ(ec, error::division_by_zero);
    ec = error{};
    m.on_error(ec) %= metres{5, si::metre};
    EXPECT_TRUE(ec == error{} && m == 2_q * si::metre);
}

template <class Q, class A, class B>
constexpr bool can_mul = requires(const A& a, const B& b) { mul<Q>(a, b); };

// A number times an angle is an angle, in the named product as in the operator, and a unit is no operand.
TEST(UnitsParityTest, named_products_keep_the_kind) {
    using arcs = id<"[-100..100] 1/100 [arcsec] round_half_away">;
    using num  = id<"[-10..10] 1/8">;
    const arcs a{2.25, si::arcsecond};
    const num  n{1.5};
    static_assert(std::same_as<decltype(mul<arcs>(num{}, a, clamp)), arcs>);
    EXPECT_TRUE(mul<arcs>(n, a).value() == arcs(3.38_q * si::arcsecond)); // 3.375
    EXPECT_TRUE(mul<arcs>(a, n).value() == arcs(3.38_q * si::arcsecond));
    EXPECT_TRUE(div<arcs>(a, n).value() == arcs(1.5_q * si::arcsecond));
    EXPECT_TRUE(mul<arcs::rep>(n, a).value() == arcs(3.38_q * si::arcsecond));
    static_assert(!can_mul<arcs, num, std::remove_cvref_t<decltype(si::arcsecond)>>);
}

// value_cast and sum take a flag for the store, as T{v, clamp} does.
TEST(UnitsParityTest, casts_and_sums_take_a_flag) {
    const km two{2, si::kilo(si::metre)};
    static_assert(std::same_as<decltype(value_cast<metres>(two, clamp)), metres>); // cannot fail
    EXPECT_TRUE(value_cast<metres>(two, clamp) == 100_q * si::metre);
    EXPECT_EQ(value_cast<metres>(two).error(), error::overflow);
    const id<"[0..9] 1/4 [m]"> d{2.75, si::metre};
    EXPECT_TRUE(value_cast<id<"[0..9]">>(d, round_ceil) == 3_q * si::metre);
    EXPECT_TRUE(value_cast<metres>(d, round_floor) == 2_q * si::metre);
    const std::vector<km> v{two, two};
    EXPECT_TRUE(sum<metres>(v, clamp) == 100_q * si::metre);
    const kelvin hot{400, si::kelvin};
    EXPECT_TRUE((value_cast<celsius>(hot, clamp | round_floor) == celsius{60, deg_C}));
}

// A cursor over a quantity or a point is an iterator with end(t) as its sentinel, as one over a num is.
TEST(UnitsParityTest, a_cursor_over_a_quantity_is_a_range) {
    using minutes = cursor<id<"[0..60] [min]">, 15>;
    using oven    = cursor<id<"[-40..60] 0.5 [deg_C] @ice_point">, 50>;
    static_assert(std::bidirectional_iterator<minutes> && std::sentinel_for<decltype(end(minutes{})), minutes>);
    static_assert(std::bidirectional_iterator<oven> && std::sentinel_for<decltype(end(oven{})), oven>);
    static_assert(std::same_as<std::iter_value_t<minutes>, std::remove_cvref_t<decltype(*minutes{})>>);
    static_assert(!std::input_or_output_iterator<id<"[0..60] [min]">>); // only a cursor

    const minutes              t;
    const std::ranges::subrange quarters{t, end(t)};
    EXPECT_EQ(std::ranges::distance(quarters), 5);
    EXPECT_TRUE(std::ranges::max(quarters) == 60_q * si::minute);
    const oven c;
    EXPECT_EQ(std::ranges::distance(c, end(c)), 3); // -40, 10, 60
}
