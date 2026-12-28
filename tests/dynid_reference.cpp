// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "dynid_reference.hpp"

#include <q/id.hpp>
#include <q/id/io.hpp>
#if DYNID_PART >= 6
  #include <q/units.hpp>
  #include <q/units/international.hpp>
  #include <q/units/io.hpp>
#endif

#include <cstdint>
#include <limits>
#include <random>
#include <type_traits>
#include <utility>

// DYNID_PART 0 and 1: the operators on half of the types each; 2 to 5: the stores into a quarter of them each.
// With units: 6 and 7 the operators, 8 the stores.
using namespace q;

namespace {

#if DYNID_PART < 6
constexpr key types[] = {
    "[0]",
    "[5]",
    "[-2/3] round_floor",
    "[0..100]",
    "[-100..100] clamp",
    "[1..10]",
    "[0..359] wrap",
    "[-8..7] round_half_even",
    "[0..100] 1/4 clamp",
    "[-1..1) 1/32768 round_half_away",
    "[0.5..10.5] 1",
    "[-7/3..11/3] 2/3 round_ceil",
    "[-10..10] 1/10 clamp|round_half_even",
    "[10..90] 20 wrap|round_toward_zero",
    "[-3..3] <7>",
    "[1/7..5/3] <21> clamp|round_half_away",
    "[-1000..1000] <1000> wrap|round_floor",
    "[-2147483648..2147483647]",
    "[0..18446744073709551615] clamp",
    "[-9223372036854775808..9223372036854775807]",
    "[0..0x1p100] round_floor",
    "[-1..1] 1e-18 clamp",
    "(0..1) 0x1p-80",
    "[0..1] <0x1p70>",
};
#else
constexpr key types[] = {
    "[0..300] 1/10 [km/h]",
    "[-100..100] 1/4 [m/s] clamp|round_half_away",
    "[0..24] 1/60 [h]",
    "[-1000..1000] 1/100 [m] wrap",
    "[0..500] [m]{height}",
    "[0..360) 1/8 [deg] wrap",
    "[0..100] 1/2 [%]",
    "[0..100] 1/4",
    "[-5..5] [J]",
    "[-5..5] 1/2 [N*m]{torque}",
    "[-50..150] 1/10 [deg_C] @ice_point",
    "[0..400] 1/100 [K] @absolute_zero",
    // Only for stores:
    "[-4..4] 1e-6 [rad]",
    "[1..100] 1/10 [Hz]",
    "[0..50] [Bq]",
    "[1..5] <100> [kg]",
    "[0..3] 1/1000 [[1/381*ft]]",
    "[-10..10] 1/10 [K]",
};
constexpr std::size_t operator_types = 12;
#endif
constexpr std::size_t count = std::size(types);

// Values of T: both limits, 0 where it is one, and some between.
template <class T>
std::vector<T> samples(std::mt19937_64& rng, int more) {
    std::vector<T> v{T{}};
    v.push_back(std::numeric_limits<T>::min());
    v.push_back(std::numeric_limits<T>::max());
    if constexpr (lower_of<T> != upper_of<T>)
        for (int i = 0; i < more; ++i) {
            const auto f = id<"[0..1] 1/1099511627776">::from_step(static_cast<std::uint64_t>(rng() >> 24)).value();
            const auto x = std::cw<lower_of<T>> + f * std::cw<upper_of<T> - lower_of<T>>;
            v.push_back(T::try_make(x, clamp | round_half_away).value());
        }
    return v;
}

template <class T>
std::string type_text() {
#if DYNID_PART < 6
    return std::string{key{grid_of<T>, policy_of<T>}.text()};
#else
    return []<key K>(const id<K>*) { return std::string{K.text()}; }(static_cast<const T*>(nullptr));
#endif
}
#if DYNID_PART >= 6
template <class T>
    requires quantity_like<T> || point_like<T>
std::vector<T> samples(std::mt19937_64& rng, int more) {
    std::vector<T> v;
    if constexpr (point_like<T>)
        for (const auto& q : samples<typename T::quantity_type>(rng, more))
            v.push_back(T{q});
    else
        for (const auto& n : samples<typename T::rep>(rng, more))
            v.push_back(detail::quantity_access::make<T>(n));
    return v;
}
#endif

template <key A, key B>
void add_operators(std::vector<operator_case>& out, std::mt19937_64& rng) {
    using X = id<A>;
    using Y = id<B>;
    for (const X& a : samples<X>(rng, 2))
        for (const Y& b : samples<Y>(rng, 2)) {
            const auto add = [&](char op, const auto& result) {
                using R = std::remove_cvref_t<decltype(result)>;
                operator_case c{type_text<X>(), to_string(a), type_text<Y>(), to_string(b), op, "", ""};
                if constexpr (requires { result.has_value(); }) {
                    if (result) {
                        c.type  = type_text<typename R::value_type>();
                        c.value = to_string(*result);
                    }
                } else {
                    c.type  = type_text<R>();
                    c.value = to_string(result);
                }
                out.push_back(std::move(c));
            };
            const auto none = [&](char op) {
                out.push_back({type_text<X>(), to_string(a), type_text<Y>(), to_string(b), op, "", ""});
            };
#define OPERATOR(op, symbol)                                                                                       \
    if constexpr (requires { a op b; })                                                                            \
        add(symbol, a op b);                                                                                       \
    else                                                                                                           \
        none(symbol);
            OPERATOR(+, '+')
            OPERATOR(-, '-')
            OPERATOR(*, '*')
            OPERATOR(/, '/')
            OPERATOR(%, '%')
#undef OPERATOR
            std::string order = "?";
            if constexpr (requires { a <=> b; })
                order = a <=> b < 0 ? "-1" : a <=> b > 0 ? "1" : "0";
            out.push_back({type_text<X>(), to_string(a), type_text<Y>(), to_string(b), '<', "order", order});
        }
}

template <class T, class S, class... F>
void add_store(std::vector<store_case>& out, const char* source_type, const std::string& source, const char* flags,
               const S& s, F... f) {
    if constexpr (requires { T::try_make(s, f...); }) {
        const auto r = T::try_make(s, f...);
        out.push_back({source_type, source, "", type_text<T>(), flags, r ? to_string(*r) : "",
                       r ? "" : error_message(r.error())});
    }
}
template <class T, class S>
void add_stores(std::vector<store_case>& out, const char* source_type, const std::string& source, const S& s) {
    add_store<T>(out, source_type, source, "", s);
    add_store<T>(out, source_type, source, "clamp", s, clamp);
    constexpr bool point = lower_of<T> == upper_of<T>; // it has no period to fold by
    if constexpr (!point)
        add_store<T>(out, source_type, source, "wrap", s, wrap);
    add_store<T>(out, source_type, source, "round_floor", s, round_floor);
    add_store<T>(out, source_type, source, "round_ceil", s, round_ceil);
    add_store<T>(out, source_type, source, "round_half_even", s, round_half_even);
    add_store<T>(out, source_type, source, "clamp|round_half_away", s, clamp | round_half_away);
    if constexpr (!point)
        add_store<T>(out, source_type, source, "wrap|round_toward_zero", s, wrap | round_toward_zero);
}

template <key S, key T>
void add_num_stores(std::vector<store_case>& out, std::mt19937_64& rng) {
    static const std::string source_type{type_text<id<S>>()};
    if constexpr (lower_of<id<T>> != upper_of<id<T>> || (policy_of<id<T>> & wrap) == 0)
        for (const auto& s : samples<id<S>>(rng, 3))
            add_stores<id<T>>(out, source_type.c_str(), to_string(s), s);
}

// A quantity on a continuous grid, which has no remainder.
template <class T>
constexpr bool of_fractions = false;
#if DYNID_PART >= 6
template <quantity_like T>
constexpr bool of_fractions<T> = !detail::notched<typename T::rep>;
#endif

// x op= s from a value of x's type, under its policy and under another rounding.
template <key S, key T>
void add_compounds(std::vector<store_case>& out, std::mt19937_64& rng) {
    const auto first = samples<id<T>>(rng, 1).back();
    const auto s     = samples<id<S>>(rng, 1).back();
#define COMPOUND(op, name, ...)                                                                                    \
    {                                                                                                              \
        store_case c{type_text<id<S>>(), to_string(s), "", type_text<id<T>>(), to_string(first) + "|" #op name,    \
                     "", ""};                                                                                      \
        auto       x = first;                                                                                      \
        error      ec{};                                                                                           \
        if constexpr (requires { x.on_error(ec __VA_OPT__(, ) __VA_ARGS__) op s; }) {                              \
            x.on_error(ec __VA_OPT__(, ) __VA_ARGS__) op s;                                                        \
            (ec == error{} ? c.value : c.error) = ec == error{} ? to_string(x) : error_message(ec);                \
            out.push_back(std::move(c));                                                                           \
        } else if constexpr (!num_like<id<S>> || !num_like<id<T>>) {                                               \
            c.error = error_message(std::is_same_v<id<S>, id<T>> && of_fractions<id<S>> && #op[0] == '%'           \
                                        ? error::domain_error                                                      \
                                        : error::incompatible_unit);                                               \
            out.push_back(std::move(c));                                                                           \
        }                                                                                                          \
    }
    COMPOUND(+=, "")
    COMPOUND(-=, "round_floor", round_floor)
    COMPOUND(*=, "round_floor", round_floor)
    COMPOUND(/=, "round_floor", round_floor)
    COMPOUND(%=, "")
    COMPOUND(%=, "round_floor", round_floor)
#undef COMPOUND
}

template <key T>
void add_builtin_stores(std::vector<store_case>& out, std::mt19937_64& rng) {
    for (std::int64_t n : {std::int64_t{0}, std::int64_t{3}, std::int64_t{-1}, std::int64_t{101}, std::int64_t{370},
                           std::int64_t{-1000}, std::numeric_limits<std::int64_t>::max(),
                           std::numeric_limits<std::int64_t>::min(), static_cast<std::int64_t>(rng())})
        add_stores<id<T>>(out, "int", std::to_string(n), n);
    for (double d : {0.0, 0.1, 2.5, -0.5, 9.75, 100.4, 359.6, -1e-300, 0x1p63, -0x1p63, 1e19, 1e25, 1e300,
                     3.0000152587890625, std::numeric_limits<double>::infinity(),
                     -std::numeric_limits<double>::infinity(),
                     std::numeric_limits<double>::quiet_NaN(), std::ldexp(static_cast<double>(rng() >> 11), -50)}) {
        char text[64];
        std::snprintf(text, sizeof text, "%a", d);
        add_stores<id<T>>(out, "double", text, d);
    }
}

} // namespace

#if DYNID_PART == 6 || DYNID_PART == 7
  #if DYNID_PART == 6
std::vector<operator_case> unit_operator_cases_0() {
  #else
std::vector<operator_case> unit_operator_cases_1() {
  #endif
    constexpr std::size_t      half = operator_types / 2, first = (DYNID_PART - 6) * half;
    std::vector<operator_case> out;
    std::mt19937_64            rng{42 + DYNID_PART};
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_operators<types[first + I / operator_types], types[I % operator_types]>(out, rng), ...);
    }(std::make_index_sequence<half * operator_types>{});
    return out;
}
#elif DYNID_PART == 8
namespace {
// Where the ids do not compile, for another reason than the flags: no conversion of the units.
template <class T, class S, class... F>
void add_unit_store(std::vector<store_case>& out, const std::string& source_type, const std::string& source,
                    const std::string& unit, const char* flags, const S& s, F... f) {
    store_case c{source_type, source, unit, type_text<T>(), flags, "", ""};
    T     x{};
    error ec{};
    if constexpr (requires { x.on_error(ec, f...) = s; }) {
        x.on_error(ec, f...) = s;
        (ec == error{} ? c.value : c.error) = ec == error{} ? to_string(x) : error_message(ec);
    } else if constexpr (requires { requires num_like<T> && detail::number_like_v<S::reference>; }) { // 12 % is 3/25
        const auto r = T::try_make(detail::value_of(s.template in<unit_value{}>()), f...);
        (r ? c.value : c.error) = r ? to_string(*r) : error_message(r.error());
    } else if constexpr (requires { T::try_make(s, f...); }) {
        const auto r = T::try_make(s, f...);
        (r ? c.value : c.error) = r ? to_string(*r) : error_message(r.error());
    } else
        c.error = error_message(error::incompatible_unit);
    out.push_back(std::move(c));
}
template <key S, key T>
void add_quantity_stores(std::vector<store_case>& out, std::mt19937_64& rng) {
    for (const auto& s : samples<id<S>>(rng, 3)) {
        add_unit_store<id<T>>(out, type_text<id<S>>(), to_string(s), "", "", s);
        add_unit_store<id<T>>(out, type_text<id<S>>(), to_string(s), "", "clamp|round_half_away", s,
                              clamp | round_half_away);
        add_unit_store<id<T>>(out, type_text<id<S>>(), to_string(s), "", "round_floor", s, round_floor);
    }
}
template <key T, class Unit>
void add_counted_stores(std::vector<store_case>& out, const char* unit, Unit u) {
    using X          = id<T>;
    const auto store = [&](const char* type, const std::string& text, const char* exact) {
        store_case c{type, text, unit, type_text<X>(), "clamp|round_half_away", "", ""};
        if constexpr (requires { parse<X>(exact, u, clamp | round_half_away); }) {
            const auto r = parse<X>(exact, u, clamp | round_half_away);
            (r ? c.value : c.error) = r ? to_string(*r) : error_message(r.error());
        } else
            c.error = error_message(error::incompatible_unit);
        out.push_back(std::move(c));
    };
    for (const char* n : {"0", "1", "-7", "20", "293", "100000"})
        store("int", n, n);
    for (double d : {0.0, 0.1, 21.5, -3.75, 293.15, 1e12}) {
        char text[64], exact[96];
        std::snprintf(text, sizeof text, "%a", d);
        std::snprintf(exact, sizeof exact, "%.60g", d); // every digit
        store("double", text, exact);
    }
}
template <key T>
void add_all_counted(std::vector<store_case>& out) {
    add_counted_stores<T>(out, "km/h", si::kilo(si::metre) / si::hour);
    add_counted_stores<T>(out, "m", si::metre);
    add_counted_stores<T>(out, "K", si::kelvin);
    add_counted_stores<T>(out, "deg_C", si::degree_Celsius);
    add_counted_stores<T>(out, "deg", si::degree);
}
} // namespace
std::vector<store_case> unit_store_cases() {
    std::vector<store_case> out;
    std::mt19937_64         rng{47};
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_quantity_stores<types[I / count], types[I % count]>(out, rng), ...);
    }(std::make_index_sequence<count * count>{});
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_all_counted<types[I]>(out), ...);
    }(std::make_index_sequence<count>{});
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_compounds<types[I / count], types[I % count]>(out, rng), ...);
    }(std::make_index_sequence<count * count>{});
    return out;
}
#elif DYNID_PART < 2
  #if DYNID_PART == 0
std::vector<operator_case> operator_cases_0() {
  #else
std::vector<operator_case> operator_cases_1() {
  #endif
    constexpr std::size_t      half = count / 2, first = DYNID_PART * half;
    std::vector<operator_case> out;
    std::mt19937_64            rng{42 + DYNID_PART};
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_operators<types[first + I / count], types[I % count]>(out, rng), ...);
    }(std::make_index_sequence<half * count>{});
    return out;
}
#else
  #if DYNID_PART == 2
std::vector<store_case> store_cases_0() {
  #elif DYNID_PART == 3
std::vector<store_case> store_cases_1() {
  #elif DYNID_PART == 4
std::vector<store_case> store_cases_2() {
  #else
std::vector<store_case> store_cases_3() {
  #endif
    constexpr std::size_t   half = count / 2, quarter = count / 4, first = (DYNID_PART - 2) * quarter;
    std::vector<store_case> out;
    std::mt19937_64         rng{44 + DYNID_PART};
    // Every other type as a source, all of this quarter as targets.
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_num_stores<types[(I % half) * 2 + 1], types[first + I / half]>(out, rng), ...);
        (add_compounds<types[(I % half) * 2 + 1], types[first + I / half]>(out, rng), ...);
    }(std::make_index_sequence<half * quarter>{});
    [&]<std::size_t... I>(std::index_sequence<I...>) {
        (add_builtin_stores<types[first + I]>(out, rng), ...);
    }(std::make_index_sequence<quarter>{});
    return out;
}
#endif
