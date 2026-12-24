// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile-time correctness suite. Every assertion here is a `static_assert`,
// so a regression in grid arithmetic, storage selection, trait predicates, or
// policy machinery fails the build rather than waiting for runtime test
// execution.
//
// Library quirks to respect:
//   - A rational division by zero is a compile error (the operators are
//     consteval) — it cannot appear in a constant expression.
//   - The unhandled-`checked` path (out-of-range value, no clamp/wrap)
//     aborts constant evaluation through the `if consteval` branch of
//     `call_policy::report`, with a message that names the error.

#include <q/id.hpp>
#include <q/id/predicates.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <expected>
#include <limits>
#include <type_traits>

#include "rational_literal.hpp"

using namespace q;
using namespace q::detail;

//---------------------------------------------------------------------------
// rational
//---------------------------------------------------------------------------
// constexpr: rational identities
TEST(ConstexprTest, constexpr_rational_identities) {
    // construction + canonicalisation
    static_assert(rational{6u, 8} == rational{3u, 4});
    static_assert(rational{0u, 7} == rational{0u, 1});
    static_assert(rational{-1, 2} == rational{1, -2});
    static_assert(rational{-1, -2} == rational{1, 2});

    // sign + abs
    static_assert(sign(rational{1, -2}) == -1);
    static_assert(sign((0_r)) == 0);
    static_assert(sign(rational{3u, 4}) == 1);
    static_assert(abs(rational{3, -4}) == rational{3u, 4});

    // unary minus
    static_assert(-rational{3u, 4} == rational{3, -4});
}

// constexpr: rational arithmetic
TEST(ConstexprTest, constexpr_rational_arithmetic) {
    // +/-/*//  return std::expected<rational, error>; the * deref is the canonical
    // form used elsewhere in the codebase (mirrors `2_r/3` literal pattern).
    static_assert((rational{3u, 2} + rational{1u, 5}) == rational{17u, 10});
    static_assert((rational{3u, 4} - rational{1u, 4}) == rational{1u, 2});
    static_assert((rational{2u, 3} * rational{3u, 4}) == rational{1u, 2});
    static_assert((rational{1u, 2} / rational{1u, 4}) == rational{2u, 1});

    // gcd is also expected-returning
    static_assert(*gcd(rational{2u, 3}, rational{1u, 6}) == rational{1u, 6});

    // Div-by-zero is runtime-only — at compile time `rational::inv(0)` throws
    // under `is_constant_evaluated()`, which hard-fails the build.
}

// constexpr: rational rounding helpers
TEST(ConstexprTest, constexpr_rational_rounding_helpers) {
    // 7/2 = 3.5
    static_assert(trunc(rational{7u, 2}) == 3);
    static_assert(floor(rational{7u, 2}) == 3);
    static_assert(round(rational{7u, 2}) == 4);

    // -7/2 = -3.5 — floor steps further toward -inf, round goes half-away-from-zero
    static_assert(trunc(rational{7, -2}) == -3);
    static_assert(floor(rational{7, -2}) == -4);
    static_assert(round(rational{7, -2}) == -4);
}

// constexpr: rational inv and divides_evenly
TEST(ConstexprTest, constexpr_rational_inv_and_divides_evenly) {
    static_assert((1 / rational{3u, 4}) == rational{4u, 3});
    static_assert((1 / rational{2u, 7}) == rational{7u, 2});
    // `1 / 0_r` is a compile error here — see file header.

    static_assert(divides_evenly(6_r, 2_r));
    static_assert(!(divides_evenly(7_r, 2_r)));
    static_assert(divides_evenly(0_r, 2_r));
}

//---------------------------------------------------------------------------
// interval
//---------------------------------------------------------------------------
// constexpr: interval predicates
TEST(ConstexprTest, constexpr_interval_predicates) {
    constexpr interval a{0, 10};
    constexpr interval b{5, 15};
    constexpr interval c{20, 30};
    constexpr interval inner{2, 8};

    static_assert(includes(a, 5));
    static_assert(includes(a, 0));
    static_assert(includes(a, 10));
    static_assert(!(includes(a, 11)));

    static_assert(includes(a, inner));
    static_assert(!(includes(inner, a)));

    static_assert(overlaps(a, b));
    static_assert(!(excludes(a, b)));
    static_assert(excludes(a, c));
    static_assert(!(overlaps(a, c)));
}

// constexpr: interval arithmetic
TEST(ConstexprTest, constexpr_interval_arithmetic) {
    constexpr interval a{0, 10};
    constexpr interval b{0, 5};

    static_assert(a + b == interval{0, 15});
    static_assert(a - b == interval{-5, 10});
    static_assert(a * b == interval{0, 50});

    // division by an interval that straddles zero returns division_by_zero
    constexpr interval zero_crossing{-1, 1};
    static_assert(!((a / zero_crossing).has_value()));
    static_assert((a / zero_crossing).error() == error::division_by_zero);

    // unary minus flips and swaps
    static_assert(-a == interval{-10, 0});
}

// constexpr: interval divides_evenly
TEST(ConstexprTest, constexpr_interval_divides_evenly) {
    constexpr interval grid_iv{0, 10};
    static_assert(grid_iv.divides_evenly(2_r));
    static_assert(grid_iv.divides_evenly(rational{1u, 2})); // 10 / 0.5 = 20
    static_assert(!(grid_iv.divides_evenly(3_r)));
}

//---------------------------------------------------------------------------
// grid
//---------------------------------------------------------------------------
// constexpr: grid arithmetic produces expected result grids
TEST(ConstexprTest, constexpr_grid_arithmetic_produces_expected_result_grids) {
    constexpr grid g_a{{0, 10}, 1};
    constexpr grid g_b{{0, 5}, 1};

    constexpr auto sum = g_a + g_b;
    static_assert(sum.interval() == interval{0, 15});
    static_assert(sum.Notch == 1);

    constexpr auto prod = g_a * g_b;
    static_assert(prod.interval() == interval{0, 50});

    // div by a zero-only divisor grid is division_by_zero
    constexpr grid g_zero{{0, 0}, 0};
    static_assert(!((g_a / g_zero).has_value()));
    static_assert((g_a / g_zero).error() == error::division_by_zero);
}

// constexpr: grid notch alignment via gcd
TEST(ConstexprTest, constexpr_grid_notch_alignment_via_gcd) {
    // (notch 1) + (notch 0.5) → gcd = 0.5
    constexpr grid coarse{{0, 10}, 1};
    constexpr grid fine{{0, 5}, rational{1u, 2}};
    constexpr auto r = coarse + fine;
    static_assert(r.Notch == rational{1u, 2});
}

//---------------------------------------------------------------------------
// storage selection
//---------------------------------------------------------------------------
// constexpr: raw_for picks the smallest fitting raw
TEST(ConstexprTest, constexpr_storage_min_picks_the_smallest_fitting_raw) {
    // smallest_uint_for uses the type's full range: a grid hitting UINT8_MAX
    // exactly still fits uint8_t; one past it promotes to uint16_t.
    static_assert(std::is_same_v<raw_t<id<"[0..100]">>, std::uint8_t>);
    static_assert(std::is_same_v<raw_t<id<"[0..255]">>, std::uint8_t>);
    static_assert(std::is_same_v<raw_t<id<"[0..256]">>, std::uint16_t>);
    static_assert(std::is_same_v<raw_t<id<"[0..65535]">>, std::uint16_t>);
    static_assert(std::is_same_v<raw_t<id<"[0..65536]">>, std::uint32_t>);

    // signed value-storage: lower < 0 + notch 1 → signed int that fits the range,
    // including the type's minimum.
    static_assert(std::is_same_v<raw_t<id<"[-40..85]">>, std::int8_t>);
    static_assert(std::is_same_v<raw_t<id<"[-128..127]">>, std::int8_t>);
    static_assert(std::is_same_v<raw_t<id<"[-129..127]">>, std::int16_t>);

    // notch 0 → rational raw
    static_assert(std::is_same_v<raw_t<id<"[-10..10] <1000>">>, rational>);

    // another notch below 0 → value/notch, an unsigned offset where that is narrower
    static_assert(std::is_same_v<raw_t<id<key{grid{{-5, 5}, rational{1u, 2}}}>>, std::int8_t>);
    static_assert(std::is_same_v<raw_t<id<key{grid{{-5, 100}, rational{1u, 2}}}>>, std::uint8_t>);
}

// constexpr: storage-kind classification
TEST(ConstexprTest, constexpr_storage_kind_classification) {
    // The disjoint storage encodings, deduced from the grid.
    // integer_value_storage: Raw == value as a plain int (notch 1 + lower 0, or signed raw).
    static_assert(integer_value_storage<id<"[0..100]">>);
    static_assert(integer_value_storage<id<"[-40..85]">>);
    // rational_storage: notch 0 — Raw is the value as a rational.
    static_assert(rational_storage<id<"[-10..10] <1000>">>);
    // notch 1 above 0: the value while it is no wider than the index ({5, 100}),
    // else a 0-based notch index ({200, 300}), as for a fractional notch.
    static_assert(integer_value_storage<id<"[5..100]">>);
    static_assert(index_storage<id<"[200..300]">>);
    static_assert(index_storage<id<key{grid{{0, 5}, rational{1u, 2}}}>>);
}

//---------------------------------------------------------------------------
// num arithmetic
//---------------------------------------------------------------------------
// constexpr: num +/-/* on signed value-storage grids
TEST(ConstexprTest, constexpr_num_plus_on_signed_direct_grids) {
    using s = id<"[-100..100]">;
    constexpr s a{30}, b{20};
    static_assert(a + b == 50);
    static_assert(a - b == 10);
    static_assert(b - a == -10);
    static_assert(a * b == 600);
    static_assert(-a == -30);
}

// constexpr: num +/-/* on offset-encoded grids
TEST(ConstexprTest, constexpr_num_plus_on_offset_encoded_grids) {
    using o = id<"[200..300]">; // offset encoding (uint8 raw)
    static_assert(index_storage<o>);

    constexpr o a{215}, b{240};
    static_assert(a + b == 455);
    static_assert(b - a == 25);
}

// constexpr: num +/-/* on fractional-notch grids
TEST(ConstexprTest, constexpr_num_plus_on_fractional_notch_grids) {
    using f = id<key{grid{{0, 10}, rational{1u, 2}}}>; // notch 1/2
    constexpr f a{rational{3u, 2}}, b{rational{5u, 2}};
    static_assert(a + b == 4);
    static_assert(b - a == 1);
    static_assert(a * b == rational{15u, 4});
}

// constexpr: exact division by a zero-free divisor is a plain value
TEST(ConstexprTest, constexpr_division_returns_exact_value) {
    using v = id<"[1..255]">;
    constexpr v    a{102};
    constexpr v    b{16};
    constexpr auto q = a / b;
    static_assert(!is_expected_v<decltype(q)>);
    static_assert(q == (51_r / 8));

    // round_toward_zero at the call selects native integer division — result has integer raw
    using vi = id<"[0..100] round_toward_zero">;
    constexpr vi   p{51}, r{8};
    constexpr auto qi = div(p, r, round_toward_zero);
    static_assert(!(std::is_same_v<typename decltype(qi)::value_type::raw_type, rational>));
    static_assert(*qi == 6);
}

// constexpr: modulo rounding toward zero
TEST(ConstexprTest, constexpr_modulo_rounding_toward_zero) {
    using v = id<"[0..100] round_toward_zero">;
    constexpr v    a{17}, b{5};
    constexpr auto m = a % b;
    static_assert(m.has_value());
    static_assert(*m == 2);
}

// constexpr: sums and products of several operands
TEST(ConstexprTest, constexpr_sums_and_products_of_several) {
    using v = id<"[0..100]">;
    constexpr v a{10}, b{20}, c{30}, d{40};
    static_assert(a + b + c + d == 100);

    constexpr v p{2}, q{3}, r{5};
    static_assert(p * q * r == 30);
}

//---------------------------------------------------------------------------
// casts
//---------------------------------------------------------------------------
// constexpr: the unsafe constructor preserves in-range values
TEST(ConstexprTest, constexpr_unexact_cast_preserves_in_range_values) {
    using pct = id<"[0..100]">;
    static_assert(pct{42, unsafe} == 42);
    static_assert(pct{0, unsafe} == 0);
    static_assert(pct{100, unsafe} == 100);
}

// constexpr: exact_cast with in-range values
TEST(ConstexprTest, constexpr_exact_cast_with_in_range_values) {
    using pct = id<"[0..100]">;
    static_assert(exact_cast<pct>(42) == 42);
    static_assert(exact_cast<pct>(100) == 100);
    static_assert(exact_cast<pct>(0) == 0);
}

// constexpr: the clamp constructor clamps out-of-range
TEST(ConstexprTest, constexpr_clamp_cast_clamps_out_of_range) {
    using pct = id<"[0..100]">;
    static_assert(pct{150, clamp} == 100);
    static_assert(pct{-5, clamp} == 0);
    static_assert(pct{42, clamp} == 42);
}

// constexpr: the wrap constructor wraps modulo the grid
TEST(ConstexprTest, constexpr_wrap_cast_wraps_modulo_the_grid) {
    using angle = id<"[0..359]">;
    static_assert(angle{370, wrap} == 10);
    static_assert(angle{-10, wrap} == 350);
    static_assert(angle{180, wrap} == 180);
}

// constexpr: a fold clipped into a target grid with the clamp constructor
TEST(ConstexprTest, constexpr_fold_clipped_to_target_grid) {
    using bus = id<"[-100..100] clamp">;
    using ch  = id<"[-50..50]">;
    constexpr ch a{30}, b{40}, c{45};

    // The widened sum is 115; the clamp constructor clips it to bus's interval.
    static_assert(bus{a + b + c, clamp} == 100);
    static_assert(bus{ch{10} + ch{-5} + ch{3}, clamp} == 8);

    using small = id<"[0..50] clamp">;
    using v     = id<"[0..10]">;
    static_assert(small{v{4} * v{5}, clamp} == 20);
    static_assert(small{v{6} * v{10}, clamp} == 50); // 60 clamped
}

// constexpr: the clamp constructor with a rounding mode
TEST(ConstexprTest, constexpr_clamp_cast_with_rounding) {
    using coarse = id<"[0..10] 2">;
    static_assert(coarse{3.0, clamp | round_floor} == 2);
    static_assert(coarse{3.0, clamp | round_ceil} == 4);
    static_assert(coarse{3.0, clamp | round_half_away} == 4);

    // out of range clamps to boundary
    static_assert(coarse{15.0, clamp | round_floor} == 10);
    static_assert(coarse{-3.0, clamp | round_floor} == 0);
}

// constexpr: conversion predicates
TEST(ConstexprTest, constexpr_conversion_predicates) {
    using pct = id<"[0..100]">;
    static_assert(!(conversion_overflows<pct>(50)));
    static_assert(conversion_overflows<pct>(150));
    static_assert(conversion_overflows<pct>(-1));
    static_assert(!(conversion_overflows<pct>(0)));

    using coarse = id<"[0..10] 2">;
    static_assert(!(conversion_rounds<coarse>(4)));
    static_assert(conversion_rounds<coarse>(3));
    static_assert(!(conversion_rounds<coarse>(11)));

    static_assert(!(conversion_loses<coarse>(4)));
    static_assert(conversion_loses<coarse>(3));
    static_assert(conversion_loses<coarse>(20));
}

//---------------------------------------------------------------------------
// numeric_limits
//---------------------------------------------------------------------------
// constexpr: numeric_limits<num>
TEST(ConstexprTest, constexpr_numeric_limits_num) {
    using pct = id<"[0..100]">;
    using nl  = std::numeric_limits<pct>;
    static_assert(nl::is_specialized);
    static_assert(nl::is_bounded);
    static_assert(nl::is_integer);
    static_assert(nl::is_exact);
    static_assert(!(nl::is_signed));
    static_assert(!(nl::is_modulo));
    static_assert(nl::min() == pct{0});
    static_assert(nl::max() == pct{100});
    static_assert(nl::lowest() == pct{0});

    // signed grid → is_signed
    using temp = id<"[-40..60]">;
    static_assert(std::numeric_limits<temp>::is_signed);

    // wrap policy → is_modulo
    using ang = id<"[0..359] wrap">;
    static_assert(std::numeric_limits<ang>::is_modulo);
}

//---------------------------------------------------------------------------
// num_range
//---------------------------------------------------------------------------
// constexpr: num_range iterates the full grid
TEST(ConstexprTest, constexpr_num_range_iterates_the_full_grid) {
    // 0 + 1 + ... + 9 = 45
    constexpr std::int64_t sum = [] {
        std::int64_t s = 0;
        for (auto i : num_range<id<"[0..9]">>{})
            s += i.to<std::int64_t>();
        return s;
    }();
    static_assert(sum == 45);

    // wrap-start: visits every element exactly once, starting mid-range
    constexpr std::int64_t sum_from_5 = [] {
        std::int64_t s = 0;
        for (auto i : num_range<id<"[0..9]">>{id<"[0..9]">{5}})
            s += i.to<std::int64_t>();
        return s;
    }();
    static_assert(sum_from_5 == 45);
}

// constexpr: num_range on fractional notch grid
TEST(ConstexprTest, constexpr_num_range_on_fractional_notch_grid) {
    // {-1, 1} with notch 1/2: visits -1, -0.5, 0, 0.5, 1 (5 slots).
    // Sum: -1 + -0.5 + 0 + 0.5 + 1 = 0 (so we count instead).
    constexpr int count = [] {
        int n = 0;
        for (auto v : num_range<id<"[-1..1] 1/2">>{}) {
            (void)v;
            ++n;
        }
        return n;
    }();
    static_assert(count == 5);

    // Sum the doubled values (-1 + -0.5 + 0 + 0.5 + 1) * 2 = 0
    constexpr std::int64_t twice_sum = [] {
        std::int64_t s = 0;
        for (auto v : num_range<id<"[-1..1] 1/2">>{})
            s += static_cast<std::int64_t>(2 * v.to<double>());
        return s;
    }();
    static_assert(twice_sum == 0);
}

//---------------------------------------------------------------------------
// policy machinery
//---------------------------------------------------------------------------
// constexpr: implied_flags
TEST(ConstexprTest, constexpr_implied_flags) {
    auto noop  = [](auto&, auto) {};
    auto noerr = [](auto&, error) {};

    using clamp_tag = on_clamp_t<decltype(noop)>;
    using error_tag = on_error_t<decltype(noerr)>;
    using wrap_tag  = on_wrap_t<decltype(noop)>;

    static_assert(implied_flags<clamp_tag> == clamp);
    static_assert(implied_flags<wrap_tag> == wrap);
    static_assert(implied_flags<error_tag> == checked);
}

// constexpr: is_policy_v / reports_into_error
TEST(ConstexprTest, constexpr_ispolicy_reportsintoerror) {
    static_assert(is_policy_v<call_policy<checked>>);
    static_assert(is_policy_v<call_policy<checked, error_ref>>);
    static_assert(!(is_policy_v<int>));

    static_assert(!(reports_into_error<call_policy<checked>>));
    static_assert(reports_into_error<call_policy<checked, error_ref>>);
}

//---------------------------------------------------------------------------
// std::cw / _q literal
//---------------------------------------------------------------------------
// constexpr: std::cw<N> and _q literal
TEST(ConstexprTest, constexpr_cw_and_q_literal) {
    static_assert(1_q == 1);
    static_assert(42_q == 42);

    constexpr auto five = 5_q;
    static_assert(lower_of<decltype(five)> == 5);
    static_assert(upper_of<decltype(five)> == 5);
    static_assert(five == 5);

    // Composes with num — grid widens via add
    using pct = id<"[0..100]">;
    static_assert(10_q + pct{40} == 50);
}

//---------------------------------------------------------------------------
// lift — additional coverage beyond arithmetic.test.cpp
//---------------------------------------------------------------------------
// constexpr: lift over multiple expected args
TEST(ConstexprTest, constexpr_lift_over_multiple_expected_args) {
    constexpr auto plus = [](int a, int b) { return a + b; };
    constexpr auto good = [](int v) -> std::expected<int, error> { return v; };
    constexpr auto bad  = []() -> std::expected<int, error> { return std::unexpected{error::overflow}; };

    static_assert(*lift(plus, good(2), good(3)) == 5);

    // one error → error
    static_assert(!(lift(plus, good(2), bad()).has_value()));
    static_assert(lift(plus, good(2), bad()).error() == error::overflow);

    // three-arg fold over a mix of values and expecteds
    constexpr auto sum3 = [](int x, int y, int z) { return x + y + z; };
    static_assert(*lift(sum3, good(2), 4, good(3)) == 9);
}

//---------------------------------------------------------------------------
// Storage stays plain: std::expected only appears as a return value
//---------------------------------------------------------------------------
// constexpr: fallible results are expected, num storage stays native
TEST(ConstexprTest, constexpr_fallible_results_are_expected_num_stays_native) {
    using v = id<"[0..100]">;
    using q = decltype(v{} / v{});
    static_assert(is_expected_v<q>);
    static_assert(sizeof(id<"[0..100]">) == 1);
    static_assert(sizeof(id<"[0..255]">) == 1);
    static_assert(sizeof(id<"[-40..85]">) == 1);
    static_assert(sizeof(id<"[-128..127]">) == 1);
}
