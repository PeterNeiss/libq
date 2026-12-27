// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Out of a num: to<T>, the conversion predicates and casts,
// numerator/denominator, points (5_q, "2/3"_q, std::cw<V>) and their stores.

#include <q/id.hpp>
#include <q/id/casts.hpp>
#include <q/id/detail/numbers.hpp>
#include <q/id/detail/rational.hpp>
#include <q/id/formats.hpp>
#include <q/id/grid.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/id/random.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/math.hpp>

#include <gtest/gtest.h>

#include <cfloat>
#include <cmath>
#include <compare>
#include <cstdint>
#include <expected>
#include <limits>
#include <random>
#include <ranges>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

#include "support.hpp"

// num_to
namespace num_to_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// id::to<unsigned T>
// to<T>() is an expected only where it can fail: a grid of integers within
// T's limits, a requested rounding, and every floating T give a plain T.
TEST(NumToTest, to_is_plain_where_it_cannot_fail) {
    using digits = id<"[0..9]">;
    using money  = id<"[0..100] 1/100">;
    static_assert(std::same_as<decltype(digits{}.to<std::uint8_t>()), std::uint8_t>);
    static_assert(std::same_as<decltype(id<"[0..1000]">{}.to<std::uint8_t>()), std::expected<std::uint8_t, error>>);
    static_assert(std::same_as<decltype(id<"[-5..5]">{}.to<unsigned>()), std::expected<unsigned, error>>);
    static_assert(std::same_as<decltype(money{}.to<int>()), std::expected<int, error>>); // 0.25 does not round
    static_assert(std::same_as<decltype(money{}.to<int>(round_floor)), int>);
    static_assert(std::same_as<decltype(money{}.to<double>()), double>);
    EXPECT_EQ((money{2.75}.to<int>(round_floor)), 2);
    EXPECT_EQ(digits{7}.to<int>(), 7);
}

TEST(NumToTest, num_to_unsigned_t) {
    {
        SCOPED_TRACE("trivially-fits grid takes the fast path");
        using B = id<"[0..100]">;
        ASSERT_TRUE(B{42}.to<std::uint8_t>() == 42);
        ASSERT_TRUE(B{0}.to<std::uint32_t>() == 0);
        ASSERT_TRUE(B{100}.to<std::size_t>() == 100);
    }

    {
        SCOPED_TRACE("runtime overflow when Upper > T::max");
        using B = id<"[0..1000]">;
        auto r  = B{500}.to<std::uint8_t>();
        ASSERT_FALSE(r.has_value());
        ASSERT_EQ(r.error(), error::overflow);
    }

    {
        SCOPED_TRACE("negative num to unsigned -> overflow");
        using B = id<"[-10..10]">;
        auto r  = B{-5}.to<std::uint8_t>();
        ASSERT_FALSE(r.has_value());
        ASSERT_EQ(r.error(), error::overflow);
    }

    {
        SCOPED_TRACE("a fractional value needs permission to round");
        using B = id<"[0..1] 1/2">;
        ASSERT_EQ(B{0.5}.to<std::uint8_t>().error(), error::rounding_error); // no rounding named
        ASSERT_TRUE((B{0.5}.to<std::uint8_t>(round_toward_zero) == 0));    // 0.5 -> 0
        ASSERT_TRUE(B{1}.to<std::uint8_t>().value() == 1);
    }

    {
        SCOPED_TRACE("Q-format fast path");
        using B = id<"[0..255] 1/256 round_half_away">;
        ASSERT_TRUE(B{42.5}.to<std::uint8_t>() == 43); // the type's mode: a tie away from zero
    }
}

// id::to<signed T>
TEST(NumToTest, num_to_signed_t) {
    {
        SCOPED_TRACE("trivially-fits grid takes the fast path");
        using B = id<"[-50..50]">;
        ASSERT_TRUE(B{-7}.to<std::int8_t>() == -7);
        ASSERT_TRUE(B{42}.to<std::int32_t>() == 42);
    }

    {
        SCOPED_TRACE("overflow upward -> error::overflow");
        using B = id<"[0..1000]">;
        auto r  = B{500}.to<std::int8_t>();
        ASSERT_FALSE(r.has_value());
        ASSERT_EQ(r.error(), error::overflow);
    }

    {
        SCOPED_TRACE("overflow downward -> error::overflow");
        using B = id<"[-1000..0]">;
        auto r  = B{-500}.to<std::int8_t>();
        ASSERT_FALSE(r.has_value());
        ASSERT_EQ(r.error(), error::overflow);
    }
}

// id::to<floating T>
TEST(NumToTest, num_to_floating_t) {
    {
        SCOPED_TRACE("ordinary value");
        using B = id<"[0..1] 1/2">;
        ASSERT_TRUE(B{0.5}.to<double>() == 0.5);
    }

    {
        SCOPED_TRACE("to<double> works even on a strict-policy num (no policy gate)");
        using B = id<"[0..10]">;
        ASSERT_TRUE(B{3}.to<double>() == 3.0);
    }
}

// num -> rational conversion
TEST(NumToTest, num_to_rational_conversion) {
    {
        SCOPED_TRACE("ordinary value");
        using B = id<"[0..10]">;
        ASSERT_TRUE(static_cast<rational>(B{5}) == 5);
    }

    {
        SCOPED_TRACE("fractional grid is preserved exactly");
        using B = id<"[0..1] 1/2">;
        ASSERT_TRUE(static_cast<rational>(B{0.5}) == 0.5_r);
    }
}

// The implicit integer conversion is an index's alone (non-negative integers
// within int64, mdspan.test.cpp); to<T>() / to<T>() read every other grid.
TEST(NumToTest, integers_are_read_with_as_or_to) {
    using narrow = id<"[-100..100]">;
    using wide   = id<key{grid{0, std::numeric_limits<std::uint64_t>::max()}}>;
    static_assert(std::is_convertible_v<id<"[0..100]">, std::int64_t>);
    static_assert(std::is_convertible_v<id<"[0..100]">, std::size_t>);
    static_assert(!std::is_convertible_v<narrow, std::int64_t>);
    static_assert(!std::is_convertible_v<narrow, std::size_t>);
    static_assert(!std::is_convertible_v<wide, std::int64_t>);
    static_assert(!std::is_convertible_v<wide, std::size_t>);
    ASSERT_EQ(narrow{42}.to<std::int64_t>(), 42);
    // A grid past T's range reports the value that does not fit.
    ASSERT_EQ(narrow{42}.to<std::int8_t>(), std::int8_t{42});
    ASSERT_EQ((id<"[0..300]">{300}.to<std::uint8_t>()), std::unexpected{error::overflow});
}

// An index reads as a size_t: to<std::size_t>() keeps no check on an
// index-shaped grid.
TEST(NumToTest, as_size_t_indexes_a_container) {
    using idx_t = id<"[0..9]">;
    std::vector<int> v{0, 10, 20, 30, 40, 50, 60, 70, 80, 90};
    idx_t            i{3};
    ASSERT_EQ(v[i], 30);
    std::size_t s = i.to<std::size_t>();
    ASSERT_EQ(s, 3u);
}

// A double is read with to<double>() (rounded once), under every policy; there is no operator double, so
// static_cast<double>(x) names to<double>() in its diagnostic.
TEST(NumToTest, a_double_is_read_with_to_double) {
    using B_round  = id<"[0..1] 1/2 round_half_away">;
    using B_ignore = id<"[0..1] 1/2 round_toward_zero">;
    using B_strict = id<"[0..1] 1/2">;
    using B_floor  = id<"[0..1] 1/2 round_floor">;

    static_assert(!std::is_constructible_v<double, B_round>);
    static_assert(!std::is_constructible_v<double, B_strict>);
    static_assert(!std::is_constructible_v<float, B_floor>);

    ASSERT_TRUE(B_round{0.5}.to<double>() == 0.5);
    ASSERT_TRUE(B_ignore{0.5}.to<double>() == 0.5);
    ASSERT_TRUE(B_floor{0.5}.to<double>() == 0.5);
    ASSERT_TRUE(B_strict{0.5}.to<double>() == 0.5);
    ASSERT_TRUE(to<double>(B_strict{0.5}) == 0.5);
}

// to<T>() is a non-expected shortcut for to<T>().value()
TEST(NumToTest, as_t_is_a_non_expected_shortcut_for_to_t_value) {
    using narrow = id<"[0..100]">;
    using frac   = id<"[0..100] 1/10 round_half_away">;

    // Matches the integer-extraction value path.
    ASSERT_TRUE(narrow{42}.to<std::int64_t>() == 42);
    ASSERT_TRUE(narrow{42}.to<std::size_t>() == 42u);

    // Fractional notch: extracting to int64 rounds by the type's mode (matches to<std::int64_t>()).
    ASSERT_TRUE(frac{7.5}.to<std::int64_t>() == 8);

    // Double target behaves the same as `to<T>().value()`; the num -> rational
    // conversion is the implicit operator.
    ASSERT_TRUE(static_cast<rational>(narrow{42}) == 42);
    ASSERT_TRUE(frac{7.5}.to<double>() == 7.5);

    // Free-function forms — template-friendly (no `.template` disambiguator),
    // found by ADL, same semantics as the members.
    ASSERT_TRUE(to<std::int64_t>(narrow{42}) == 42);
    ASSERT_TRUE(to<double>(frac{7.5}) == 7.5);
    ASSERT_TRUE(to<std::int64_t>(frac{7.5}) == 8);
    ASSERT_TRUE((to<std::int64_t>(frac{7.5}, round_floor) == 7));
    ASSERT_TRUE(to<double>(narrow{3}) == 3.0);
}

// Probes must stay dependent so a gated call yields `false` instead of a
// hard error (requires-expressions only SFINAE during substitution).
template <typename B, typename T>
concept has_member_to = requires(B b) { b.template to<T>(); };

// Whether the grid's values are doubles was decided in 64 bits that Lower plus the range could pass: not a constant
// expression, so to<double>() did not compile.
TEST(NumToTest, a_grid_to_the_ends_of_64_bits) {
    using T = id<key{grid{{-4000000000000000000, 4000000000000000000}, 100000000000000}, round_half_away}>;
    static_assert(to<double>(T{-4000000000000000000}) == -4e18);
    EXPECT_EQ(to<double>(test::at_run_time(T{1392400000000000000})), 1.3924e18);
}

// A double is read from every num, rounded once, by to<double>() (the only spelling: no operator double).
TEST(NumToTest, double_is_read_from_every_num) {
    using strict_b  = id<"[0..100]">; // no rounding flag
    using rounded_b = id<"[0..100] round_half_away">;
    static_assert(has_member_to<strict_b, double> && has_member_to<rounded_b, double>);
    static_assert(!std::is_constructible_v<double, strict_b> && !std::is_constructible_v<double, rounded_b>);
    static_assert(!std::is_convertible_v<strict_b, double>);
    ASSERT_TRUE(rounded_b{42}.to<double>() == 42.0);
    ASSERT_TRUE(to<double>(strict_b{42}) == 42.0);
}

// to<T>() takes only a conversion the grid proves total; where a value may
// not convert, to<T>() reports it as an expected.
TEST(NumToTest, to_is_total_or_reports) {
    using s = id<"[-5..5]">;
    static_assert(!std::same_as<decltype(s{}.to<unsigned>()), unsigned>);
    ASSERT_EQ(s{-1}.to<unsigned>().error(), error::overflow); // does not fit
    ASSERT_EQ(s{3}.to<int>(), 3);
}
} // namespace num_to_tests

// constant
namespace constant_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

//---------------------------------------------------------------------------
// Regression: a single-point source num (e.g. `0_q`, any `std::cw<N>`) must
// assign into ANY grid that can exactly represent the value — including grids
// with a non-unit notch, where the whole-range notch mapping is inexact. Before
// the fix, `num_assignable`'s notch clause rejected these even though the one
// value lands on a notch. The integer path (`b = 0`) already worked, so the
// num_like path was simply inconsistent with it.
//---------------------------------------------------------------------------
// point-num assignment onto non-unit notch grids
TEST(ConstantTest, point_num_assignment_onto_non_unit_notch_grids) {
    // values {0,3,6,9}
    static_assert([] {
        id<"[0..9] 3"> b = 0_q;
        return b == 0;
    }());
    static_assert([] {
        id<"[0..9] 3"> b = 3_q;
        return b == 3;
    }());
    static_assert([] {
        id<"[0..9] 3"> b = 9_q;
        return b == 9;
    }());
    // values {0,2,..,10}
    static_assert([] {
        id<"[0..10] 2"> b = 0_q;
        return b == 0;
    }());
    static_assert([] {
        id<"[0..10] 2"> b = 4_q;
        return b == 4;
    }());
    // offset grid (non-zero Lower), values {3,6,9}
    static_assert([] {
        id<"[3..9] 3"> b = 6_q;
        return b == 6;
    }());

    // The num_like path now matches the integer path for the same grid.
    static_assert([] {
        id<"[0..9] 3"> b = 0;
        return b == 0;
    }());
    static_assert([] {
        id<"[0..9] 3"> b = 0_q;
        return b == 0;
    }());
}

// point-num assignment rejected when not representable
TEST(ConstantTest, point_num_assignment_rejected_when_not_representable) {
    // not on a notch
    static_assert(!num_assignable<id<"[0..9] 3">, decltype(1_q)>);
    static_assert(!num_assignable<id<"[0..10] 2">, decltype(3_q)>);
    // out of range (valid grids: Lower divisible by notch)
    static_assert(!num_assignable<id<"[3..9] 3">, decltype(0_q)>);
    static_assert(!num_assignable<id<"[6..12]">, decltype(0_q)>);

    // still admitted where representable
    static_assert(num_assignable<id<"[0..9] 3">, decltype(0_q)>);
    static_assert(num_assignable<id<"[3..9] 3">, decltype(6_q)>);
}

//---------------------------------------------------------------------------
// 0_q / 1_q — exact point constants.
//---------------------------------------------------------------------------
// 0_q / 1_q assign across storage kinds
TEST(ConstantTest, zero_and_one_points_assign_across_storage_kinds) {
    static_assert([] {
        id<"[0..200]"> b = 0_q;
        return b == 0;
    }());
    static_assert([] {
        id<"[0..200]"> b = 1_q;
        return b == 1;
    }());
    static_assert([] {
        id<"[-40..60]"> b = 0_q;
        return b == 0;
    }()); // signed value storage
    static_assert([] {
        id<"[-40..60]"> b = 1_q;
        return b == 1;
    }());
    static_assert([] {
        id<"[0..9] 3"> b = 0_q;
        return b == 0;
    }()); // non-unit notch
    // Q8.8: value 1 is raw 256.
    static_assert([] {
        id<"[0..1] 0x1p-8"> b = 1_q;
        return static_cast<std::int64_t>(b.raw()) == 256;
    }());

    // assignment operator (not just construction)
    static_assert([] {
        id<"[0..200]"> b = 5;
        b                  = 0_q;
        return b == 0;
    }());
    static_assert([] {
        id<"[0..200]"> b = 5;
        b                  = 1_q;
        return b == 1;
    }());
}

// 0_q / 1_q rejected where not representable
TEST(ConstantTest, zero_and_one_points_rejected_where_not_representable) {
    static_assert(!num_assignable<id<"[5..10]">, decltype(0_q)>);       // 0 out of range
    static_assert(!num_assignable<id<"[0..9] 3">, decltype(1_q)>);      // 1 not on notch
}

// 0_q / 1_q in comparison and arithmetic
TEST(ConstantTest, zero_and_one_points_in_comparison_and_arithmetic) {
    using B = id<"[0..200]">;

    // comparison (both orders — C++20 rewritten/reversed candidates)
    static_assert(B{0} == 0_q);
    static_assert(0_q == B{0});
    static_assert(B{1} == 1_q);
    static_assert(B{5} > 0_q);
    static_assert(0_q < B{5});
    static_assert(B{0} < 1_q);

    // arithmetic (forwards through the ordinary num operators)
    static_assert((B{5} + 1_q) == 6);
    static_assert((1_q + B{5}) == 6);
    static_assert((B{5} - 0_q) == 5);
    static_assert((B{5} - 1_q) == 4);

    // a runtime check too, for good measure
    B b = 41;
    b   = test::store<B>(b + 1_q); // (b + 1 may leave B: a checked store)
    ASSERT_EQ(b, 42);
}

// "N/D"_q is the point N/D, a decimal its exact value.
TEST(ConstantTest, fraction_literals) {
    static_assert(rational{"1/3"_q} == rational(1, 3));
    static_assert(rational{-1.2_q} == rational(-6, 5));
    static_assert(rational{"-6/5"_q} == rational(-6, 5));
    static_assert(std::is_same_v<decltype("4/2"_q), decltype(2_q)>);
    static_assert(std::is_same_v<decltype(0.25_q), id<"[1/4]">>);
    static_assert(std::is_same_v<decltype("2/3"_q), id<"[2/3]">>);
    static_assert(std::is_same_v<decltype("-1/3"_q), id<"[-1/3]">>);
    static_assert(std::is_same_v<decltype(0x1p-15_q), id<"[1/32768]">>);
    static_assert(lower_of<id<"[-1/10..1/10] 1/1000">> == rational(-1, 10));
}
} // namespace constant_tests

// Pinned defects: each case failed before its fix.
namespace pinned_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

#define WIDE_LONG_DOUBLE (LDBL_MANT_DIG > DBL_MANT_DIG)

template <class T, class F>
concept compares_with = requires(T t, F f) { t == f; } || requires(T t, F f) { t <=> f; } ||
                        requires(T t, F f) { f == t; } || requires(T t, F f) { f < t; };
template <class B, class S>
constexpr bool can_clamp_cast = requires(S s) { B{s, clamp}; };
template <class B, class S>
constexpr bool can_exact_cast = requires(S s) { exact_cast<B>(s); };
template <class O, class I>
constexpr bool can_abs = requires(I x) { math::abs<O>(x); };
template <std::int64_t E, class I>
constexpr bool can_pown = requires(I x) { math::pown<E>(x); };
template <class T, class F>
concept compares_with_fp = requires(T t, F f) { t == f; } || requires(T t, F f) { t <=> f; };
template <class T>
concept casts_to_int64 = requires(T t) { static_cast<std::int64_t>(t); };
template <class T>
concept indexes_a_vector = requires(std::vector<int>& v, T t) { v[t]; };

TEST(ConversionTest, predicates_on_tiny_doubles) {
    using unit_value = id<"[0..1] 1/100">;
    static_assert(conversion_rounds<unit_value>(1e-20) && !conversion_overflows<unit_value>(1e-20));
    static_assert(conversion_overflows<unit_value>(-1e-20) && !conversion_rounds<unit_value>(-1e-20));
    static_assert(conversion_rounds<id<"[0..1] 1/100 round_half_away">>(-1e-20));
}

TEST(ConversionTest, no_comparison_with_floating_point) {
    using C      = id<"[0..1] <1000>">;
    using thirds = id<"[0..1] 1/3">;
    static_assert(!compares_with<C, double> && !compares_with<thirds, float> && !compares_with<C, long double>);
    static_assert(compares_with<C, int> && compares_with<C, rational>);
    static_assert(C{rational{1, 2}} == 0.5_r && thirds{rational{1, 3}} == "1/3"_q);
}

// to<T>(round_toward_zero) truncates first, then range-checks: 127.5 →
// int8 is 127, −0.5 → unsigned is 0. Without a rounding a fractional value
// is a rounding_error.
TEST(ConversionTest, to_rounds_before_the_range_check) {
    using H = id<"[-0.5..200] 0.5">;
    // The grids prove the first: no value of H truncates below 0. [-0.5..200] rounded down holds −1.
    static_assert(std::same_as<decltype(H{}.to<unsigned>(round_toward_zero)), unsigned>);
    static_assert(H{-0.5}.to<unsigned>(round_toward_zero) == 0u);
    static_assert(H{-0.5}.to<unsigned>(round_floor).error() == error::overflow);
    static_assert(id<"[0..255.5] 0.5">{255.5}.to<std::uint8_t>(round_floor) == 255);
    static_assert(id<"[0..255.5] 0.5">{255.5}.to<std::uint8_t>(round_ceil).error() == error::overflow);
    static_assert(*H{127.5}.to<std::int8_t>(round_toward_zero) == 127);
    static_assert(H{127.5}.to<std::int8_t>().error() == error::rounding_error);
    static_assert(H{127.5}.to<int>(round_half_away) == 128 && H{127.5}.to<int>(round_floor) == 127);
    static_assert(id<"[0..10] 1/4 round_half_away">{2.75}.to<int>() == 3); // the type's own mode
    static_assert(H{128}.to<std::int8_t>().error() == error::overflow);
    static_assert(id<"[-5..5]">{-1}.to<unsigned>().error() == error::overflow);
}

// A bounded continuous grid rejects a denominator past its bound: so does
// conversion_rounds (it said false, and parse_exact relied on it).
TEST(ConversionTest, conversion_rounds_on_a_bounded_continuous_grid) {
    using B = id<"[0..1] <2>">;
    static_assert(conversion_rounds<B>(rational{1, 3}) && !conversion_rounds<B>(rational{1, 2}));
    static_assert(!conversion_rounds<B>(0.5) && conversion_rounds<B>(0.25));
    static_assert(!conversion_rounds<B>(rational{3}) && conversion_overflows<B>(rational{3}));
    EXPECT_FALSE(parse_exact<B>(std::string_view{"1/3"}).has_value());
}

TEST(ConversionTest, casts_and_math_are_constraint_friendly) {
    using three  = id<"[3]">;                // a point grid
    using halves = id<"[0.5..10.5] 1">;      // Lower off the notch's multiples
    using digit  = id<"[0..9]">;
    using small  = id<"[-7..5]">;
    static_assert(can_clamp_cast<digit, int> && can_clamp_cast<digit, small>);
    static_assert(!can_clamp_cast<halves, three> && !can_exact_cast<halves, three>); // 3 is off the .5 lattice
    // An output that may miss a result (|0| = 0) makes it an expected.
    static_assert(can_abs<digit, small> && can_abs<id<"[1..10]">, small>);
    EXPECT_EQ((math::abs<id<"[1..10]">>(small{0}).error()), error::overflow);
    static_assert(can_pown<5, digit> && can_pown<0, id<"[-2..2] <1000>">>);
    EXPECT_EQ(math::pown<3>(small{-2}), -8_q);
    EXPECT_EQ((digit{small{-3}, clamp}), 0_q);
}

// conversion_rounds divided loudly (a compile error for a quotient past 64
// bits) and guessed for doubles past the 64-bit rationals.
TEST(ConversionTest, predicates_decide_exactly) {
    using F = id<key{grid{{0, 1}, rational{1, 1ll << 61}}}>;
    using C = id<key{grid{{0, 2}, rational{1, 1ll << 61}}, round_half_away}>;
    using N = id<"[0..10] 1/3 round_half_away">;
    EXPECT_FALSE(conversion_rounds<F>(0x1p-61));
    EXPECT_TRUE(conversion_rounds<F>(0x1p-62));
    EXPECT_TRUE(conversion_overflows<N>(1e30));
    EXPECT_FALSE(conversion_rounds<N>(1e30));
    EXPECT_FALSE(conversion_overflows<N>(1e-300));
    EXPECT_TRUE(conversion_rounds<N>(1e-300));
    EXPECT_TRUE(conversion_rounds<N>(-1e-300)); // rounds onto 0
    static_assert(conversion_rounds<C>(rational{1, (1ll << 62) + 1}));
    static_assert(!conversion_rounds<C>(rational{3, 1ll << 61}));
    // A bounded continuous grid rounds before its range check: 22/21 rounds
    // onto 1 in sevenths (rounding, not overflow), as the exact path decides.
    using S = id<"[0..1] <7> round_half_away">;
    static_assert(conversion_rounds<S>(rational{22, 21}) && !conversion_overflows<S>(rational{22, 21}));
    static_assert(!conversion_rounds<S>(rational{3, 2}) && conversion_overflows<S>(rational{3, 2}));
}

// A double finer than a continuous grid's bound is off the grid; the
// predicates agree with the store.
TEST(ConversionTest, continuous_predicates_see_the_rational_store) {
    using C        = id<key{grid{{-1, 1}, max_denominator{std::int64_t{1} << 62}}}>;
    const double d = 0x1.644cb4ec9ec46p-20;
    EXPECT_EQ(C::try_make(d).error(), error::rounding_error);
    EXPECT_FALSE(conversion_overflows<C>(d));
    EXPECT_TRUE(conversion_loses<C>(d));
    EXPECT_FALSE(conversion_overflows<C>(0.25));
}

// numerator() returned int64 whenever the values fit it, and wrapped a
// reduced numerator past it. It is a num on the numerators' grid now.
TEST(ConversionTest, numerator_past_int64) {
    using I64             = std::int64_t;
    constexpr I64 I64_MAX = std::numeric_limits<I64>::max();
    using detail::big_int;
    using X      = id<key{grid{{I64{1} << 62, (I64{1} << 62) + 1}, rational{1, 2}}}>;
    const X    x = rational{(std::uint64_t{1} << 63) + 1, 2};
    const auto n = x.numerator();
    EXPECT_TRUE(n == (std::uint64_t{1} << 63) + 1);
    using Z      = id<key{grid{{-I64_MAX, -I64_MAX + 1}, rational{1, 2}}}>;
    const Z    z = rational{UINT64_MAX - 2, -2};
    const auto m = z.numerator();
    EXPECT_TRUE(m == -std::cw<grid_number{big_int{UINT64_MAX - 2}}>);
    // Numerators and denominators get the tightest integer grids.
    static_assert(grid_of<decltype(std::declval<id<"[0..10] 1/4">>().numerator())> == grid{0, 40});
    static_assert(grid_of<decltype(std::declval<id<"[0..1] <1000>">>().numerator())> ==
                  grid{0, 1000});
    static_assert(grid_of<decltype(std::declval<id<"[0..1] <1000>">>().denominator())> ==
                  grid{1, 1000});
}

// The one-shot casts OR-ed their flags with the type's, so the type's
// rounding mode or clamp won.
TEST(ConversionTest, casts_override_the_declared_policy) {
    EXPECT_EQ((id<"[0..100] round_floor">{2.5, clamp | round_half_away}), 3);
    EXPECT_EQ((id<"[0..100] round_half_even">{2.5, clamp | round_half_away}), 3);
    EXPECT_EQ((id<"[0..100] round_floor">{2.5, clamp | round_ceil}), 3);
    EXPECT_EQ((id<"[0..100] round_ceil">{2.2, clamp | round_half_away}), 2);
    EXPECT_EQ((id<"[0..100] clamp">{150, wrap}), 49);
    EXPECT_EQ((id<"[0..100] wrap">{150, clamp}), 100);
    EXPECT_EQ((id<"[0..100] round_floor">{7.9, clamp}), 7); // the type's rounding stays
}

TEST(ConversionTest, num_against_long_double) {
    using Q = id<"[-100..100] 1/4">;
    static_assert(!compares_with_fp<Q, long double> && !compares_with_fp<Q, double>);
}

// to<long double>() went through a double: 1 + 2^-60 came back as 1. It is
// now the long double nearest the exact value, rounded once.
TEST(ConversionTest, to_long_double_is_rounded_once) {
    using I64 = std::int64_t;
#if WIDE_LONG_DOUBLE
    using F = id<key{grid{{-2, 2}, per<(I64{1} << 62)>}}>;
    using T = id<"[-1..1] 1/3">;
    static_assert(F{(rational{1} + rational{1, I64{1} << 60})}.to<long double>() == 1.0L + 0x1p-60L);
    static_assert(T{rational{1, 3}}.to<long double>() == 1.0L / 3);
    const F f{(rational{-1} - rational{1, I64{1} << 62})};
    EXPECT_EQ(f.to<long double>(), -1.0L - 0x1p-62L);
    using Q = id<"[-1000000..1000000] 1/1000000007">;
    const Q q{rational{1, 1000000007}};
    EXPECT_EQ(q.to<long double>(), 1.0L / 1000000007);
    using S = id<"[-9223372036854775807..9223372036854775807] 1">;
    EXPECT_EQ(test::store<S>(test::at_run_time(I64{9223372036854775807})).to<long double>(), 9223372036854775807.0L);
#endif
}

// to<float>() rounded through a double: 1 + 2^-24 + 2^-60 rounded to the
// double 1 + 2^-24, a tie the float broke to even (1), not up.
TEST(ConversionTest, to_float_rounds_once) {
    using T     = id<key{grid{{0, 2}, per<(1ll << 60)>}}>;
    const T x   = T::from_raw(test::at_run_time((std::uint64_t{1} << 60) + (std::uint64_t{1} << 36) + 1), unsafe);
    const T low = T::from_raw(test::at_run_time((std::uint64_t{1} << 60) + (std::uint64_t{1} << 36) - 1), unsafe);
    const T tie = T::from_raw(test::at_run_time((std::uint64_t{1} << 60) + (std::uint64_t{1} << 36)), unsafe);
    EXPECT_EQ(x.to<float>(), 1.0f + 0x1p-23f);
    EXPECT_EQ(low.to<float>(), 1.0f);
    EXPECT_EQ(tie.to<float>(), 1.0f); // a true tie: to even
    static_assert(T::from_raw((std::uint64_t{1} << 60) + (std::uint64_t{1} << 36) + 1, unsafe).to<float>() ==
                  1.0f + 0x1p-23f);
}

// The noexcept conversion predicates classify non-finite input instead of raising.
TEST(ConversionTest, predicates_handle_non_finite_input) {
    using namespace q;
    using namespace q::formats;
    using B          = id<"[0..10]">;
    const double nan = std::numeric_limits<double>::quiet_NaN();
    const double inf = std::numeric_limits<double>::infinity();
    EXPECT_TRUE(conversion_overflows<B>(nan));
    EXPECT_TRUE(conversion_overflows<B>(-inf));
    EXPECT_FALSE(conversion_rounds<B>(nan));
    EXPECT_TRUE(conversion_loses<B>(inf));
    EXPECT_FALSE(conversion_loses<B>(3.0));
    EXPECT_TRUE(conversion_rounds<B>(3.5));
}

//---------------------------------------------------------------------------
// exact_cast (casts.hpp) — the success return (was static_assert only)
//---------------------------------------------------------------------------
// exact_cast returns the value on the in-range happy path (runtime)
TEST(ConversionTest, exact_cast_in_range_at_run_time) {
    using pct = id<"[0..100]">;
    pct p     = *exact_cast<pct>(test::at_run_time(42)); // an int may not fit: an expected
    ASSERT_EQ(p, 42);

    using coarse = id<"[0..10] 2">;
    ASSERT_TRUE(exact_cast<coarse>(4) == coarse{4}); // on-notch, in-range
}

//---------------------------------------------------------------------------
// conversion_rounds (predicates.hpp) — false out of range
//---------------------------------------------------------------------------
// conversion_rounds is false for out-of-range values (runtime)
TEST(ConversionTest, conversion_rounds_is_false_out_of_range) {
    using coarse = id<"[0..10] 2">;
    // Out of range is overflow, not truncation: the predicate is false.
    ASSERT_FALSE(conversion_rounds<coarse>(11));
    ASSERT_FALSE(conversion_rounds<coarse>(-1));
    // Contrast: off-notch but in range is truncation.
    ASSERT_TRUE(conversion_rounds<coarse>(3));
}

//---------------------------------------------------------------------------
// num -> num store into a dyadic target.
//---------------------------------------------------------------------------
// num -> dyadic conversion lands on the grid
TEST(ConversionTest, to_a_dyadic_grid_lands_on_the_grid) {
    using src_t = id<"[-2..2]">;                                 // integer-backed source
    using rb    = id<"[-2..2] 1/1024 round_half_away">;          // dyadic target

    src_t src{1};
    rb    dst = src; // num_like -> dyadic store
    ASSERT_EQ(to<double>(dst), 1.0);

    src_t neg{-2};
    rb    dn = neg;
    ASSERT_EQ(to<double>(dn), -2.0);
}

// An index (non-negative integers) converts to the builtin integers that
// hold its grid; nothing else converts, and nothing narrows.
TEST(ConversionTest, implicit_integer_conversion_of_an_index_only) {
    using idx = id<"[0..9]">;
    using off = id<"[-1..9]">;
    static_assert(std::is_convertible_v<idx, std::int64_t>);
    static_assert(std::is_convertible_v<idx, int>);
    static_assert(std::is_constructible_v<int, idx>);
    static_assert(casts_to_int64<idx>);
    static_assert(indexes_a_vector<idx>);
    static_assert(!std::is_convertible_v<off, std::int64_t> && !std::is_constructible_v<int, off>);
    static_assert(!casts_to_int64<off> && !indexes_a_vector<off>);
    static_assert(!std::is_convertible_v<id<"[0..9] 1/2 round_half_away">, std::int64_t>);
    static_assert(!std::is_convertible_v<id<"[0..10'000'000'000]">, int>); // would narrow silently
    static_assert(std::is_convertible_v<id<"[0..10'000'000'000]">, std::int64_t>);

    idx          a{5};
    std::int64_t val = a.to<std::int64_t>();
    ASSERT_EQ(val, 5);

    using idx2 = id<"[1..10]">;
    idx2 b{7};
    ASSERT_EQ(b.to<int>(), 7);

    // an array subscript names the index type
    int arr[] = {10, 20, 30, 40, 50};
    using ai  = id<"[0..4]">;
    ai c{3};
    ASSERT_EQ(arr[c], 40);
}

//---------------------------------------------------------------------------
// Case 3 — operator rational() fast path correctness
//---------------------------------------------------------------------------
// operator rational() round-trips through Q-format fast path
TEST(ConversionTest, rational_of_a_q_format_value) {
    using fp = id<"[0..255] 0x1p-8 unsafe">;

    // Bit-for-bit exactness over a sampling of values.
    for (int v : {0, 1, 50, 127, 254, 255}) {
        fp       b{v};
        rational r = b;
        ASSERT_EQ(r, rational{static_cast<unsigned>(v)});
        // round-trip back to fp.value
        ASSERT_EQ(b, v);
    }
}

// operator rational() handles fractional Q-format value
TEST(ConversionTest, rational_of_a_fractional_q_format_value) {
    using fp = id<"[0..255] 0x1p-8 unsafe">;
    // Raw=128 → value 128/256 = 0.5.
    auto     b = fp::from_raw(128, unsafe);
    rational r = b;
    ASSERT_EQ(r, 0.5_r);
}

//---------------------------------------------------------------------------
// numerator()/denominator() and to_value fast paths agree with the rational view.
//---------------------------------------------------------------------------
TEST(ConversionTest, fraction_and_to_value_fast_paths_match_rational) {
    using Q = id<"[-4..4] 1/8">; // dyadic, negative Lower
    static_assert(multiple_storage<Q> && q_format_fits<Q>);
    for (std::int64_t k = -32; k <= 32; ++k) {
        Q                  q = Q::from_raw(static_cast<Q::raw_type>(k), unsafe);
        const rational     r{q};
        const std::int64_t num = static_cast<std::int64_t>((r.Den < 0) ? std::uint64_t{0} - r.Num : r.Num);
        EXPECT_EQ(q.numerator(), num);
        EXPECT_EQ(q.denominator(), static_cast<std::int64_t>(abs_den(r.Den)));
    }
    using I = id<"[-30..90] 3">; // integer notch 3
    static_assert(multiple_storage<I> && integer_lattice<I>);
    for (std::int64_t v = -30; v <= 90; v += 3) {
        I i = test::store<I>(v);
        EXPECT_EQ(to_value(i), v);
        EXPECT_EQ(i.numerator(), v);
        EXPECT_EQ(i.denominator(), 1);
        I j;
        from_value(j, v);
        EXPECT_EQ(j.raw(), i.raw());
    }
}

} // namespace pinned_tests

// Arms no other test reaches, found by the reachability audit (gcov and an
// `if constexpr` probe over the suite).
namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// The exact paths of the conversion predicates: a double past the 64-bit
// rationals, a long double that is no double, grid numbers past 64 bits.
TEST(ConversionsArmTest, predicates_on_the_exact_paths) {
    using I = id<"[0..10]">;
    EXPECT_TRUE(conversion_overflows<I>(1e30) && !conversion_rounds<I>(1e30));
    EXPECT_TRUE(conversion_overflows<I>(1e30L));
    // Just past Upper, onto the bound by the grid's rounding: rounds.
    using C = id<"[0..1] <10> round_half_away">;
    EXPECT_TRUE(!conversion_overflows<C>(1.0L + 0x1p-63L) && conversion_rounds<C>(1.0L + 0x1p-63L));
    using P = id<"[1180591620717411303424..1180591620717411303424]">; // the point 2^70
    EXPECT_TRUE(!conversion_overflows<P>(0x1p70) && !conversion_rounds<P>(0x1p70));
    using W = id<"[0..1180591620717411303424]">;
    EXPECT_TRUE(!conversion_overflows<W>(5) && !conversion_rounds<W>(5));
}

// A point rounds nothing; on a fine lattice an in-range value whose 64-bit
// steps overflow is decided exactly.
TEST(ConversionsArmTest, rounds_on_a_point_and_past_the_64_bit_steps) {
    EXPECT_FALSE((conversion_rounds<id<"[5..5]">>(5)));
    EXPECT_FALSE((conversion_rounds<id<"[5..5]">>(rational{5})));
    EXPECT_TRUE(
        (conversion_rounds<id<"[0..4] 1/3">>(rational{(std::uint64_t{1} << 63) + 1, std::int64_t{1} << 62})));
}

// A lattice past the 64-bit rationals converts the values that fit; one
// past them is reported.
TEST(ConversionsArmTest, rational_of_a_value_past_64_bits) {
    using T = id<"[-12000000000000000000..12000000000000000000] 3/2">;
    static_assert(detail::rational_readable<T>);
    const T t = T::from_step(15333333333333333333_q);                         // 10999999999999999999.5
    EXPECT_DEATH((void)rational{t}, "libq: value past the 64-bit rationals"); // a precondition
}
} // namespace reached_arms_tests

namespace pinned_tests {
using namespace q;
using namespace q::formats;

// A continuous grid whose bound passes 64 bits (small limits, a fraction raw)
// takes the predicates' exact path: the 64-bit one read the bound as a 64-bit
// rational and raised inside the noexcept predicates (terminate), also under
// parse_exact.
TEST(ConversionsPinnedTest, predicates_on_a_bound_past_64_bits) {
    using F = id<"[0..1] <1180591620717411303424>">; // bound 2^70
    static_assert(detail::fraction_storage<F>);
    EXPECT_FALSE(conversion_rounds<F>(test::at_run_time(0)));
    EXPECT_TRUE(conversion_overflows<F>(test::at_run_time(2)));
    EXPECT_FALSE(conversion_rounds<F>(test::at_run_time(0.5)));
    EXPECT_TRUE(parse_exact<F>("0").has_value());
    EXPECT_TRUE(parse_exact<F>("0.5").has_value());
}
} // namespace pinned_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// to<long double>() and to<float>() of exact values past the type's range
// are ±infinity, below its least subnormal 0; zero is 0.
TEST(ConversionsArmTest, floats_of_values_past_the_range) {
    using Big = id<key{grid{{0, grid_number{detail::grid_int{1} << 20000}}, grid_number{detail::grid_int{1} << 19990}}}>;
    EXPECT_EQ(Big::from_step(1024_q).to<long double>(), std::numeric_limits<long double>::infinity());
    EXPECT_EQ(Big::from_step(1024_q).to<float>(), std::numeric_limits<float>::infinity());
    using F = id<"[0..340282366920938463463374607431768211456]">; // to 2^128
    EXPECT_EQ(F{340282366920938463463374607431768211456_q}.to<float>(), std::numeric_limits<float>::infinity());
    using T = id<key{grid{{0, 1}, max_denominator{grid_number{detail::grid_int{1} << 20000}}}}>;
    EXPECT_EQ((*parse_exact<T>("0")).to<long double>(), 0.0L);
    EXPECT_EQ((*parse_exact<T>("0x1p-19999")).to<long double>(), 0.0L);
}

// rational{long double}: |v| ≥ 2^64 raises; finer than 2^-62 is truncated.
TEST(ConversionsArmTest, rational_of_a_long_double) {
    EXPECT_DEATH((void)rational{test::at_run_time(1e30L)}, "libq"); // (detail) a precondition
    EXPECT_EQ(rational{test::at_run_time(1e-30L)}, 0);
    EXPECT_EQ(rational{test::at_run_time(1.0L + 0x1p-63L)}, 1);
    EXPECT_EQ(rational{test::at_run_time(0.0)}, 0);
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// A notch-0 point (id<"[5]">; {5, 5} derives notch 1) rounds nothing,
// on the 64-bit path and the exact one; an integer compares on the left.
TEST(ConversionsArmTest, notch_zero_point_and_reversed_comparison) {
    using P = id<"[5]">;
    static_assert(grid_of<P>.Notch == 0);
    EXPECT_FALSE(conversion_rounds<P>(5));
    EXPECT_FALSE(conversion_rounds<P>(id<"[0..1180591620717411303424]">{5}));
    EXPECT_TRUE((5 < rational{test::at_run_time(11), 2}));
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// A rational against a long double finer than a double.
TEST(ConversionsArmTest, rational_against_a_long_double) {
    const long double up = test::at_run_time(1.0L + 0x1p-63L);
    EXPECT_TRUE(rational{1} < up);
    EXPECT_TRUE(rational{-1} > -up);
    EXPECT_FALSE(rational{2} < up);
}
} // namespace reached_arms_tests

//---------------------------------------------------------------------------
// Builtin integers past 64 bits (__int128 under the GNU dialects, where it is
// std::integral): stored, compared and read exactly, never through int64 or
// the 64-bit rational.
//---------------------------------------------------------------------------
#if LIBQ_HAS_INT128
namespace wide_builtin_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

template <class S, class U>
void check_wide_builtins() {
    const S big  = (S{1} << 70) | 5; // 2^70 + 5
    const U ubig = (U{1} << 100) | 3;
    using W      = id<key{grid{0, 1180591620717411303424_g * 4}}>;                // [0, 2^72]
    using WS     = id<"[-1180591620717411303424..1180591620717411303424]">;       // [-2^70, 2^70]
    using u64    = id<"[0..18446744073709551615]">;

    // Grid numbers and the type's interval.
    static_assert(grid_number{S{1} << 100} == 1267650600228229401496703205376_g);
    static_assert(grid_number{-(S{1} << 100)} == -1267650600228229401496703205376_g);
    static_assert(interval_of<S>.Lower == -170141183460469231731687303715884105728_g); // −2^127
    static_assert(interval_of<U>.Upper == 340282366920938463463374607431768211455_g);  // 2^128 − 1
    static_assert(static_cast<S>(detail::big_int{-big}) == -big && static_cast<U>(detail::big_int{ubig}) == ubig);

    // Stores: out of a 64-bit grid by the policy, never truncated.
    EXPECT_TRUE((id<"[0..100] clamp">{big} == 100));
    EXPECT_TRUE((id<"[0..100] clamp">{-big} == 0));
    EXPECT_TRUE((id<"[0..9] wrap">{big} == 9)); // 2^70 ≡ 4 (mod 10)
    EXPECT_EQ((test::store_error<id<"[0..100]">>(test::at_run_time(big))), error::overflow);
    EXPECT_EQ((test::store_error<id<"[0..100]">>(test::at_run_time(ubig))), error::overflow);
    EXPECT_TRUE((id<"[0..10] 1/4 clamp">{big} == 10));
    EXPECT_TRUE((id<"[1/2..21/2] 1 clamp">{big} == rational{21, 2}));
    EXPECT_TRUE((id<"[0..10] <3> clamp">{big} == 10));
    EXPECT_TRUE((id<"[0..10] 1/4">{S{7}} == 7));
    EXPECT_TRUE(test::store<W>(test::at_run_time(big)) == big);

    // Comparisons.
    EXPECT_FALSE((id<"[0..100]">{5} == test::at_run_time(big)));
    EXPECT_TRUE((id<"[0..100]">{5} < big));
    EXPECT_TRUE((id<"[0..100]">{5} > -big));
    EXPECT_TRUE((id<"[0..100]">{5} == S{5}));
    EXPECT_TRUE((id<"[0..100]">{5} < ubig));
    EXPECT_TRUE(WS{-(big - 10)} == -(big - 10));
    EXPECT_TRUE(WS{-(big - 10)} < -(big - 11));

    // Reads.
    EXPECT_TRUE((id<"[-5..5]">{-3}.template to<S>() == S{-3}));
    EXPECT_TRUE((id<"[-5..5]">{-3}.template to<S>() == S{-3}));
    EXPECT_FALSE((id<"[-5..5]">{-3}.template to<U>().has_value()));
    EXPECT_TRUE(W{big}.template to<S>() == big);
    EXPECT_TRUE(u64{18446744073709551615u}.template to<U>() == U{18446744073709551615u});
    EXPECT_TRUE(W::from_step(big) == W{big});

    // A 64-bit rational has no such integer.
    EXPECT_DEATH((void)rational{test::at_run_time(big)}, "libq"); // (detail) a precondition
    EXPECT_FALSE((conversion_overflows<id<"[0..2361183241434822606848]">>(big)));
    EXPECT_TRUE((conversion_overflows<id<"[0..100]">>(big)));
}

TEST(ConversionTest, builtin_integers_past_64_bits) {
    []<class S>() {
        if constexpr (std::integral<S>)
            check_wide_builtins<S, std::make_unsigned_t<S>>();
    }.template operator()<__int128>();
}

// A generator wider than 64 bits: each draw takes one output's low 64 bits.
struct wide_generator {
    using result_type                  = unsigned __int128;
    unsigned __int128            State = 0;
    static constexpr result_type min() { return 0; }
    static constexpr result_type max() { return ~result_type{0}; }
    constexpr result_type        operator()() { return State = (State << 1) | ((result_type{1} << 64) + 7); }
};
TEST(ConversionTest, uniform_from_a_generator_past_64_bits) {
    []<class G>() {
        if constexpr (std::uniform_random_bit_generator<G>) {
            G g;
            EXPECT_EQ(detail::random_word(g), std::uint64_t{7}); // (2^64 + 7) mod 2^64
            const auto v = uniform<id<"[0..100]">>(g);
            EXPECT_TRUE(v >= 0 && v <= 100);
        }
    }.template operator()<wide_generator>();
}
} // namespace wide_builtin_tests
#endif

// int64 is std::int64_t's whole range; its negation and |x| reach 2^63.
namespace int64_tests {
using namespace q;
using namespace q::formats;
TEST(ConversionTest, int64_full_range) {
    static_assert(lower_of<int64> == -9223372036854775808_g && upper_of<int64> == 9223372036854775807_g);
    static_assert(std::is_same_v<int64::raw_type, std::int64_t>);
    const int64 lo{test::at_run_time(std::numeric_limits<std::int64_t>::min())};
    EXPECT_EQ(lo.to<std::int64_t>(), std::numeric_limits<std::int64_t>::min());
    const auto neg = -lo;
    static_assert(upper_of<decltype(neg)> == 9223372036854775808_g);
    EXPECT_TRUE(neg == 9223372036854775808_q);
    EXPECT_TRUE(math::abs(lo) == 9223372036854775808_q);
    EXPECT_EQ(math::abs(lo).to<std::uint64_t>(), std::uint64_t{1} << 63);
    EXPECT_EQ(to_string(lo), "-9223372036854775808");
}
} // namespace int64_tests

// The integer fast paths of to<T>, of a store onto a notch that is not 1/K,
// and of a wrap within one period, each against plain integer arithmetic
// over every value.
namespace integer_fast_path_tests {
using namespace q;

// n / d rounded by a mode, in long long: the reference.
enum class ref_mode { trunc, floor, ceil, half_away, half_even };
constexpr long long ref_div(long long n, long long d, ref_mode m) {
    long long q = n / d, r = n % d; // toward zero, d > 0
    if (r == 0)
        return q;
    const bool      neg = n < 0;
    const long long ar  = r < 0 ? -r : r;
    bool            away;
    switch (m) {
    case ref_mode::trunc:
        away = false;
        break;
    case ref_mode::floor:
        away = neg;
        break;
    case ref_mode::ceil:
        away = !neg;
        break;
    case ref_mode::half_away:
        away = 2 * ar >= d;
        break;
    default:
        away = 2 * ar > d || (2 * ar == d && (q & 1) != 0);
    }
    return away ? q + (neg ? -1 : 1) : q;
}

template <policy_flag F>
constexpr ref_mode ref_of = F == round_floor       ? ref_mode::floor
                            : F == round_ceil      ? ref_mode::ceil
                            : F == round_half_away ? ref_mode::half_away
                            : F == round_half_even ? ref_mode::half_even
                                                   : ref_mode::trunc;

template <policy_flag F>
void check_to_int() {
    using q = id<"[-8..8] 1/16">; // values n/16, n in [-128, 128]
    for (int n = -128; n <= 128; ++n) {
        const q x = q::from_raw(static_cast<detail::raw_t<q>>(n), unsafe);
        EXPECT_EQ((to<int>(x, make_policy<F>())), ref_div(n, 16, ref_of<F>)) << n;
        const auto u = to<std::uint8_t>(x, make_policy<F>()); // negative results do not fit
        const auto r = ref_div(n, 16, ref_of<F>);
        if (r < 0)
            EXPECT_EQ(u.error(), error::overflow) << n;
        else
            EXPECT_EQ(*u, r) << n;
    }
}

TEST(IntegerFastPathTest, to_integer_rounds_as_the_reference) {
    check_to_int<round_toward_zero>();
    check_to_int<round_floor>();
    check_to_int<round_ceil>();
    check_to_int<round_half_away>();
    check_to_int<round_half_even>();
    // Without permission to round, a fraction is an error; an integer is not.
    using q = id<"[-8..8] 1/16">;
    EXPECT_EQ((q{0.1875_q}.to<int>().error()), error::rounding_error);
    EXPECT_EQ(*q{-3_q}.to<int>(), -3);
    // An integer grid past the target: only the range is checked.
    using wide = id<"[-1000..1000]">;
    EXPECT_EQ(*wide{255}.to<std::uint8_t>(), 255);
    EXPECT_EQ(wide{256}.to<std::uint8_t>().error(), error::overflow);
    EXPECT_EQ(wide{-1}.to<std::uint8_t>().error(), error::overflow);
    EXPECT_EQ(*wide{-128}.to<std::int8_t>(), -128);
    EXPECT_EQ(wide{-129}.to<std::int8_t>().error(), error::overflow);
}

template <policy_flag F>
void check_coarse_store() {
    using sixty = id<"[-600..600] 60">;           // anchored, notch 60
    using odd   = id<"[-7..14] 7/2">;             // anchored, notch 7/2
    using off   = id<"[1..601] 60">;              // unanchored: 1, 61, …
    for (int n = -600; n <= 600; ++n) {
        const auto r = sixty::try_make(n, make_policy<F>());
        ASSERT_TRUE(r) << n;
        EXPECT_EQ(*r, ref_div(n, 60, ref_of<F>) * 60) << n;
    }
    for (int n = -7; n <= 14; ++n) {
        const auto r = odd::try_make(n, make_policy<F>()); // 2n / 7 notches
        ASSERT_TRUE(r) << n;
        EXPECT_EQ(static_cast<long long>(r->step()) - 2, ref_div(2 * n, 7, ref_of<F>)) << n;
    }
    for (int n = 1; n <= 601; ++n) {
        const auto r = off::try_make(n, make_policy<F>());
        ASSERT_TRUE(r) << n;
        // The same store through the 64-bit fraction: the general path.
        EXPECT_EQ(*r, *off::try_make(detail::rational{n}, make_policy<F>())) << n;
    }
}

TEST(IntegerFastPathTest, stores_onto_a_coarse_notch_round_as_the_reference) {
    check_coarse_store<round_toward_zero>();
    check_coarse_store<round_floor>();
    check_coarse_store<round_ceil>();
    check_coarse_store<round_half_away>();
    check_coarse_store<round_half_even>();
    using sixty = id<"[-600..600] 60">;
    EXPECT_EQ(sixty::try_make(61).error(), error::rounding_error);
    EXPECT_EQ(*sixty::try_make(-120), -120);
    EXPECT_EQ(sixty::try_make(660).error(), error::overflow);
}

TEST(IntegerFastPathTest, a_wrap_within_one_period_is_the_modulo) {
    using deg = id<"[0..359] wrap">;
    using off = id<"[-5..6] wrap">; // period 12
    for (int a = 0; a < 360; a += 7)
        for (int b = 0; b < 360; ++b) {
            deg x{a}, y{a};
            x += deg{b};
            y -= deg{b};
            EXPECT_EQ(x, (a + b) % 360);
            EXPECT_EQ(y, ((a - b) % 360 + 360) % 360);
        }
    for (int a = -5; a <= 6; ++a)
        for (int b = -5; b <= 6; ++b) {
            off x{a}, y{a};
            x += off{b};
            y -= off{b};
            EXPECT_EQ(x, ((a + b + 5) % 12 + 12) % 12 - 5) << a << ' ' << b;
            EXPECT_EQ(y, ((a - b + 5) % 12 + 12) % 12 - 5) << a << ' ' << b;
        }
    deg top{359}, bottom{0};
    ++top;
    --bottom;
    EXPECT_EQ(top, 0);
    EXPECT_EQ(bottom, 359);
    // More than one period away: the general fold.
    deg far{10};
    far += id<"[0..10000]">{725};
    EXPECT_EQ(far, 15);
}
} // namespace integer_fast_path_tests

// a store that reports: may_store against every value of small grids
namespace may_store_tests {
using namespace q;
using namespace q::formats;

// The values of a small lattice, by counting its steps.
template <class B>
constexpr auto all_values() {
    std::array<B, static_cast<std::size_t>(step_count_of<B>.template to<int>()) + 1> v{};
    for (int i = 0; auto& x : v)
        x = B::from_step(step_t<B>{i++, unsafe});
    return v;
}

// A value in twelfths, a whole number on every grid here: a reference in plain integers.
long twelfths(double v) { return std::lround(v * 12); }

// What the store of v reports.
template <class L>
error expected_error(double v, bool clamps) {
    const long lo{twelfths(static_cast<double>(lower_of<L>))}, hi{twelfths(static_cast<double>(upper_of<L>))};
    const long x{twelfths(v)};
    if (x < lo || hi < x)
        return clamps ? error{} : error::overflow;
    return (x - lo) % twelfths(static_cast<double>(notch_of<L>)) == 0 ? error{} : error::rounding_error;
}

// exact_cast<L>(r) as an expected, also where it cannot fail.
template <class L, class R>
std::expected<L, error> cast_exactly(const R& r) {
    return exact_cast<L>(r);
}

// (Function templates, not generic lambdas: a discarded branch there is still checked for the outer L and R.)
template <class L, class R, policy_flag F>
void check_flags() {
    constexpr bool clamps{has_flag(F, clamp)};
    bool           any{false};
    for (const R& r : all_values<R>())
        any |= expected_error<L>(r.template to<double>(), clamps) == error{};
    EXPECT_EQ((detail::may_store<L, R, F>), any) << to_string(all_values<R>()[0]) << " into " << to_string(L{});
    EXPECT_EQ((requires(const R& r) { L::try_make(r, make_policy<F>()); }), any);
    if constexpr (detail::may_store<L, R, F>)
        for (const R& r : all_values<R>()) {
            const error e{expected_error<L>(r.template to<double>(), clamps)};
            const auto  made{L::try_make(r, make_policy<F>())};
            EXPECT_EQ(made ? error{} : made.error(), e) << to_string(r);
            L     x{all_values<L>()[0]};
            error ec{};
            x.on_error(ec, make_policy<F>()) = r;
            EXPECT_EQ(ec, e) << to_string(r);
            if constexpr (F == detail::none) {
                error hook{};
                L     y{all_values<L>()[0]};
                y.on_error([&](auto&, error c, auto) { hook = c; }) = r;
                EXPECT_EQ(hook, e) << to_string(r);
                if (made) {
                    EXPECT_TRUE(*made == r && x == r && y == r);
                }
                const auto cast{cast_exactly<L>(r)};
                EXPECT_EQ(cast ? error{} : cast.error(), e);
            }
        }
    if constexpr (F == detail::none) {
        EXPECT_EQ((requires(const R& r) { exact_cast<L>(r); }), any);
    }
}

template <class L, class R>
void check_pair() {
    check_flags<L, R, detail::none>();
    check_flags<L, R, clamp>();
}

template <class... G>
void check_all() {
    const auto row = []<class L>(std::type_identity<L>) { (check_pair<L, G>(), ...); };
    (row(std::type_identity<G>{}), ...);
}

TEST(MayStoreTest, a_finer_source_reports_and_a_certain_failure_does_not_compile) {
    check_all<id<"[0..10]">, id<"[0..10] 1/2">, id<"[0.5..9.5] 1">, id<"[0..9] 3">, id<"[1..10] 3">, id<"[-4..24] 28">,
              id<"[2..12] 5">, id<"[20..30]">, id<"[0..2] 2/3">, id<"[-1.25..1] 3/4">, id<"[1/3..7/3] 1/3">>();
}
} // namespace may_store_tests

// ---------------------------------------------------------------------------
// Sources that no 64-bit rational holds
// ---------------------------------------------------------------------------
namespace far_source_tests {
using namespace q;

TEST(FarSourceTest, long_double_with_bits_past_the_double) {
    if (LDBL_MANT_DIG <= 53)
        GTEST_SKIP();
    using rounds = id<"[-8..8] 1/1000 round_half_even">;
    using exact  = id<"[-8..8] 1/1024">;
    const long double tiny = std::ldexp(1.0L, -62);
    EXPECT_TRUE(rounds::try_make(1.5L + tiny).value() == 1.5_q);
    EXPECT_TRUE(rounds::try_make(8.0L + tiny).value() == 8_q); // rounded, then in range
    EXPECT_EQ(rounds::try_make(8.001L).error(), error::overflow);
    EXPECT_EQ(exact::try_make(1.5L + tiny).error(), error::rounding_error);
    EXPECT_TRUE(conversion_rounds<exact>(1.5L + tiny) && !conversion_overflows<exact>(1.5L + tiny));
    EXPECT_TRUE(conversion_overflows<exact>(std::ldexp(1.0L, 16'000)) && !conversion_loses<exact>(1.5L));
}

TEST(FarSourceTest, doubles_past_2_64) {
    using big            = id<"[-1e30..1e30]">;
    constexpr double inf = std::numeric_limits<double>::infinity();
    EXPECT_EQ(to_string(big::try_make(0x1p80).value()), "1208925819614629174706176");
    EXPECT_EQ(to_string(big::try_make(-0x1.8p90).value()), "-1856910058928070412348686336");
    EXPECT_EQ(big::try_make(1e31).error(), error::overflow);
    EXPECT_EQ(big::try_make(inf).error(), error::not_finite);

    id<"[-1e30..1e30] clamp|round_half_even"> x{0};
    x = 1e40;
    EXPECT_TRUE(x.to<double>() == 1e30);
    int  calls = 0;
    bool above = false;
    const auto hook = [&](auto&, const auto& over) {
        ++calls;
        above = over > 0;
    };
    x.on_clamp(hook) = -inf;
    EXPECT_TRUE(calls == 1 && !above && x.to<double>() == -1e30);
    x.on_clamp(hook) = inf;
    EXPECT_TRUE(calls == 2 && above && x.to<double>() == 1e30);
}

// From the notch 1/1000003 to 1/999983 over 4·10¹²: the step count times the ratio passes 64 bits.
TEST(FarSourceTest, notches_without_a_common_step) {
    using from = id<"[0..4e12] 1/1000003">;
    using onto = id<"[0..4e12] 1/999983">;
    std::mt19937_64 g{4};
    for (int k = 0; k < 20'000; ++k) {
        const auto s = static_cast<std::int64_t>(g() % 4'000'000'000'000'000'000);
        const onto l{from::from_raw(static_cast<from::raw_type>(s), unsafe), round_floor};
        // ⌊s·999983/1000003⌋ by parts: s = a·1000003 + b.
        const std::int64_t a = s / 1000003, b = s % 1000003;
        ASSERT_EQ(static_cast<std::int64_t>(l.raw()), a * 999983 + b * 999983 / 1000003) << s;
    }
}
} // namespace far_source_tests
