// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Grids: construction and validation (grid, interval, bounds),
// the grid operators, and the literals _r, _g and _q.

#include <q/id.hpp>
#include <q/id/casts.hpp>
#include <q/id/detail/rational.hpp>
#include <q/id/formats.hpp>
#include <q/id/grid.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/math.hpp>

#include <gtest/gtest.h>

#include <cfloat>
#include <cmath>
#include <cstdint>
#include <expected>
#include <limits>
#include <ranges>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

#include "support.hpp"

// grid
namespace grid_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// grid structured binding
TEST(GridTest, grid_structured_binding) {

    grid g{{0, 100}, 2};
    auto [lower, upper, notch, max_den] = g;
    ASSERT_EQ(lower, 0);
    ASSERT_EQ(upper, 100);
    ASSERT_EQ(notch, 2);
    ASSERT_EQ(max_den, 0); // a lattice bounds its denominators itself
}

// grid construction and step_count
TEST(GridTest, grid_construction_and_max_notch) {
    static_assert(grid{{0, 100}, 1}.step_count() == detail::grid_int{100});
    static_assert(grid{{1, 5}, 0.25}.step_count() == detail::grid_int{16});
    static_assert(grid{{0, std::numeric_limits<std::uint64_t>::max()}, 1}.step_count() ==
                  detail::grid_int{std::numeric_limits<std::uint64_t>::max()});
}

// _q points and num values work as grid corners
TEST(GridTest, point_nums_work_as_grid_corners) {
    // Corners are grid numbers, so a point num (30_q) converts to one.
    static_assert(grid{0, 30_q} == grid{0, 30});
    static_assert(grid{5_q, 10_q} == grid{5, 10});
    static_assert(grid{2_q} == grid{2}); // 1-arg point grid
    static_assert(grid{0_q, 8_q, 2_q} == grid{0, 8, 2});
    // ...and as num<> grid-spec corners (the rifle.cpp use case).
    static_assert(grid_of<id<key{grid{0, 30_q}, wrap}>> == grid_of<id<key{grid{0, 30}, wrap}>>);
}

// grid raw_for selection
TEST(GridTest, grid_storage_min_selection) {
    // Notch 0 with a bound that fits 64 bits -> rational
    static_assert(std::is_same_v<raw_for_t<grid{{0, 10}, max_denominator{1000}}>, rational>);

    // Notch 1, lower 0 -> smallest unsigned that fits Upper
    static_assert(std::is_same_v<raw_for_t<grid{0, 100, 1}>, std::uint8_t>);
    static_assert(std::is_same_v<raw_for_t<grid{0, 1000, 1}>, std::uint16_t>);
    static_assert(std::is_same_v<raw_for_t<grid{0, 100000, 1}>, std::uint32_t>);

    // Signed integer case (notch 1, negative lower)
    static_assert(std::is_same_v<raw_for_t<grid{-127, 127, 1}>, std::int8_t>);
    static_assert(std::is_same_v<raw_for_t<grid{-32000, 32000, 1}>, std::int16_t>);

    // Lower above 0: the value when it is no wider than the index, else the index
    static_assert(raw_counts_from_zero<grid{5, 100, 1}> && std::is_same_v<raw_for_t<grid{5, 100, 1}>, std::uint8_t>);
    static_assert(raw_counts_from_zero<grid{1024, 65535, 1}>);
    static_assert(std::is_same_v<raw_for_t<grid{1024, 65535, 1}>, std::uint16_t>);
    static_assert(!raw_counts_from_zero<grid{200, 300, 1}> && std::is_same_v<raw_for_t<grid{200, 300, 1}>, std::uint8_t>);
    // another notch from 0 up, or a lattice off 0, keeps the index
    static_assert(!raw_counts_from_zero<grid{{0, 1}, rational{1, 256}}>);
    static_assert(!raw_counts_from_zero<grid{{0.5_r, 10.5_r}, 1}>);
    static_assert(!raw_counts_from_zero<grid{{200, 400}, rational{1, 10}}>);
    // … and with values below 0 it is value/notch where no wider: a signed Q format's own pattern
    static_assert(std::is_same_v<raw_for_t<grid{{-1, 1}, per<32768>, bounds::half_open}>, std::int16_t>);
    static_assert(std::is_same_v<raw_for_t<grid{{-32768, 32768}, per<65536>, bounds::half_open}>, std::int32_t>);
    static_assert(std::is_same_v<raw_for_t<grid{{-40, 60}, 0.5_r}>, std::int8_t>);
    static_assert(std::is_same_v<raw_for_t<grid{{-60, 60}, 5}>, std::int8_t>);
    static_assert(!raw_counts_from_zero<grid{{-10, 100}, 0.5_r}>); // −20..200 needs 16 bits, 0..220 eight
    static_assert(std::is_same_v<raw_for_t<grid{{-10, 100}, 0.5_r}>, std::uint8_t>);
}

// grid arithmetic
TEST(GridTest, grid_arithmetic) {
    {
        SCOPED_TRACE("add aligns notches via gcd");
        constexpr grid a{{0, 10}, 1};
        constexpr grid b{{0, 5}, 1};
        constexpr auto r = a + b;
        ASSERT_TRUE(r.Lower == 0);
        ASSERT_TRUE(r.Upper == 15);
        ASSERT_TRUE(r.Notch == 1);
    }

    {
        SCOPED_TRACE("multiply takes bounding box and lcm-ish notch");
        constexpr grid a{{0, 10}, 1};
        constexpr grid b{{0, 5}, 1};
        constexpr auto r = a * b;
        ASSERT_TRUE(r.Lower == 0);
        ASSERT_TRUE(r.Upper == 50);
    }

    {
        SCOPED_TRACE("divide by zero-only interval yields division_by_zero");
        constexpr grid a{{0, 10}, 1};
        constexpr grid zero{{0, 0}, 0}; // pure zero-point grid
        constexpr auto r = a / zero;
        ASSERT_FALSE(r.has_value());
        ASSERT_EQ(r.error(), error::division_by_zero);
    }

    {
        SCOPED_TRACE("divide by positive interval excluding zero");
        constexpr grid a{{0, 10}, 1};
        constexpr grid b{{2, 5}, 1};
        constexpr auto r = a / b;
        ASSERT_TRUE(r.has_value());
    }

    {
        SCOPED_TRACE("divide by interval [0, U] excludes zero from divisor by stepping in by notch");
        constexpr grid a{{0, 10}, 1};
        constexpr grid b{{0, 5}, 1}; // includes zero, positive upper
        constexpr auto r = a / b;
        ASSERT_TRUE(r.has_value());
        ASSERT_TRUE(r->Lower == 0);
        ASSERT_TRUE(r->Upper == 10); // 10 / 1 = 10
        ASSERT_TRUE(r->Notch == 0);
    }

    {
        SCOPED_TRACE("divide by interval [L, 0] (negative side only)");
        constexpr grid a{{0, 10}, 1};
        constexpr grid b{{-5, 0}, 1}; // includes zero, negative lower
        constexpr auto r = a / b;
        ASSERT_TRUE(r.has_value());
        // dividing positives by negatives gives non-positive result
        ASSERT_TRUE(r->Upper <= 0);
        ASSERT_TRUE(r->Notch == 0);
    }

    {
        SCOPED_TRACE("divide by interval that straddles zero");
        constexpr grid a{{1, 10}, 1};
        constexpr grid b{{-5, 5}, 1}; // straddles zero
        constexpr auto r = a / b;
        ASSERT_TRUE(r.has_value());
        // result must span both signs once we exclude zero
        ASSERT_TRUE(r->Lower < 0);
        ASSERT_TRUE(r->Upper > 0);
        ASSERT_TRUE(r->Notch == 0);
    }

    {
        SCOPED_TRACE("divide by zero-notch interval that straddles zero");
        constexpr grid a{{1, 10}, 1};
        constexpr grid b{{-5, 5}, 0}; // unbounded: its values come arbitrarily close to 0
        static_assert((a / b).error() == error::overflow);
        constexpr grid c{{-5, 5}, max_denominator{4}}; // nonzero values are at least 1/4 in magnitude
        constexpr auto r = a / c;
        ASSERT_TRUE(r.has_value());
        ASSERT_TRUE(r->Lower == -40);
        ASSERT_TRUE(r->Upper == 40);
    }
}

// grid validate
TEST(GridTest, grid_validate) {
    static_assert(grid::validate<grid{{0, 10}, 1}>());
    static_assert(grid::validate<grid{{0, 10}, rational{1u, 2}}>());
    static_assert(grid::validate<grid{0_r}>()); // point grid, notch=0
}

// valid(), which every num type checks first, is false for each grid validate() rejects
// (their messages: tests/fail).
TEST(GridTest, valid_is_false_for_each_grid_validate_rejects) {
    static_assert(grid{{0, 10}, 1}.valid() && grid{{0.5, 10.5}, 1}.valid() && grid{3}.valid());
    static_assert(grid{{0, 1}, max_denominator{1000}}.valid());
    static_assert(!grid{interval{10, 0}, 1}.valid());  // Lower past Upper
    static_assert(!grid{{0, 10}, -2}.valid());         // a negative notch
    static_assert(!grid{{0, 10}, 3}.valid());          // a notch that does not divide the interval
    static_assert(!grid{{0, 1}, 0}.valid());           // continuous without a bound
    constexpr auto bounded = [](grid g) {
        g.MaxDenominator = 10;
        return g;
    };
    static_assert(!bounded(grid{{0, 10}, 1}).valid()); // a bound on a lattice
    static_assert(!bounded(grid{3}).valid());          // a bound on a point
}

// grid{lo, hi} derives the notch as gcd(1, Lower, Upper): the coarsest step 1/k
// keeping every integer and both limits on the lattice.
TEST(GridTest, two_limit_ctor_derives_the_notch) {
    static_assert(per<16> == rational{1, 16}); // per<D> is the step 1/D
    static_assert(-1.2_q == rational{-6, 5});
    static_assert(grid{0, 100}.Notch == 1); // integers: unchanged
    static_assert(grid{-40, 85}.Notch == 1);
    static_assert(grid{0.0, 1.0}.Notch == 1);
    static_assert(grid{0.5, 10}.Notch == rational{1, 2});
    static_assert(grid{-2.5, 0.75}.Notch == rational{1, 4});
    static_assert(grid{-1.2_q, 0.6_q}.Notch == rational{1, 5});
    static_assert(grid{0.1_r, 1}.Notch == rational{1, 10});
    static_assert(grid{0, 0x1p-10}.Notch == rational{1, 1024});   // at the double bound
    static_assert(grid{0, 0x1p-11_r}.Notch == rational{1, 2048}); // exact spelling: no bound
    // Big grid numbers: the exact notch 1/(2^62·(2^62−1)), past 64 bits.
    static_assert(grid{"1/4611686018427387904"_q, "1/4611686018427387903"_q}.Notch ==
                  grid_number{detail::big_int{1}, detail::big_int{1ll << 62} * detail::big_int{(1ll << 62) - 1}});
    static_assert(grid::validate<grid{-1.2_q, 0.6_q}>());
    // _g: grid numbers from decimal literals, exactly, of any size.
    static_assert(grid{0, 2.5_g}.Notch == rational{1, 2});
    static_assert(1'000_g == 1000 && 25e-2_g == rational{1, 4} && 1.5e3_g == 1500);

    using half = id<"[0.5..10]">;
    static_assert(std::is_same_v<half::raw_type, std::uint8_t>);
    static_assert(max_index_of<half> == 19);
    EXPECT_EQ(rational{half{2.5}}, (rational{5, 2}));
}

namespace {
// The derived notch 1/k must keep 1, Lower and Upper on the lattice, and be the
// coarsest such step. A coarser 1/m (m a proper divisor of k) works only if
// 1/(k/p) works for some prime p | k, so checking those suffices.
template <grid G>
constexpr bool derived_notch_is_coarsest() {
    const rational n = G.Notch;
    if (n.Num != 1)
        return false; // always 1/k
    auto on = [](rational v, rational step) { return divides_evenly(v, step); };
    if (!on(1, n) || !on(G.Lower, n) || !on(G.Upper, n))
        return false;
    const std::uint64_t k    = abs_den(n.Den);
    std::uint64_t       rest = k;
    for (std::uint64_t p = 2; p * p <= rest || rest > 1; ++p) {
        if (p * p > rest)
            p = rest; // rest is prime
        if (rest % p != 0)
            continue;
        while (rest % p == 0)
            rest /= p;
        const rational coarser{std::uint64_t{1}, static_cast<std::int64_t>(k / p)};
        if (on(G.Lower, coarser) && on(G.Upper, coarser))
            return false; // a coarser step works
    }
    return true;
}

template <grid G>
constexpr bool max_index_matches() {
    const rational span = (detail::to_rational(G.Upper) - detail::to_rational(G.Lower));
    return rational{detail::max_index(G)} == (span / detail::to_rational(G.Notch));
}
} // namespace

// grid{lo, hi} with fractional limits: the notch is 1/lcm of the limits'
// denominators (after reduction), the grid validates, and libq works on it.
TEST(GridTest, derived_notch_of_fraction_pairs) {
    // {13/16, 3/10} in valid order: lcm(16, 10) = 80 → slots 24/80 .. 65/80.
    constexpr grid a{0.3_q, 0.8125_q};
    static_assert(a.Notch == rational{1, 80});
    static_assert(a.step_count() == detail::grid_int{41});
    static_assert(grid::validate<a>() && derived_notch_is_coarsest<a>() && max_index_matches<a>());

    // Reversed order is not an interval: the notch still derives, the grid is invalid.
    static_assert(grid{0.8125_q, 0.3_q}.Notch == rational{1, 80});
    // (as a grid it is a compile error: tests/fail/interval_reversed.test.cpp)

    // Shared factors reduce first: 6/8 is 3/4, 10/12 is 5/6 → lcm(4, 6) = 12.
    constexpr grid b{0.75_q, "10/12"_q};
    static_assert(b.Notch == rational{1, 12});
    static_assert(derived_notch_is_coarsest<b>() && max_index_matches<b>());

    // Mixed signs, coprime denominators: lcm(7, 9) = 63.
    constexpr grid c{"-5/7"_q, "4/9"_q};
    static_assert(c.Notch == rational{1, 63});
    static_assert(c.step_count() == detail::grid_int{73}); // (4/9 + 5/7)·63 = 28 + 45
    static_assert(grid::validate<c>() && derived_notch_is_coarsest<c>() && max_index_matches<c>());

    // Both negative.
    constexpr grid d{-0.8125_q, -0.3_q};
    static_assert(d.Notch == rational{1, 80});
    static_assert(derived_notch_is_coarsest<d>() && max_index_matches<d>());

    // Integer and fraction: the integer contributes nothing finer.
    constexpr grid e{-3, "7/3"_q};
    static_assert(e.Notch == rational{1, 3});
    static_assert(e.step_count() == detail::grid_int{16});
    static_assert(derived_notch_is_coarsest<e>() && max_index_matches<e>());

    // One denominator divides the other: lcm(4, 12) = 12.
    constexpr grid f{0.25_q, "11/12"_q};
    static_assert(f.Notch == rational{1, 12});
    static_assert(derived_notch_is_coarsest<f>() && max_index_matches<f>());

    // A whole number written as a fraction stays an integer grid.
    constexpr grid g{2_q, 5_q};
    static_assert(g.Notch == 1);
    static_assert(g.Lower == 2 && g.Upper == 5);

    // Equal limits: a point; the two-limit form still derives a valid notch.
    constexpr grid h{0.3_q, 0.3_q};
    static_assert(h.Notch == rational{1, 10});
    static_assert(grid::validate<h>() && h.step_count() == detail::grid_int{0});

    // Large coprime denominators that still fit: lcm(1009, 1013) = 1022117.
    constexpr grid i{"1/1013"_q, "1/1009"_q};
    static_assert(i.Notch == rational{1, 1022117});
    static_assert(i.step_count() == detail::grid_int{4}); // 1013 − 1009
    static_assert(grid::validate<i>() && derived_notch_is_coarsest<i>() && max_index_matches<i>());

    // num on derived fractional grids: storage, exact values, assignment.
    using eightieths = id<"[3/10..13/16]">;
    static_assert(std::is_same_v<eightieths::raw_type, std::uint8_t>);
    EXPECT_EQ(rational{eightieths{0.5}}, (rational{1, 2})); // 40/80
    EXPECT_EQ((rational{eightieths{0.8125_q}}), (rational{13, 16}));
    EXPECT_EQ(eightieths::try_make(rational{"1/3"_q}).error(), error::rounding_error); // 1/3 is not k/80

    using signed_63 = id<"[-5/7..4/9] round_half_away">;
    EXPECT_EQ((rational{signed_63{"-5/7"_q}}), (rational{-5, 7}));
    EXPECT_EQ(rational{signed_63{0.0}}, rational{0});
    EXPECT_EQ((rational{signed_63{0.25_q}}), (rational{16, 63})); // 1/4 = 15.75/63 → nearest 16/63
}

// bounds: an open limit is a spelling, moved in by one notch; the grid is
// stored closed, so both spellings are the same type.
static_assert(grid{0, 10, bounds::closed} == grid{0, 10});
static_assert(std::is_same_v<id<"[0..360)">, id<"[0..359]">>);
static_assert(std::is_same_v<id<"[0..64) 1/16">, id<"[0..63.9375] 1/16">>);
static_assert(grid{0, 10, bounds::open} == grid{1, 9});
static_assert(grid{0.5, 10, bounds::half_open} == grid{{0.5, 9.5}, 0.5}); // derived notch 1/2
static_assert(grid{-8, -2, 2, bounds::open} == grid{{-6, -4}, 2});
static_assert(grid{{0.5, 10.5}, 1, bounds::half_open} == grid{{0.5, 9.5}, 1}); // unanchored lattice
static_assert(grid{0, 2, bounds::open} == grid{{1, 1}, 1});                    // one point left

TEST(GridTest, half_open_wrap_has_the_written_period) {
    id<"[0..360) wrap"> deg{0};
    deg = 370;
    EXPECT_EQ(deg, 10);
    deg = 360;
    EXPECT_EQ(deg, 0);
    id<"[0..64) 1/16 wrap"> x{0};
    x = 66;
    EXPECT_EQ(x, 2);
}

//---------------------------------------------------------------------------
// Denominator bounds — a continuous grid that an exact op produces knows how
// large its values' denominators can get.
//---------------------------------------------------------------------------
namespace {
constexpr grid hundred{0, 100}, one_to_seven{1, 7};
constexpr grid thousandths{interval{0, 1}, max_denominator{1000}};
constexpr grid unbounded{{0, 10}, 0};
} // namespace

TEST(GridTest, quotients_and_their_results_bound_denominators) {
    // x/y = p·b/(a·r): den ≤ den_bound(x)·num_bound(y) = 1·7
    constexpr grid q = *(hundred / one_to_seven);
    static_assert(q.Notch == 0 && q.MaxDenominator == 7);
    static_assert((q + grid{32}).MaxDenominator == 7);             // a point adds den 1
    static_assert((q * q).MaxDenominator == 49);                   // products multiply
    static_assert((q - q).MaxDenominator == 49);                   // sums too
    static_assert((-q).MaxDenominator == 7);                       // negation keeps it
    static_assert((*(hundred / grid{-7, 7})).MaxDenominator == 7); // a divisor spanning 0 too
    static_assert((q + unbounded).MaxDenominator == 0);            // unbounded stays unbounded
    static_assert((*(hundred / grid{{1, 10}, 0})).MaxDenominator == 0);
    // an unbounded divisor reaching 0 comes arbitrarily close to it: no bounded quotient
    static_assert((hundred / unbounded).error() == error::overflow);
    // hull: the larger bound; a lattice bounds by its value unit's denominator
    static_assert(hull(thousandths, grid{{0, 2}, rational{1, 4}}).MaxDenominator == 1000);
    static_assert(hull(thousandths, unbounded).MaxDenominator == 0);
    // a quotient that is a point, or lands on a lattice, carries no bound
    static_assert((*(grid{3} / grid{4})).MaxDenominator == 0);
    static_assert((*(hundred / grid{4})).MaxDenominator == 0);
    static_assert(grid::validate<q>());
}

TEST(GridTest, max_denominator_spelling_and_representable) {
    static_assert(thousandths.MaxDenominator == 1000 && thousandths.Notch == 0);
    static_assert(thousandths.representable(rational{1, 1000}));
    static_assert(!thousandths.representable(rational{1, 1001}));
    static_assert(unbounded.representable(rational{1, 1001}));
    static_assert(thousandths != grid{{0, 1}, 0}); // a bound is part of the type
    static_assert(den_bound(thousandths) == grid_int{1000});
    static_assert(den_bound(grid{{0.5_r, 10.5_r}, 1}) == grid_int{2});
    static_assert(num_bound(thousandths) == grid_int{1000});
}

TEST(GridTest, bounds_past_their_storage_are_dropped) {
    constexpr grid billionths{interval{0, 1}, max_denominator{1'000'000'000}};
    constexpr grid b2 = billionths * billionths;
    static_assert(b2.MaxDenominator == 1'000'000'000'000'000'000);
    // Kept until num + den need more than detail::max_fraction_bits
    constexpr grid b4 = b2 * b2, b8 = b4 * b4, b16 = b8 * b8, b32 = b16 * b16;
    static_assert(b16.MaxDenominator != 0 && b32.MaxDenominator == 0); // 10^144 kept, 10^288 dropped
}

TEST(GridTest, bounded_storage_holds_every_value) {
    // Within the 64-bit rational a bounded grid stores a rational, as before.
    static_assert(std::same_as<raw_for_t<thousandths>, rational>);
    static_assert(std::same_as<raw_for_t<*(hundred / one_to_seven)>, rational>);
    // Past it, a fraction sized from the bounds — here 10^36 needs 120 bits.
    constexpr grid billionths{interval{0, 1}, max_denominator{1'000'000'000}};
    constexpr grid b2 = billionths * billionths, b4 = b2 * b2;
    static_assert(std::same_as<raw_for_t<b4>, wide_rational<2>>);
}
} // namespace grid_tests

// grid construction (the rejected grids are compile errors: tests/fail)
namespace grid_construction_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

TEST(GridConstructionTest, well_formed_grids) {
    static_assert(grid{interval{0, 100}, 1_r}.interval() == interval{0, 100} && grid{interval{0, 100}, 1_r}.Notch == 1);
    static_assert(grid{interval{0, 0}, 0_r}.Notch == 0); // a point
    static_assert(grid{interval{0, 1}, max_denominator{1000}}.Notch == 0 &&
                  grid{interval{0, 1}, max_denominator{1000}}.MaxDenominator == 1000);
    static_assert(grid::validate<grid{interval{0, 255}, 0x1p-8_r}>()); // Q8.8
}

// A Lower off the notch's multiples is fine: the lattice is 1, 3, …, 11.
TEST(GridConstructionTest, an_unanchored_lattice) {
    constexpr grid g{interval{1, 11}, 2_r};
    static_assert(grid::validate<g>() && !g.anchored());
    static_assert(g.step_count() == detail::grid_int{5});
}

// An open limit moves in by one notch.
TEST(GridConstructionTest, bounds_move_open_limits_in) {
    static_assert(grid{interval{0, 360}, 1_r, bounds::half_open} == grid{0, 359});
    static_assert(grid{interval{0, 10}, 1_r, bounds::open} == grid{1, 9});
    static_assert(grid{interval{0, 10}, 1_r, bounds::closed} == grid{0, 10});
}
} // namespace grid_construction_tests

// interval
namespace interval_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// interval structured binding
TEST(IntervalTest, interval_structured_binding) {

    interval iv{-3, 5};
    auto [lo, hi] = iv;
    ASSERT_EQ(lo, -3);
    ASSERT_EQ(hi, 5);

    // Mutating through structured binding writes back to source.
    auto& [mlo, mhi] = iv;
    mlo              = -7;
    ASSERT_EQ(iv.Lower, -7);
}

// interval construction and predicates
TEST(IntervalTest, interval_construction_and_predicates) {
    {
        SCOPED_TRACE("point interval");
        constexpr interval p{(3_r / 4), (3_r / 4)};
        static_assert(p.Lower == p.Upper);
        static_assert(includes(p, (3_r / 4)));
        static_assert(!(includes(p, 0)));
    }

    {
        SCOPED_TRACE("includes / excludes / overlaps");
        constexpr interval a{0, 10};
        constexpr interval b{5, 15};
        constexpr interval c{20, 30};

        static_assert(includes(a, 5));
        static_assert(includes(a, 0));
        static_assert(includes(a, 10));
        static_assert(!(includes(a, 11)));

        static_assert(overlaps(a, b));
        static_assert(!(excludes(a, b)));
        static_assert(excludes(a, c));
        static_assert(!(overlaps(a, c)));
    }

    {
        SCOPED_TRACE("includes whole sub-interval");
        constexpr interval outer{0, 100};
        constexpr interval inner{10, 90};
        static_assert(includes(outer, inner));
        static_assert(!(includes(inner, outer)));
    }
}

// interval arithmetic via lift
TEST(IntervalTest, interval_arithmetic_via_lift) {
    constexpr interval a{0, 10};
    constexpr interval b{2, 5};

    {
        SCOPED_TRACE("addition");
        constexpr auto r = a + b;
        static_assert(r.Lower == 2);
        static_assert(r.Upper == 15);
    }

    {
        SCOPED_TRACE("subtraction propagates via -rhs");
        constexpr auto r = a - b;
        static_assert(r.Lower == -5);
        static_assert(r.Upper == 8);
    }

    {
        SCOPED_TRACE("multiplication takes the bounding box");
        constexpr interval x{-2, 3};
        constexpr interval y{-4, 5};
        constexpr auto     r = x * y;
        static_assert(r.Lower == -12); // -2 * 6 ... actually min(-2*-4, -2*5, 3*-4, 3*5) = min(8,-10,-12,15) = -12
        static_assert(r.Upper == 15);
    }

    {
        SCOPED_TRACE("division excludes zero in divisor");
        constexpr interval c{-1, 1}; // contains 0
        constexpr auto     r = a / c;
        static_assert(!(r.has_value()));
    }

    {
        SCOPED_TRACE("division by positive interval");
        constexpr interval pos{2, 5}; // strictly positive
        constexpr auto     r = a / pos;
        static_assert(r.has_value());
    }
}

// interval ordering
TEST(IntervalTest, interval_ordering) {
    constexpr interval a{0, 10};
    constexpr interval b{20, 30};
    constexpr interval c{5, 15};
    constexpr interval d{0, 10};

    static_assert(a < b);
    static_assert(b > a);
    static_assert(a == d);
    // Overlapping but non-equal → unordered
    static_assert((a <=> c) == std::partial_ordering::unordered);
}

// interval: a rational notch divides it evenly
TEST(IntervalTest, interval_rational_notch) {
    constexpr interval a{0, 10};
    static_assert(a.divides_evenly(1_r));
    static_assert(a.divides_evenly(0.5_r));
    static_assert(!(a.divides_evenly(3_r)));
}
} // namespace interval_tests

// literals
namespace literals_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// _r literal: integer forms
TEST(LiteralsTest, r_literal_integer_forms) {
    static_assert(5_r == rational{5});
    static_assert(1'000_r == rational{1000});
    static_assert(0xff_r == rational{255});
    static_assert(0xFF_r == rational{255});
    static_assert(0b1010_r == rational{10});
    static_assert(0b1'010_r == rational{10});
}

// _r literal: decimal forms
TEST(LiteralsTest, r_literal_decimal_forms) {
    static_assert(1.25_r == rational{5, 4});
    static_assert(.5_r == rational{1, 2});
    static_assert(0.1_r == rational{1, 10}); // exact, no double round-trip
    static_assert(0.01_r == rational{1, 100});
    static_assert(3.14_r == rational{157, 50});
}

// _r literal: decimal scientific (e)
TEST(LiteralsTest, r_literal_decimal_scientific_e) {
    static_assert(1.5e2_r == rational{150});
    static_assert(2.5e-1_r == rational{1, 4});
    static_assert(1e3_r == rational{1000});
    static_assert(1e-3_r == rational{1, 1000});
}

// _r literal: hex float / binary exponent (p)
TEST(LiteralsTest, r_literal_hex_float_binary_exponent_p) {
    static_assert(0x1p15_r == rational{32768});
    static_assert(0x1p-15_r == rational{1, 32768});
    static_assert(0x3p-4_r == rational{3, 16});
    static_assert(0x1.8p3_r == rational{12});
    static_assert(0x1.8p0_r == rational{3, 2});
    static_assert(0x1p-14_r == rational{1, 16384}); // Q14 notch
}

// _q literal: produces a point num
TEST(LiteralsTest, q_literal_produces_a_point_num) {
    constexpr auto five = 5_q;
    static_assert(lower_of<decltype(five)> == 5);
    static_assert(upper_of<decltype(five)> == 5);

    constexpr auto quarter = 0.25_q;
    static_assert(lower_of<decltype(quarter)> == rational{1, 4});
    static_assert(upper_of<decltype(quarter)> == rational{1, 4});

    constexpr auto q14_notch = 0x1p-14_q;
    static_assert(lower_of<decltype(q14_notch)> == rational{1, 16384});
}

// a_b / b_b ~= rational{a,b} - value-equivalent (expected-wrapped)
TEST(LiteralsTest, a_b_b_b_rational_a_b_value_equivalent_expected_wrapped) {
    // Point bounds: the divisor is a nonzero point and the quotient provably
    // fits, so `num / num` is a plain point num with grid {a/b, a/b}.
    constexpr auto three_quarters = 3_q / 4_q;
    static_assert(three_quarters == rational{3, 4});
    static_assert(!is_expected_v<decltype(three_quarters)>);

    using point_t = std::remove_cv_t<decltype(three_quarters)>;
    static_assert(lower_of<point_t> == rational{3, 4});
    static_assert(upper_of<point_t> == rational{3, 4});
}

// _r and _q agree
TEST(LiteralsTest, r_and_q_agree) {
    static_assert(1.25_q == 1.25_r);
    static_assert(0x1p-14_q == 0x1p-14_r);
    static_assert(1.5e2_q == 1.5e2_r);
}
} // namespace literals_tests

// Pinned defects: each case failed before its fix.
namespace pinned_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

#define WIDE_LONG_DOUBLE (LDBL_MANT_DIG > DBL_MANT_DIG)

// A bound of 2^63 or more: the range prefilter's step 1/MaxDenominator
// narrowed to int64 and did not compile.
TEST(GridTest, max_denominator_past_int64) {
    using B = id<key{grid{{0, 1}, max_denominator{rational{std::uint64_t{1} << 63}}}, round_toward_zero}>;
    B x{};
    x = 0.3;
    EXPECT_EQ(x, rational(0.3));
    x = 0x1p-70;
    EXPECT_EQ(x, 0);
    error ec{};
    x.on_error(ec) = 1.0 + 0x1p-52;
    EXPECT_EQ(ec, error::overflow);
}

// The _g literal multiplied in grid_int without a limit: a long literal
// wrapped; trailing zeros counted as digits.
TEST(GridTest, grid_literal_takes_long_exact_literals) {
    static_assert(1.50000000000000000000000000000000000000000000000000000000000000000000000000000000000000_g ==
                  rational{3, 2});
    static_assert(100000000000000000000000000000000000000000000000000000000000000000000000000000000000e-83_g ==
                  rational{1});
    static_assert(0e500_g == rational{0});
    static_assert(18446744073709551615_g == rational{~std::uint64_t{0}});
}

// The _r literal rejected 0x1p63 (which fits) and fine forms whose factors
// cancel; a decimal denominator past int64 was checked before reducing.
TEST(GridTest, rational_literal_cancels_before_the_limits) {
    static_assert(0x1p63_r == rational{std::uint64_t{1} << 63});
    static_assert(0x0.1p4_r == rational{1});
    static_assert(0x10p-66_r == rational{1, 1ll << 62});
    static_assert(0.5e-18_r == rational{1, 2'000'000'000'000'000'000ll});
}

// includes(interval, double) went through rational{d}: bits past 2^-62 were
// dropped and |d| ≥ 2^64 terminated.
TEST(GridTest, includes_a_double_exactly) {
    EXPECT_FALSE(includes(interval{0, 1}, -1e-300));
    EXPECT_FALSE(includes(interval{-1, 0}, 0x1p-80));
    EXPECT_TRUE(includes(interval{0, 1}, 0x1p-80));
    EXPECT_FALSE(includes(interval{0, 1}, 1e300));
    EXPECT_FALSE(includes(interval{0, 1}, std::numeric_limits<double>::quiet_NaN()));
    EXPECT_FALSE((grid{interval{0, 1}, 1}.representable(-1e-300)));
    EXPECT_FALSE((grid{interval{0, 1}, rational{1, 4}}.representable(0x1p-70)));
    EXPECT_TRUE((grid{interval{0, 1}, rational{1, 4}}.representable(0.75)));
}

// Literals with a leading zero but in floating or radix form stay decimal
// (010_q itself is refused: fail/octal_literal).
TEST(GridTest, literal_forms_with_a_leading_zero) {
    static_assert(0_q == 0);
    static_assert(01.5_r == rational{3, 2});
    static_assert(0x10_r == 16);
    static_assert(0.5_r == rational{1, 2});
}

// includes(interval, long double) and grid::representable(long double)
// dropped the bits past the double's.
TEST(GridTest, interval_and_grid_take_long_double_exactly) {
    using I64 = std::int64_t;
#if WIDE_LONG_DOUBLE
    constexpr grid G{{-100, 100}, per<4>};
    static_assert(!G.representable(1.0L + 0x1p-60L) && G.representable(1.0L));
    static_assert(!includes(interval{-100, 1}, 1.0L + 0x1p-60L) && !includes(interval{-1, 0}, 0x1p-70L));
    constexpr grid C{{-1, 2}, max_denominator{I64{1} << 62}};
    static_assert(!C.representable(1.0L + 0x1p-63L)); // finer than the bound
    static_assert(C.representable(1.0L + 0x1p-60L));
    EXPECT_FALSE(G.representable(test::at_run_time(1.0L + 0x1p-60L)));
    EXPECT_FALSE(includes(interval{-1, 0}, test::at_run_time(0x1p-70L)));
#endif
}

// A fine double on a grid whose v − Lower passes one limb: the
// lattice test formed that difference as a big grid number, which exists
// only at compile time (std::terminate from the noexcept representable).
TEST(GridTest, representable_fine_double_at_runtime) {
    constexpr grid G{{-100, 100}, per<4>};
    EXPECT_FALSE(G.representable(test::at_run_time(0x1.0000000000001p-10)));
    EXPECT_TRUE(G.representable(test::at_run_time(0.25)));
}

//---------------------------------------------------------------------------
// gcd(rational, rational) (rational.hpp)
//
// `gcd(rational, rational)` calls `std::lcm` on |Den|s without an
// overflow check and casts the result to int64 via static_cast. Large
// denominators silently wrap. The fix is to make `gcd` return
// `std::expected<rational, error>` and detect the overflow.
//
// Trigger: lcm(2^62, 3) = 3 * 2^62. That fits in uint64 (≈1.38e19) but
// exceeds int64_max (≈9.22e18). After the cast to int64 it goes negative,
// producing a bogus rational.
//---------------------------------------------------------------------------
TEST(GridTest, grid_plus_reports_gcd_lcm_overflow) {
    // Use grid arithmetic since gcd's return type changes — the error
    // surfaces at grid::operator+ which already returns expected<grid, error>.
    constexpr auto big   = rational{1u, std::int64_t{1} << 62};
    constexpr auto third = rational{1u, 3};

    constexpr grid g1{interval{0_r, 1_r}, big};
    constexpr grid g2{interval{0_r, 1_r}, third};

    // Big grid numbers: the notch gcd 1/(3·2^62) is exact.
    static_assert((g1 + g2).Notch ==
                  grid_number{detail::big_int{1}, detail::big_int{3} * detail::big_int{std::int64_t{1} << 62}});
}

} // namespace pinned_tests

// Every spelling of a grid number takes values past 64 bits: per<D>,
// _g and _q in every form ("N/D"_q too), the counters and unit_amplitude.
namespace big_spelling_tests {
using namespace q;
using namespace q::formats;
constexpr grid_number two_70 = 1180591620717411303424_g;

TEST(GridTest, spellings_past_64_bits) {
    // per<D>: a 64-bit rational where 1/D fits one, else a grid number.
    static_assert(std::is_same_v<decltype(per<4>), const detail::rational>);
    static_assert(per<two_70> == grid_number{1} / two_70 && per<1024_g> == detail::rational{1, 1024});
    static_assert(per<(1ull << 63)> == grid_number{1} / 9223372036854775808_g);
    static_assert(notch_of<id<key{grid{{0, 1}, per<two_70>}}>> == grid_number{1} / two_70);
    // "N/D"_q past 64 bits.
    static_assert(lower_of<decltype("1/1180591620717411303424"_q)> == grid_number{1} / two_70);
    static_assert(lower_of<decltype(0.5_q)> == grid_number{detail::rational{1, 2}});
    // _g in every form of the literal grammar, of any size.
    static_assert(0x1p100_g == 1267650600228229401496703205376_g && 0x1p-70_g == grid_number{1} / two_70);
    static_assert(0xffff'ffff'ffff'ffff'ffff_g == 1208925819614629174706175_g);
    static_assert(0b1'0000'0000_g == 256_g && 0x1.8p3_g == 12_g && 1.5e3_g == 1500_g);
    // _q past 64 bits, and the same types as before within them.
    static_assert(upper_of<decltype(18446744073709551616_q)> == 18446744073709551616_g);
    static_assert(lower_of<decltype(0x1p-70_q)> == grid_number{1} / two_70);
    static_assert(std::is_same_v<std::remove_cvref_t<decltype(1.25_q)>, std::remove_cvref_t<decltype(1.25_q)>>);
    // Counters and the amplitude grid past 64 bits.
    static_assert(upper_of<wrap_counter<two_70>> == two_70 && upper_of<clamp_counter<255>> == 255);
    static_assert(notch_of<math::unit_amplitude<two_70>> == grid_number{1} / two_70);
    wrap_counter<two_70> c{two_70};
    ++c;
    EXPECT_TRUE(c == 0);
}

// Zero is all zero bits, grid_number{0, 0, 0}, however it is spelled or reached, so a mangled name leaves it out;
// a value past 64 bits is marked by Num 1 and Den 0.
TEST(GridTest, zero_is_all_zero_bits) {
    constexpr auto zero_bits = [](const grid_number& g) { return g.Num == 0 && g.Den == 0; };
    static_assert(zero_bits(grid_number{}) && zero_bits(grid_number{0}) && zero_bits(grid_number{0.0}));
    static_assert(zero_bits(0_g) && zero_bits(grid_number{detail::rational{0, 5}}) && zero_bits(-grid_number{0}));
    static_assert(zero_bits(two_70 - two_70) && zero_bits(grid_number{3} - grid_number{3}));
    static_assert(zero_bits(abs(grid_number{0})) && zero_bits(lower_of<decltype(0_q)>));
    static_assert(zero_bits(grid{{0, 10}, 1}.MaxDenominator) && zero_bits(grid{{0, 10}, 1}.Lower));
    static_assert(std::is_same_v<id<"[0..10]">, id<"[0.0..10]">>);
    static_assert(std::is_same_v<id<key{grid{0, 10}}>, id<key{grid{0_g, 10}}>>);
    static_assert(std::is_same_v<id<key{grid{0, 10}}>, id<key{grid{0_q, 10}}>>);
    // Zero takes the 64-bit paths.
    static_assert(grid_number{0}.is_zero() && grid_number{0}.is_integer() && !grid_number{0}.negative());
    static_assert(grid_number{0}.fits_rational() && detail::rational(grid_number{0}) == 0);
    static_assert(grid_number{0} < grid_number{1} && grid_number{-1} < grid_number{0} && grid_number{0} == 0);
    static_assert(grid_number{0} < detail::rational{1, 3} && grid_number{0} > detail::rational{-1, 3});
    static_assert(grid_number{0}.big() == detail::big_rational{} && grid_number{0}.denominator() == detail::big_int{1});
    // Past 64 bits.
    constexpr grid_number tiny{grid_number{1} / two_70};
    static_assert(tiny.Num == 1 && tiny.Den == 0 && !tiny.fits_rational() && !tiny.is_zero() && tiny != 0);
    static_assert(grid_number{0} < tiny && -tiny < grid_number{0} && (-tiny).negative() && abs(-tiny) == tiny);
    // At run time.
    EXPECT_TRUE(includes(interval{0, 10}, test::at_run_time(0)));
    EXPECT_FALSE(includes(interval{1, 10}, test::at_run_time(0)));
    EXPECT_TRUE(grid_number{test::at_run_time(0)} == grid_number{0});
    EXPECT_TRUE(grid_number{test::at_run_time(0)} < grid_number{test::at_run_time(1)});
}
} // namespace big_spelling_tests
