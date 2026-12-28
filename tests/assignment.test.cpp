// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Stores into a num: from every source kind (integers, doubles,
// rationals, other nums), try_make, the casts and predicates, wrap
// arithmetic, rounding of negative values, and the compound assignments.

#include <q/id.hpp>
#include <q/id/casts.hpp>
#include <q/id/detail/numbers.hpp>
#include <q/id/detail/rational.hpp>
#include <q/id/formats.hpp>
#include <q/id/grid.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/math.hpp>

#include <gtest/gtest.h>

#include <cfloat>
#include <cmath>
#include <compare>
#include <cstdint>
#include <expected>
#include <limits>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_set>
#include <utility>

#include "support.hpp"

// num_assign
namespace num_assign_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// conversion between bounds with compatible grids
TEST(NumAssignTest, conversion_between_bounds_with_compatible_grids) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    f30t40 smaller{34};
    f20t50 bigger;

    bigger = smaller;
    ASSERT_EQ(bigger, 34);

    // notch 2 -> notch 1 is always compatible (every step lands on integer)
    bigger = 39;
}

// rounding requires opt-in / with(round_toward_zero) rounds (truncates toward zero on positive)
TEST(NumAssignTest, rounding_requires_opt_in__round_toward_zero_truncates_a_positive_value) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("with(round_toward_zero) rounds (truncates toward zero on positive)");
        error ec{}; // [20, 50] may miss [30, 40]: the store reports
        smaller.on_error(ec, round_toward_zero) = bigger;
        ASSERT_EQ(ec, error{});
        ASSERT_EQ(smaller, 38);
    }
}

// rounding requires opt-in / with(round_toward_zero) is the alias
TEST(NumAssignTest, rounding_requires_opt_in__a_value_on_the_grid_stores_exactly) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("with(round_toward_zero) is the alias");
        bigger = 30;
        error ec{};
        smaller.on_error(ec, round_toward_zero) = bigger;
        ASSERT_EQ(ec, error{});
        ASSERT_EQ(smaller, 30);
    }
}

// rounding requires opt-in / with(round_half_away) rounds half up to grid
TEST(NumAssignTest, rounding_requires_opt_in__round_half_away_rounds_a_tie_up) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("with(round_half_away) rounds half up to grid");
        using celsius = id<"[-40..60] 0.5 round_half_away">;
        celsius room  = 21.4;
        ASSERT_EQ(room, 21.5_r);

        celsius exact = 21.5;
        ASSERT_EQ(exact, 21.5_r);

        celsius truncated = 21.2;
        ASSERT_EQ(truncated, 21);

        using half = id<"[0..10] 0.5">;
        half h;
        h.with(round_half_away) = 3.3;
        ASSERT_EQ(h, 3.5_r);

        h.with(round_half_away) = 3.2;
        ASSERT_EQ(h, 3);
    }
}

// rounding requires opt-in / type-level round_toward_zero
TEST(NumAssignTest, rounding_requires_opt_in__type_level_round_toward_zero) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("type-level round_toward_zero");
        using n2_round = id<"[0..10] 2 round_toward_zero">;
        using n1       = id<"[0..10] 1">;
        n2_round c;
        c = n1{3};
        ASSERT_EQ(c, 2);
    }
}

// rounding requires opt-in / type-level round_half_away
TEST(NumAssignTest, rounding_requires_opt_in__type_level_round_half_away) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("type-level round_half_away");
        // Same cross-grid, off-notch assignment as `type-level round_toward_zero`, but the
        // coarse grid rounds to the nearest slot instead of truncating toward zero
        // (the `num * num` finer→coarser case). Grid points are 0,4,8,12,16,20.
        using n4_round = id<"[0..20] 4 round_half_away">;
        using n1       = id<"[0..20] 1">;
        n4_round c;

        c = n1{3};
        ASSERT_EQ(c, 4); // nearer 4 than 0 (round_toward_zero would give 0)
        c = n1{5};
        ASSERT_EQ(c, 4); // nearer 4 than 8
        c = n1{1};
        ASSERT_EQ(c, 0); // nearer 0 than 4

        // Exact ties round up (half away from zero), per `round_half_away`.
        c = n1{2};
        ASSERT_EQ(c, 4); // 0|4 tie → 4
        c = n1{6};
        ASSERT_EQ(c, 8); // 4|8 tie → 8

        c = n1{8};
        ASSERT_EQ(c, 8); // already on a notch
    }
}

// rounding requires opt-in / compatible notches require no opt-in
TEST(NumAssignTest, rounding_requires_opt_in__compatible_notches_require_no_opt_in) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("compatible notches require no opt-in");
        using n1 = id<"[0..10] 1">;
        using n2 = id<"[0..10] 2">;
        n1 a;
        a = n2{6};
        ASSERT_EQ(a, 6);
    }
}

// rounding requires opt-in / wide compatible interval needs no opt-in
TEST(NumAssignTest, rounding_requires_opt_in__wide_compatible_interval_needs_no_opt_in) {
    using f30t40 = id<"[30..40] 2">;
    using f20t50 = id<"[20..50] 1">;
    [[maybe_unused]] f20t50 bigger{39};
    [[maybe_unused]] f30t40 smaller;

    {
        SCOPED_TRACE("a wider compatible interval stores through a channel");
        using n2   = id<"[0..10] 2">;
        using wide = id<"[0..20] 2">;
        static_assert(!test::can_store<n2, wide>);
        n2 b;
        b = test::store<n2>(wide{6});
        ASSERT_EQ(b, 6);
    }
}

// with(clamp) / with(wrap) per-operation
TEST(NumAssignTest, with_clamp_with_wrap_per_operation) {
    using u100 = id<"[0..100]">;
    u100 x{50};

    x.with(clamp) = 150;
    ASSERT_EQ(x, 100);

    x.with(wrap) = 103;
    ASSERT_EQ(x, 2);
}

// clamp during num_like assignment
TEST(NumAssignTest, clamp_during_num_assignment) {
    using wide   = id<"[0..200]">;
    using narrow = id<"[0..100] clamp">;
    wide   w{150};
    narrow n{0};
    n = w;
    ASSERT_EQ(n, 100);
}

// unsafe relaxes domain and round checks
TEST(NumAssignTest, unsafe_relaxes_domain_and_round_checks) {
    // Notch-incompatible assignment compiles under unsafe.
    using src = id<"[0..100] 2 unsafe">;
    using dst = id<"[0..100] 1 unsafe">;
    src s{50};
    dst d{0};
    d = s;
    ASSERT_EQ(d, 50);

    // Native int division path engages
    using u100u = id<"[0..100] unsafe">;
    u100u a{51}, b{8};
    auto  q = div(a, b, unsafe);
    static_assert(!(std::is_same_v<typename decltype(q)::value_type::raw_type, rational>));
    ASSERT_EQ(*q, 6);

    // Under unsafe the div-by-zero check is skipped entirely:
    // binary `a / 0` is undefined behavior, consistent with the compound
    // `/= zero-num` no-op below. UB is not testable at runtime, so no assertion.

    // Compound /= by a zero num: unsafe skips the zero check -> silent no-op.
    u100u y{50};
    y /= u100u{0};
    ASSERT_EQ(y, 50);

    // Out-of-range silent overwrite (no domain check)
    ASSERT_NO_THROW((void)(([&] {
        u100u x{50};
        x = 200;
        (void)x;
    }())));
}

// disjoint-interval assignment is allowed under wrap/clamp
TEST(NumAssignTest, disjoint_interval_assignment_is_allowed_under_wrap_clamp) {
    // A num whose interval is wholly outside the target is rejected for strict
    // policies but allowed under wrap/clamp (they bring any value into range —
    // matching the integral-RHS path, whose unbounded interval always overlaps).
    using src = id<"[25..34]">;
    static_assert(num_assignable<id<"[0..9] wrap">, src>);
    static_assert(num_assignable<id<"[0..9] clamp">, src>);
    static_assert(!(num_assignable<id<"[0..9]">, src>)); // checked: rejected

    id<"[0..9] wrap"> w{0};
    w = src{27};
    ASSERT_EQ(w, 7); // 27 mod 10
    id<"[0..9] clamp"> c{0};
    c = src{27};
    ASSERT_EQ(c, 9); // clamped to upper
}

// Every num is trivially copyable and destructible; its default ctor
// stores the default value (0, else Lower), so none is trivially
// default-constructible.
TEST(NumAssignTest, trivial_copy_guarantees) {
    static_assert(std::is_trivially_copyable_v<id<"[0..0] unsafe">>);
    static_assert(std::is_trivially_copyable_v<id<"[0..100]">>);
    static_assert(std::is_trivially_copyable_v<id<key{grid{{0, 10}, rational{1u, 2}}, unsafe}>>);
    static_assert(std::is_trivially_copyable_v<id<"[-10..10] <1000> unsafe">>);
    static_assert(std::is_trivially_destructible_v<id<"[0..100]">>);
    static_assert(!std::is_trivially_default_constructible_v<id<"[0..100]">>);
    static_assert(!std::is_trivially_default_constructible_v<id<"[0..100] unsafe">>);
}

// type-alias smoke checks
TEST(NumAssignTest, type_alias_smoke_checks) {
    using test0_t = id<"[1..3] 1">;
    using test4_t = id<key{grid{{0u, std::numeric_limits<std::uint64_t>::max()}, 1}}>;
    using test5_t = id<"[1]">;
    static_assert(std::is_same_v<test0_t::raw_type, std::uint8_t>);
    static_assert(std::is_same_v<test4_t::raw_type, std::uint64_t>);
    static_assert(std::is_same_v<test5_t::raw_type, detail::point_slot>); // a point stores nothing
}

// integer rhs into non-integer-interval num
TEST(NumAssignTest, integer_rhs_into_non_integer_interval_num) {
    // Lower/Upper are non-integer: integer-interval fast path is skipped,
    // exercising the rational-aware out-of-range branch in handle_out_of_range.
    using halfgrid = id<"[0.5..5.5] 0.5 clamp">;

    halfgrid over{100}; // out of range, clamps to 5.5
    ASSERT_EQ(over, 5.5_r);

    halfgrid under{-100}; // clamps to 0.5
    ASSERT_EQ(under, 0.5_r);

    halfgrid in{3}; // 3 lands on a notch (3.0 = 6 notches)
    ASSERT_EQ(in, 3);
}

// checked policy reports a float out of range
TEST(NumAssignTest, checked_policy_reports_a_float_out_of_range) {
    using c10 = id<"[0..10]">;
    ASSERT_EQ(test::store_error<c10>(test::at_run_time(100.0)), error::overflow);
    ASSERT_EQ(test::store_error<c10>(test::at_run_time(-1.0)), error::overflow);

    // rational rhs takes the same path
    ASSERT_EQ(test::store_error<c10>(test::at_run_time(20_r)), error::overflow);
}

// checked policy reports a rounding error
TEST(NumAssignTest, checked_policy_reports_a_rounding_error) {
    using coarse = id<"[0..10] 2">;
    coarse c;

    // 3.0 doesn't land on notch 2 — checks_rounding fires
    error ec{};
    c.on_error(ec) = test::at_run_time(3.0);
    ASSERT_EQ(ec, error::rounding_error);

    // value on the notch is fine
    ec             = error{};
    c.on_error(ec) = test::at_run_time(4.0);
    ASSERT_EQ(ec, error{});
    ASSERT_EQ(c, 4);
}

// round_toward_zero truncates an off-notch double at run time
TEST(NumAssignTest, round_toward_zero_truncates_an_off_notch_double) {
    using coarse = id<"[0..10] 2 round_toward_zero">;
    coarse c;
    c = 3.0;
    ASSERT_EQ(c, 2); // truncates toward zero

    c = 7.99;
    ASSERT_EQ(c, 6);
}

// checked num-to-num out-of-range throws
TEST(NumAssignTest, checked_num_to_num_out_of_range_throws) {
    using src = id<"[0..100]">;
    using dst = id<"[0..50]">;
    src s{75};
    static_assert(!std::is_constructible_v<dst, src>); // may not fit: a channel
    ASSERT_EQ(test::store_error<dst>(s), error::overflow);
}

// non-integer-mapping num-to-num clamp / range_fail
TEST(NumAssignTest, non_integer_mapping_num_to_num_clamp_domain_fail) {
    // Source has notch 1 to a destination with notch 1/3 — Factor=3, integer.
    // To force the non-integer-mapping path we use a fractional-notch source
    // with a destination that doesn't cleanly align: notch 1/2 -> notch 1/3.
    using src = id<key{grid{{0, 5}, rational{1u, 2}}, round_toward_zero}>;
    using dst = id<key{grid{{0, 5}, rational{1u, 3}}, round_toward_zero | clamp}>;

    src s{4}; // value 4 -> dst aligns
    dst d{s};
    ASSERT_EQ(d, 4);

    // src[0,5] dst[0,4] — value 5 in src is out of dst, exercises clamp path
    using dst2 = id<key{grid{{0, 4}, rational{1u, 3}}, round_toward_zero | clamp}>;
    src  s2{5};
    dst2 d2{s2};
    ASSERT_EQ(d2, 4);
}

// wrap on fractional / notch grids (num_like rhs)
TEST(NumAssignTest, wrap_on_fractional_notch_grids_num_rhs) {
    using namespace q;
    using namespace q::formats;
    // {0,1} notch 1/4 — integer interval but fractional notch. Wrap period is
    // (Upper - Lower) + Notch = 1.25; slots {0, .25, .5, .75, 1.0}.
    using dst = id<"[0..1] 1/4 wrap|round_half_away">;
    using src = id<"[-2..2] 1/4 round_half_away">;

    ASSERT_EQ((rational{dst{src{rational{5, 4}}}}), rational{0});       // 1.25 -> 0
    ASSERT_EQ((rational{dst{src{rational{6, 4}}}}), (rational{1, 4}));  // 1.50 -> 0.25
    ASSERT_EQ((rational{dst{src{rational{7, 4}}}}), (rational{1, 2}));  // 1.75 -> 0.50
    ASSERT_EQ((rational{dst{src{rational{-1, 4}}}}), rational{1});      // -0.25 -> 1.0
    ASSERT_EQ((rational{dst{src{rational{-2, 4}}}}), (rational{3, 4})); // -0.50 -> 0.75

    // Non-integer interval, notch 1/2: {1/2, 5/2} period = 2 + 1/2 = 2.5.
    using dst2 = id<"[1/2..5/2] 1/2 wrap|round_half_away">;
    using src2 = id<"[-4..4] 1/2 round_half_away">;
    ASSERT_EQ(rational{dst2{src2{rational{3}}}}, (rational{1, 2})); // 3.0 -> 0.5

    // Unit-integer grid still uses the fast path and wraps as before.
    using deg  = id<"[0..359] wrap">;
    using wide = id<"[-720..720]">;
    ASSERT_EQ(deg{wide{370}}, 10);
    ASSERT_EQ(deg{wide{-10}}, 350);
}

// A continuous source (an exact quotient) between the target's notches is a
// rounding_error under checked, and rounds under a rounding policy.
TEST(NumAssignTest, continuous_source_off_the_lattice_is_checked) {
    using any        = id<"[0..100]">;
    using strict     = id<"[-1..1] 1/1000">;
    using near       = id<"[-1..1] 1/1000 round_half_away">;
    const auto third = (any{1} / any{3}).value();
    EXPECT_EQ(test::store_error<strict>(third), error::rounding_error);
    strict s{0};
    error  ec{};
    s.on_error(ec) = third;
    EXPECT_EQ(ec, error::rounding_error);
    EXPECT_EQ(test::store<near>(third), (rational{333, 1000}));
    const auto half = (any{1} / any{2}).value();
    s               = test::store<strict>(half); // on the lattice: exact
    EXPECT_EQ(s, (rational{1, 2}));
}

// Mixed-sign integer sources and scalars compare by value: a uint64_t past
// INT64_MAX is not −1, and a negative num is below every unsigned.
TEST(NumAssignTest, mixed_sign_integers_compare_by_value) {
    constexpr std::uint64_t big        = std::numeric_limits<std::uint64_t>::max();
    constexpr std::uint64_t past_int64 = std::uint64_t{1} << 63;
    using neg                          = id<"[-10..10]">;
    EXPECT_EQ(test::store_error<neg>(big), error::overflow);
    EXPECT_EQ(test::store_error<neg>(past_int64), error::overflow);
    id<"[-10..10] clamp"> c{std::uint64_t{3}};
    c = big;
    EXPECT_EQ(c, 10);
    c = past_int64;
    EXPECT_EQ(c, 10);
    c = 4u;
    EXPECT_EQ(c, 4);

    const neg m{-1};
    EXPECT_NE(m, big);
    EXPECT_NE(m, 0xFFFFFFFFu);
    EXPECT_TRUE(m < 0u);
    EXPECT_TRUE(m < big);
    EXPECT_EQ(m <=> past_int64, std::strong_ordering::less);
    EXPECT_EQ(neg{7} <=> std::uint64_t{7}, std::strong_ordering::equal);
    EXPECT_EQ(neg{7} <=> 6u, std::strong_ordering::greater);
    EXPECT_EQ(neg{7}, std::uint64_t{7});
    EXPECT_EQ(neg{1}, 1);
    EXPECT_EQ(neg{0}, 0);
    static_assert(neg{-1} != big && neg{-1} < past_int64);
}
} // namespace num_assign_tests

// Fallible construction is `B::try_make(value)` → std::expected<B, error>: a
// value the policy cannot bring into the grid is an error value, not a throw.
// (The former `id(value, error&)` constructor is gone; assigning with an error
// code stays `b.on_error(ec) = value`.)
namespace try_make_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// out of range → overflow
TEST(TryMakeTest, out_of_range_is_overflow) {
    auto r = id<"[0..100]">::try_make(150);
    ASSERT_FALSE(r.has_value());
    EXPECT_EQ(r.error(), error::overflow);
}

// in range → the value
TEST(TryMakeTest, in_range_yields_the_value) {
    auto r = id<"[0..100]">::try_make(42);
    ASSERT_TRUE(r.has_value());
    EXPECT_TRUE(static_cast<rational>(*r) == 42);
}

// clamp / wrap bring the value in: no error
TEST(TryMakeTest, clamp_and_wrap_are_not_errors) {
    auto c = id<"[0..100] clamp">::try_make(150);
    ASSERT_TRUE(c.has_value());
    EXPECT_TRUE(static_cast<rational>(*c) == 100);
    auto w = id<"[0..9] wrap">::try_make(13);
    ASSERT_TRUE(w.has_value());
    EXPECT_TRUE(static_cast<rational>(*w) == 3); // 13 mod 10
}

// try_make reports what on_error(ec) assignment reports on the same input
TEST(TryMakeTest, matches_per_op_policy_ec_on_the_same_input) {
    error            ec_op{};
    id<"[0..100]"> via_op{0};
    via_op.on_error(ec_op) = 200;
    using pct              = id<"[0..100]">;
    EXPECT_EQ(pct::try_make(200).error(), ec_op);
}

// a double source goes through the same store as the constructors
TEST(TryMakeTest, double_source_reports_like_the_constructor) {
    using F = id<"[0..1] 1/4 round_half_away">;
    EXPECT_EQ(F::try_make(1.2).error(), error::overflow); // rounds to 1.25: outside
    ASSERT_TRUE(F::try_make(1.1).has_value());            // rounds to 1.0
    EXPECT_EQ(rational{*F::try_make(1.1)}, rational{1});
}

// error values work in constant evaluation (error-code mode records, no abort)
TEST(TryMakeTest, errors_are_values_at_compile_time) {
    using pct = id<"[0..100]">;
    static_assert(pct::try_make(150).error() == error::overflow);
    static_assert(id<"[0..10] 2">::try_make(3).error() == error::rounding_error);
    static_assert(pct::try_make(42).has_value());
}
} // namespace try_make_tests

// casts
namespace casts_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// numeric_limits handles signed and wrapping bounds
TEST(CastsTest, numeric_limits_handles_signed_and_wrapping_bounds) {
    using temp = id<"[-40..60]">;
    static_assert(std::numeric_limits<temp>::is_signed);
    static_assert(std::numeric_limits<temp>::lowest() == temp{-40});

    using ang = id<"[0..359] wrap">;
    static_assert(std::numeric_limits<ang>::is_modulo);
}

//---------------------------------------------------------------------------
// std::hash<num>
//---------------------------------------------------------------------------
// hash specialization works with unordered_set
TEST(CastsTest, hash_specialization_works_with_unordered_set) {
    using idx = id<"[0..9]">;
    std::unordered_set<idx> s;
    s.insert(idx{3});
    s.insert(idx{7});
    s.insert(idx{3});

    ASSERT_EQ(s.size(), 2);
    ASSERT_TRUE(s.contains(idx{3}));
    ASSERT_FALSE(s.contains(idx{5}));
}

//---------------------------------------------------------------------------
// predicates
//---------------------------------------------------------------------------
// conversion_overflows
TEST(CastsTest, conversion_overflows) {
    using pct = id<"[0..100]">;

    static_assert(!(conversion_overflows<pct>(50)));
    static_assert(conversion_overflows<pct>(150));
    static_assert(conversion_overflows<pct>(-1));
    static_assert(!(conversion_overflows<pct>(0)));
    static_assert(!(conversion_overflows<pct>(100)));
}

// conversion_rounds detects non-notch values
TEST(CastsTest, conversion_rounds_detects_non_notch_values) {
    using coarse = id<"[0..10] 2">; // notch 2

    static_assert(!(conversion_rounds<coarse>(0)));
    static_assert(!(conversion_rounds<coarse>(4)));
    static_assert(conversion_rounds<coarse>(3));     // doesn't land on 2-notch
    static_assert(!(conversion_rounds<coarse>(11))); // out of range, not truncation
}

//---------------------------------------------------------------------------
// the clamp constructor / exact_cast / the unsafe constructor
//---------------------------------------------------------------------------
// the clamp constructor clamps to boundary
TEST(CastsTest, clamp_cast_clamps_to_boundary) {
    using pct = id<"[0..100]">;

    ASSERT_TRUE((pct{150, clamp} == pct{100}));
    ASSERT_TRUE((pct{-5, clamp} == pct{0}));
    ASSERT_TRUE((pct{42, clamp} == pct{42}));
}

// exact_cast reports a value out of range (an expected: an int may not fit)
TEST(CastsTest, exact_cast_reports_out_of_range) {
    using pct = id<"[0..100]">;

    static_assert(*exact_cast<pct>(42) == pct{42});
    ASSERT_EQ(exact_cast<pct>(test::at_run_time(150)).error(), error::overflow);
    ASSERT_EQ(exact_cast<pct>(test::at_run_time(-1)).error(), error::overflow);
    static_assert(std::is_same_v<decltype(exact_cast<pct>(id<"[0..50]">{})), pct>); // proven: plain
}

// exact_cast reports a value off the notch
TEST(CastsTest, exact_cast_reports_truncation) {
    using coarse = id<"[0..10] 2">;

    static_assert(*exact_cast<coarse>(4) == coarse{4});
    ASSERT_EQ(exact_cast<coarse>(test::at_run_time(3)).error(), error::rounding_error);
}

// the unsafe constructor bypasses runtime checks
TEST(CastsTest, unexact_cast_bypasses_runtime_checks) {
    using pct = id<"[0..100]">;

    // In-range value: same result as exact_cast.
    static_assert(pct{42, unsafe} == pct{42});
    static_assert(pct{0, unsafe} == pct{0});
}

//---------------------------------------------------------------------------
// rounding modes (with(round_floor) / with(round_ceil) / with(round_half_even))
//---------------------------------------------------------------------------
// Rounding modes apply when rhs is fractional (float, double, rational).
// Integer rhs takes the truncation fast path which is *intentionally*
// rounding-policy-agnostic — see assignment.hpp:store(integral).
// with(round_floor) rounds toward -inf for double rhs
TEST(CastsTest, policy_round_floor_rounds_a_double_down) {
    using coarse = id<"[0..10] 2">;
    coarse c{0};

    c.with(round_floor) = 3.0;
    ASSERT_EQ(c, 2);

    c.with(round_floor) = 4.0;
    ASSERT_EQ(c, 4);

    c.with(round_floor) = 5.0;
    ASSERT_EQ(c, 4);
}

// with(round_ceil) rounds toward +inf for double rhs
TEST(CastsTest, policy_round_ceil_rounds_a_double_up) {
    using coarse = id<"[0..10] 2">;
    coarse c{0};

    c.with(round_ceil) = 3.0;
    ASSERT_EQ(c, 4);

    c.with(round_ceil) = 4.0;
    ASSERT_EQ(c, 4);

    c.with(round_ceil) = 5.0;
    ASSERT_EQ(c, 6);
}

// with(round_half_even) applies banker's rounding
TEST(CastsTest, policy_round_half_even_rounds_a_tie_to_even) {
    using coarse = id<"[0..10] 2">;
    coarse c{0};

    // 1.0 is the half-way point between notch 0 and notch 2 → even wins (0).
    c.with(round_half_even) = 1.0;
    ASSERT_EQ(c, 0);

    // 3.0 is half-way between 2 and 4 → even wins (4).
    c.with(round_half_even) = 3.0;
    ASSERT_EQ(c, 4);

    // 5.0 is halfway between 4 and 6 → even wins (4).
    c.with(round_half_even) = 5.0;
    ASSERT_EQ(c, 4);

    // 7.0 is halfway between 6 and 8 → even wins (8).
    c.with(round_half_even) = 7.0;
    ASSERT_EQ(c, 8);
}

//---------------------------------------------------------------------------
// the clamp constructor with a rounding mode
//---------------------------------------------------------------------------
// the clamp constructor with a rounding mode compose clamp + round
TEST(CastsTest, clamp_cast_with_rounding_compose_clamp_plus_round) {
    using coarse = id<"[0..10] 2">;

    // In-range, off-notch: round per mode.
    ASSERT_TRUE((coarse{3.0, clamp | round_floor} == coarse{2}));
    ASSERT_TRUE((coarse{3.0, clamp | round_ceil} == coarse{4}));
    ASSERT_TRUE((coarse{3.0, clamp | round_half_away} == coarse{4}));

    // Out-of-range: clamp to boundary.
    ASSERT_TRUE((coarse{15.0, clamp | round_floor} == coarse{10}));
    ASSERT_TRUE((coarse{15.0, clamp | round_ceil} == coarse{10}));
    ASSERT_TRUE((coarse{15.0, clamp | round_half_away} == coarse{10}));

    ASSERT_TRUE((coarse{-3.0, clamp | round_floor} == coarse{0}));
}

//---------------------------------------------------------------------------
// clamp_* accept a notch-incompatible *num* source. The one-shot rounding
// policy widens the value+policy constructor's assignable check, so a finer
// grid rounds onto the target (not just arithmetic sources).
//---------------------------------------------------------------------------
// the clamp constructor with a rounding mode accept a num source
TEST(CastsTest, clamp_cast_with_rounding_accept_a_num_source) {
    using small = id<"[0..10] 1/10 clamp">;          // 1/10 grid
    small a     = 2.5;                               // exact on the 1/10 grid
    auto  sq    = a * a;                             // exact 6.25 on the 1/100 grid

    ASSERT_TRUE((small{sq, clamp | round_floor} == 6.2_r));     // toward −∞
    ASSERT_TRUE((small{sq, clamp | round_ceil} == 6.3_r));      // toward +∞
    ASSERT_TRUE((small{sq, clamp | round_half_away} == 6.3_r)); // 6.25 tie → half away → 6.3

    small four = 4;                                                   // 16 is out of range
    ASSERT_TRUE((small{four * four, clamp | round_half_away} == 10)); // clamp to boundary

    ASSERT_TRUE((small{150.0, clamp | round_half_away} == 10)); // arithmetic source: no regression
}
} // namespace casts_tests

// wrap policy must reduce out-of-range integers without signed overflow.
//
// Regression: apply_wrap computed `range = upper - lower + 1` and
// `shifted = rhs - lower` in int64, which overflowed (UB) when rhs was a large
// integral and Lower was a large-magnitude opposite sign (e.g. assigning
// INT64_MAX to a wrap grid with a negative Lower), and when the grid spanned
// more than int64 under unsigned storage. The reduction now runs in uint64.
//
// The oracle is an independent __int128 modular wrap, so values are checked, not
// pinned to magic constants.
namespace wrap_overflow_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

namespace {
// Reference: reduce v into [lo, hi] by wrapping (range = hi - lo + 1).
long long wrap_ref(long long v, long long lo, long long hi) {
#if defined(__SIZEOF_INT128__)
    __int128 range = static_cast<__int128>(hi) - static_cast<__int128>(lo) + 1;
    __int128 r     = (((static_cast<__int128>(v) - static_cast<__int128>(lo)) % range) + range) % range;
    return static_cast<long long>(r + lo);
#else
    // u64 modular reduction (no __int128 needed). `v - lo` can exceed 64 signed bits
    // at the extremes, so reduce in unsigned (two's-complement) space.
    unsigned long long urange = static_cast<unsigned long long>(hi) - static_cast<unsigned long long>(lo) + 1ull;
    unsigned long long off;
    if (v >= lo)
        off = (static_cast<unsigned long long>(v) - static_cast<unsigned long long>(lo)) % urange;
    else {
        unsigned long long d = static_cast<unsigned long long>(lo) - static_cast<unsigned long long>(v);
        unsigned long long m = d % urange;
        off                  = m ? urange - m : 0ull;
    }
    return static_cast<long long>(static_cast<unsigned long long>(lo) + off);
#endif
}
} // namespace

// wrap reduces extreme integers with no signed overflow
TEST(WrapOverflowTest, wrap_reduces_extreme_integers_with_no_signed_overflow) {
    using W                = id<"[-5000000000..5000000000] wrap">; // span 1e10 > would-be int32
    constexpr long long lo = -5000000000LL, hi = 5000000000LL;

    for (long long v : {hi + 1,
                        lo - 1,
                        0LL,
                        7777777777LL,
                        -7777777777LL,
                        std::numeric_limits<long long>::max(),
                        std::numeric_limits<long long>::min() + 1,
                        std::numeric_limits<long long>::min()}) {
        W               b = v;
        const long long got =
            static_cast<long long>(static_cast<rational>(b).Num) * (static_cast<rational>(b).Den < 0 ? -1 : 1);
        SCOPED_TRACE(::testing::Message() << "v=" << v);
        ASSERT_EQ(got, (wrap_ref(v, lo, hi)));
        ASSERT_TRUE(got >= lo);
        ASSERT_TRUE(got <= hi);
    }
}

// wrap on a grid spanning more than int64
TEST(WrapOverflowTest, wrap_on_a_grid_spanning_more_than_int64) {
    // Unsigned-storage grid whose span exceeds INT64_MAX.
    using Big                       = id<"[0..12000000000000000000] wrap">; // span ~1.2e19 > int64
    constexpr unsigned long long hi = 12000000000000000000ULL;

    // A value above the top wraps to near the bottom; one below 0 wraps to the top.
    Big a = -1; // -1 -> hi
    ASSERT_TRUE((static_cast<rational>(a) == rational{hi, 1}));
    Big b = 0;
    ASSERT_TRUE(static_cast<rational>(b) == 0);
}

// wrap is identity on a grid spanning the whole u64 range
TEST(WrapOverflowTest, wrap_is_identity_on_a_grid_spanning_the_whole_u64_range) {
    // span == 2^64-1, so `urange = upper - lower + 1` wraps to 0 in uint64: every
    // u64 bit pattern is already in range, so the wrap is the identity and the
    // value is stored verbatim. Exercises the urange==0 fast path in apply_wrap.
    // Identity is a raw round-trip: lower is 0, so the stored raw is exactly the
    // input reinterpreted as u64 (a negative input keeps its two's-complement bits
    // — it is not reducible, since the whole u64 range is in-grid).
    using All = id<"[0..18446744073709551615] wrap">;
    static_assert(std::is_same_v<All::raw_type, std::uint64_t>);
    for (long long v :
         {0LL, 123456789LL, -1LL, std::numeric_limits<long long>::max(), std::numeric_limits<long long>::min()}) {
        All b = v;
        SCOPED_TRACE(::testing::Message() << "v=" << v);
        ASSERT_TRUE(b.raw() == static_cast<std::uint64_t>(v)); // identity, no reduction
    }
}

// wrap still correct on a small symmetric grid
TEST(WrapOverflowTest, wrap_still_correct_on_a_small_symmetric_grid) {
    using S = id<"[-3..3] wrap">;                        // range 7
    ASSERT_TRUE(static_cast<rational>(S{0} = 4) == -3);  // 4  -> -3
    ASSERT_TRUE(static_cast<rational>(S{0} = -4) == 3);  // -4 ->  3
    ASSERT_TRUE(static_cast<rational>(S{0} = 10) == 3);  // 10 ->  3
    ASSERT_TRUE(static_cast<rational>(S{0} = -3) == -3); // on-edge unchanged
}
} // namespace wrap_overflow_tests

// Assignment/conversion rounding of negative values must match the division
// path (detail::div_rounded) and the documented policy semantics.
//
// Regression: round_quotient rounded the NON-NEGATIVE grid offset
// (rhs - Lower)/Notch instead of the signed value, so on grids spanning
// negative values:
//   * round_half_away behaved as round-half-UP, not half-away-from-zero — and
//     disagreed with division (assigning -2.5 gave -2 while x/y == -2.5 gave -3);
//   * round_half_even broke ties to an even OFFSET INDEX, giving an odd VALUE
//     whenever Lower was odd (Lower=-9: -2.5 -> -3 instead of -2);
//   * round_toward_zero truncated toward -inf instead of toward zero.
// The fix rounds in value space, so assignment and division now agree.
namespace round_negative_ties_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// round_half_away assignment is half-away-from-zero on negatives
TEST(RoundNegativeTiesTest, round_half_away_assignment_is_half_away_from_zero_on_negatives) {
    using N = id<"[-100..100] round_half_away">;
    ASSERT_TRUE((static_cast<rational>(N(rational{5, 2})) == 3));   //  2.5 ->  3
    ASSERT_TRUE((static_cast<rational>(N(rational{-5, 2})) == -3)); // -2.5 -> -3 (was -2)
    ASSERT_TRUE((static_cast<rational>(N(rational{3, 2})) == 2));   //  1.5 ->  2
    ASSERT_TRUE((static_cast<rational>(N(rational{-3, 2})) == -2)); // -1.5 -> -2 (was -1)
    ASSERT_TRUE((static_cast<rational>(N(rational{-1, 2})) == -1)); // -0.5 -> -1 (was  0)
}

// assignment rounding agrees with division on the same value
TEST(RoundNegativeTiesTest, assignment_rounding_agrees_with_division_on_the_same_value) {
    // -5/2 == -2.5 ; assigning -2.5 and dividing to -2.5 must store the same point.
    using N  = id<"[-100..100] round_half_away">;
    using Nd = id<"[1..10] round_half_away">;
    ASSERT_TRUE((static_cast<rational>(test::rdiv(N{-5}, Nd{2})) == static_cast<rational>(N(rational{-5, 2}))));
    ASSERT_TRUE((static_cast<rational>(test::rdiv(N{-7}, Nd{2})) == static_cast<rational>(N(rational{-7, 2}))));
    ASSERT_TRUE((static_cast<rational>(test::rdiv(N{7}, Nd{2})) == static_cast<rational>(N(rational{7, 2}))));
}

// round_half_even assignment ties to even VALUE regardless of Lower parity
TEST(RoundNegativeTiesTest, round_half_even_assignment_ties_to_even_value_regardless_of_lower_parity) {
    using He = id<"[-10..10] round_half_even">;    // Lower even
    using Ho = id<"[-9..9] round_half_even">;      // Lower odd
    // -2.5 -> -2 (even) in BOTH; the historical bug gave -3 for the odd-Lower grid.
    ASSERT_TRUE((static_cast<rational>(He(rational{-5, 2})) == -2));
    ASSERT_TRUE((static_cast<rational>(Ho(rational{-5, 2})) == -2));
    // a few more ties, both signs / both grids.
    ASSERT_TRUE((static_cast<rational>(He(rational{5, 2})) == 2)); //  2.5 ->  2
    ASSERT_TRUE((static_cast<rational>(He(rational{7, 2})) == 4)); //  3.5 ->  4
    ASSERT_TRUE((static_cast<rational>(Ho(rational{5, 2})) == 2));
    ASSERT_TRUE((static_cast<rational>(Ho(rational{-7, 2})) == -4)); // -3.5 -> -4
}

// round_toward_zero truncates negative values toward zero
TEST(RoundNegativeTiesTest, round_toward_zero_truncates_a_negative_value) {
    using S = id<"[-100..100] 1/4 round_toward_zero">;
    // 1/8-off values truncate toward zero (not toward -inf).
    ASSERT_TRUE((static_cast<rational>(S(rational{7, 8})) == rational{3, 4}));   //  0.875 ->  0.75
    ASSERT_TRUE((static_cast<rational>(S(rational{-7, 8})) == rational{-3, 4})); // -0.875 -> -0.75 (was -1)
    ASSERT_TRUE((static_cast<rational>(S(rational{-1, 8})) == 0));               // -0.125 ->  0    (was -0.25)
}

// round_floor / round_ceil assignment stay direction-correct
TEST(RoundNegativeTiesTest, round_floor_round_ceil_assignment_stay_direction_correct) {
    using F = id<"[-100..100] round_floor">;
    using C = id<"[-100..100] round_ceil">;
    ASSERT_TRUE((static_cast<rational>(F(rational{-3, 2})) == -2)); // floor(-1.5)
    ASSERT_TRUE((static_cast<rational>(F(rational{3, 2})) == 1));   // floor( 1.5)
    ASSERT_TRUE((static_cast<rational>(C(rational{-3, 2})) == -1)); // ceil(-1.5)
    ASSERT_TRUE((static_cast<rational>(C(rational{3, 2})) == 2));   // ceil( 1.5)
}

// Cross-grid num->num conversion has its own rounding path (assignment.hpp
// store()). It used to special-case only round_half_away (offset half-up) and let
// round_ceil / round_half_even fall through to truncation; it now routes through
// the shared round_quotient so every mode rounds in value space.
// cross-grid conversion rounds every mode in value space
TEST(RoundNegativeTiesTest, cross_grid_conversion_rounds_every_mode_in_value_space) {
    using Src = id<"[-10..10] 1/2">; // half-steps, spans negatives
    using Dn  = id<"[-10..10] round_half_away">;
    using Df  = id<"[-10..10] round_floor">;
    using Dc  = id<"[-10..10] round_ceil">;
    using De  = id<"[-10..10] round_half_even">;

    Src s{rational{-5, 2}};                          // -2.5, on the source grid
    ASSERT_TRUE(static_cast<rational>(Dn{s}) == -3); // half away (was -2)
    ASSERT_TRUE(static_cast<rational>(Df{s}) == -3); // floor
    ASSERT_TRUE(static_cast<rational>(Dc{s}) == -2); // ceil  (was -3: truncated)
    ASSERT_TRUE(static_cast<rational>(De{s}) == -2); // tie -> even (was -3)

    Src s2{rational{-7, 2}};                          // -3.5
    ASSERT_TRUE(static_cast<rational>(De{s2}) == -4); // tie -> even
    ASSERT_TRUE(static_cast<rational>(Dc{s2}) == -3); // ceil

    Src p{rational{5, 2}}; // +2.5 (positives unaffected)
    ASSERT_TRUE(static_cast<rational>(Dn{p}) == 3);
    ASSERT_TRUE(static_cast<rational>(De{p}) == 2);
}
} // namespace round_negative_ties_tests

// compound_assign
namespace compound_assign_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// Raw int/float/double are no longer arithmetic-mutation operands: `b += 1`,
// `b *= 2.0` are ill-formed (guidance static_assert in arithmetic.hpp). As with
// the binary operators, those guidance overloads are SFINAE-transparent (the
// static_assert fires only on a call), so their ill-formedness can't be probed
// with `requires`. A rational, which has no grid either, is a deleted overload
// (consistency.test.cpp, no_arithmetic_with_a_rational).
// compound assignment: a sum the grids cannot prove to fit names its channel
TEST(CompoundAssignTest, compound_assignment_names_its_channel) {
    using u100 = id<"[0..100]">;
    static_assert(!test::can_add<u100, decltype(1_q)>);                      // 101 may not fit
    static_assert(requires(u100 b, error& ec) { b.on_error(ec) += 1_q; });   // reported
    static_assert(requires(id<"[0..100] clamp"> b) { b += 1_q; });           // clamped
    static_assert(requires(u100 b) { b += id<"[0..0]">{}; });                // proven
}

// compound assignment: num_like RHS
TEST(CompoundAssignTest, compound_assignment_num_rhs) {
    using u100 = id<"[0..100] clamp">; // (the results stay in range)
    static_assert([] {
        u100 a{50}, d{20};
        a -= d;
        return a.to<std::int64_t>();
    }() == 30);

    using ui     = id<"[0..100] clamp|round_toward_zero">;
    using ui_pos = id<"[1..100]">; // a divisor without 0
    static_assert([] {
        ui d{50}, two{2};
        d *= two;
        return d.to<std::int64_t>();
    }() == 100);
    static_assert([] {
        ui     e{60};
        ui_pos three{3};
        e /= three;
        return e.to<std::int64_t>();
    }() == 20);
    static_assert([] {
        ui     f{17};
        ui_pos five{5};
        f %= five;
        return f.to<std::int64_t>();
    }() == 2);
}

// compound /= and %= by a grid holding 0 name a channel for the zero
TEST(CompoundAssignTest, compound_and_by_a_grid_holding_zero_report) {
    using u100 = id<"[0..100] round_toward_zero">;
    u100 a{50};
    static_assert(!test::can_div<u100, u100>);
    error ec{};
    a.on_error(ec) /= u100{0};
    ASSERT_EQ(ec, error::division_by_zero);
    ASSERT_EQ(a, 50);

    using ui = id<"[0..100] round_toward_zero">;
    ui s{50};
    static_assert(!test::can_mod<ui, ui>);
    ec = error{};
    s.on_error(ec) %= ui{0};
    ASSERT_EQ(ec, error::division_by_zero);
}

// compound assignment: constant RHS (a point num)
TEST(CompoundAssignTest, compound_assignment_constant_rhs) {
    using rn = id<"[0..100] 1/100 clamp|round_half_away">; // (in range throughout)

    rn a{0.5_r};
    a += 0.25_q; // 0.50 + 0.25 = 0.75
    ASSERT_EQ(a, rn{0.75_r});

    a -= 0.25_q; // 0.75 − 0.25 = 0.50
    ASSERT_EQ(a, rn{0.5_r});

    a *= 4_q; // 0.50 × 4 = 2
    ASSERT_EQ(a, rn{2_r});

    a /= 2_q; // 2 / 2 = 1
    ASSERT_EQ(a, rn{1_r});
}

// compound assignment: fractional constant RHS
TEST(CompoundAssignTest, compound_assignment_fractional_constant_rhs) {
    using rn = id<"[-100..100] 1/16 clamp|round_half_away">; // (in range throughout)

    rn a{1.0}; // construction from a double is unchanged
    a += 2.5_q;
    ASSERT_EQ(a, rn{3.5});

    a -= 1.5_q;
    ASSERT_EQ(a, rn{2.0});

    a *= 1.5_q;
    ASSERT_EQ(a, rn{3.0});

    a /= 2_q;
    ASSERT_EQ(a, rn{1.5});
}

// increment / decrement
TEST(CompoundAssignTest, increment_decrement) {
    using u10 = id<"[0..10] clamp">; // (++ on a checked grid may step out: a channel)
    static_assert(!test::can_step<id<"[0..10]">>);
    // The ++/-- happens inside each lambda body, fully sequenced before the lambda
    // returns; the `== N` compares the lambda's *result*, not a mutated operand.
    static_assert([] {
        u10 a{5};
        ++a;
        return a.to<std::int64_t>();
    }() == 6);
    static_assert([] {
        u10 a{5};
        a++;
        return a.to<std::int64_t>();
    }() == 6);
    static_assert([] {
        u10 a{5};
        --a;
        return a.to<std::int64_t>();
    }() == 4);
    static_assert([] {
        u10 a{5};
        a--;
        return a.to<std::int64_t>();
    }() == 4);

    // post-inc/dec returns the old value
    static_assert([] {
        u10  a{5};
        auto r = a++;
        return r.to<std::int64_t>();
    }() == 5);
    static_assert([] {
        u10  a{5};
        auto r = a--;
        return r.to<std::int64_t>();
    }() == 5);
}

//---------------------------------------------------------------------------
// operator-= raw fast path (perf): with equal notches `-=` subtracts raws
// directly (index rhs debits a compile-time Lower/Notch bias) instead of
// delegating to `+= (-rhs)`. These cases pin value equality with the binary
// route and the policy tail at both raw edges. [perf-paths]
//---------------------------------------------------------------------------
// compound -=: raw fast path agrees with binary subtraction
TEST(CompoundAssignTest, compound_raw_fast_path_agrees_with_binary_subtraction) {
    // (clamp: a -= whose result the grids cannot prove names its range
    // handling; every value here stays in range.)
    // Q8.8 — index storage both sides, bias 0.
    using q88 = id<"[0..255] 1/256 clamp|round_toward_zero">;
    for (int whole : {0, 1, 100, 255})
        for (int sub : {0, 1, 55, 100}) {
            if (whole - sub < 0)
                continue;
            q88 lhs{whole};
            lhs -= q88{sub};
            ASSERT_EQ(rational{lhs}, rational{whole - sub});
        }

    // fractional raws on the same grid
    q88 frac_lhs{rational{771, 256}};    // 3 + 3/256
    frac_lhs -= q88{rational{515, 256}}; // 2 + 3/256
    ASSERT_EQ(rational{frac_lhs}, rational{1});

    // offset index grid (negative Lower): bias = Lower/Notch = -8.
    using off = id<"[-2..2] 1/4 clamp|round_toward_zero">;
    off offset_lhs{rational{3, 4}};
    offset_lhs -= off{rational{-1, 2}}; // 3/4 − (−1/2) = 5/4
    ASSERT_EQ(rational{offset_lhs}, (rational{5, 4}));

    // mixed storages on the same unit notch: [1000,2000] stores an unsigned
    // index (Lower-relative raw), [-3000,3000] stores the value directly.
    using hi   = id<"[1000..2000] clamp|round_toward_zero">;
    using lo   = id<"[0..500] clamp|round_toward_zero">;
    using wide = id<"[-3000..3000] clamp|round_toward_zero">;
    hi index_lhs{1500}; // index-raw lhs, value-raw rhs
    index_lhs -= lo{300};
    ASSERT_EQ(rational{index_lhs}, rational{1200});
    wide value_lhs{1500};  // value-raw lhs, index-raw rhs:
    value_lhs -= hi{1200}; // bias = lower_of<R>/Notch = 1000
    ASSERT_EQ(rational{value_lhs}, rational{300});
}

// compound -=: policy tail at the raw edges
TEST(CompoundAssignTest, compound_policy_tail_at_the_raw_edges) {
    using q_clamp = id<"[0..255] 1/256 clamp|round_toward_zero">;
    q_clamp c{1};
    c -= q_clamp{100}; // 1 − 100 < 0 -> clamps to Lower
    ASSERT_EQ(rational{c}, rational{0});

    using q_wrap = id<"[0..3] 1/4 wrap|round_toward_zero">;
    q_wrap w{0};
    w -= q_wrap{rational{1, 4}}; // 0 − 1/4 wraps to Upper − ... = 3
    ASSERT_EQ(rational{w}, rational{3});

    using q_checked = id<"[0..255] 1/256">;
    q_checked reported{1};
    static_assert(!test::can_sub<q_checked, q_checked>); // a checked -= names its channel
    error ec{};
    reported.on_error(ec) -= q_checked{100};
    ASSERT_EQ(ec, error::overflow);
    ASSERT_EQ(rational{reported}, rational{1});

    // in-range edge stays exact under every policy
    q_clamp exact_edge{255};
    exact_edge -= q_clamp{255};
    ASSERT_EQ(rational{exact_edge}, rational{0});
}

// compound -=: non-fast storages still route through += (-rhs)
TEST(CompoundAssignTest, compound_non_fast_storages_still_route_through_plus_rhs) {
    // rational raw falls back and stays exact
    using ex = id<"[0..4] 1/3 clamp|round_half_away">;
    ex exact_lhs{rational{7, 3}};
    exact_lhs -= ex{rational{2, 3}};
    ASSERT_EQ(rational{exact_lhs}, (rational{5, 3}));

    // a signed dyadic grid
    using rl = id<"[-4..4] 1/256 clamp|round_half_away">;
    rl dy_lhs{rational{3, 2}};
    dy_lhs -= rl{rational{1, 4}};
    ASSERT_EQ(rational{dy_lhs}, (rational{5, 4}));

    // cross-notch operands take the binary route
    using tenths   = id<"[0..10] 1/10 clamp|round_half_away">;
    using quarters = id<"[0..10] 1/4 round_half_away">;
    tenths cross{rational{5, 2}};      // 2.5 on the 1/10 grid
    cross -= quarters{rational{1, 2}}; // 2.0 — exact on both grids
    ASSERT_EQ(rational{cross}, rational{2});
}
} // namespace compound_assign_tests

// Pinned defects: each case failed before its fix.
namespace pinned_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// Integer raw mapping into a full-width int64 target: the old map_raw added
// trunc(Offset) (up to 2^63) before raw_lo<L>, overflowing on the way.
TEST(AssignmentTest, raw_map_into_a_full_int64_grid) {
    constexpr std::int64_t i64_min = INT64_MIN;
    constexpr std::int64_t i64_max = INT64_MAX;
    using full                     = id<key{grid{i64_min, i64_max}}>;
    static_assert([] {
        int64 a = id<"[0..100]">{5};
        full  b = id<"[0..100]">{7};
        full  c = id<key{grid{i64_min, 0}}>{i64_min};
        return a == 5 && b == 7 && c == i64_min;
    }());
    static_assert([] {
        id<"[-10..10] clamp"> lo = full{i64_min};
        id<"[-10..10] clamp"> hi = full{i64_max};
        return lo == -10 && hi == 10;
    }());
}

// Scalar stores into a full-width int64 grid: the Q-format guard took the
// ceiling of a 2^63 bound in int64, and the range check negated −2^63.
TEST(AssignmentTest, scalar_store_into_a_full_int64_grid) {
    constexpr std::int64_t i64_min = INT64_MIN;
    constexpr std::int64_t i64_max = INT64_MAX;
    using full                     = id<key{grid{i64_min, i64_max}}>;
    static_assert([] {
        int64 a{2.0};
        int64 b{rational{-7}};
        full  c{rational{-3}};
        error ec{}; // c + 1 may pass int64: the store reports
        c.on_error(ec) += 1_q;
        full d{-9.0e18};
        return a == 2 && b == -7 && c == -2 && ec == error{} && d == -9'000'000'000'000'000'000;
    }());
}

// A double finer than 2^-62 lost its low bits (truncated toward zero) on the
// way to rational: ceil stored 0, a strict grid stored 0 without
// rounding_error, and comparisons saw the truncated value.
TEST(AssignmentTest, a_tiny_double_is_taken_exactly) {
    using cent_ceil = id<"[0..1] 1/100 round_ceil">;
    static_assert(cent_ceil{1e-20} == rational{1, 100});
    static_assert(id<"[0..1] 1/100000 round_ceil">{1e-5} == rational{2, 100000}); // 1e-5 is above 10^-5
    static_assert(id<"[0..1] 1/100 round_floor">{1e-20} == 0);
    using cent = id<"[0..1] 1/100">;
    EXPECT_FALSE(cent::try_make(1e-20).has_value());
    EXPECT_FALSE((id<"[0..1] 1/100 round_floor">::try_make(-1e-20).has_value())); // floors to -0.01
    EXPECT_EQ((id<"[0..1] 1/100 round_ceil">{-1e-20}), 0);
    EXPECT_FALSE((id<"[0..1] <1000>">::try_make(1e-20).has_value())); // off the grid
    constexpr id<"[0..1] <1000>"> zero{0};
    static_assert(zero < 1e-20_q && zero != 1e-20_q);
}

// A bounded continuous grid rounds an off-bound value onto its bound under
// a rounding policy (0.1 as a double is not 1/10); strict still rejects.
TEST(AssignmentTest, bounded_continuous_rounds_onto_the_bound) {
    using N = id<"[0..1] <1000> round_half_away">;
    static_assert(N{0.1} == rational{1, 10});
    using F2 = id<"[0..1] <2> round_floor">;
    using C2 = id<"[0..1] <2> round_ceil">;
    static_assert(F2{rational{1, 3}} == 0 && C2{rational{1, 3}} == rational{1, 2});
    static_assert(id<"[0..1] <7> round_half_away">{rational{1000, 2001}} ==
                  rational{1, 2});
    static_assert(id<"[-1..1] <3> round_floor">{rational{-1, 4}} == rational{-1, 3});
    static_assert(id<"[-1..1] <3> round_half_away">{rational{-3, 10}} ==
                  rational{-1, 3});
    EXPECT_FALSE((id<"[0..1] <2>">::try_make(rational{1, 3}).has_value()));
}

// A full-int64 source into a fine or offset grid: the raw map's Offset
// (Lower_R − Lower_L)/Notch_L passed the 64-bit rational at compile time.
TEST(AssignmentTest, full_int64_into_a_fine_grid) {
    constexpr std::int64_t i64_min = INT64_MIN;
    constexpr std::int64_t i64_max = INT64_MAX;
    using full                     = id<key{grid{i64_min, i64_max}}>;
    using quarter                  = id<"[-2..3] 1/4">;
    using halves                   = id<"[0.5..10.5] 1">; // Lower off the notch's multiples
    static_assert([] {
        auto a = quarter::try_make(full{2});
        auto b = id<key{grid_of<halves>, round_half_away}>::try_make(full{3}); // a tie: away from zero
        auto c = quarter::try_make(full{i64_min});
        return *a == 2 && *b == 3.5_q && c.error() == error::overflow;
    }());
    auto w = id<key{grid_of<halves>, wrap | round_floor}>::try_make(full{i64_max});
    EXPECT_EQ(to_string(*w), "6.5"); // (2^63 − 1.5) mod 11 from 0.5
}

// A lattice whose values pass the 64-bit rational between limits that fit
// ({{−1.2e19, 1.2e19}, 1.5}): reading such a value threw.
TEST(AssignmentTest, lattice_past_the_64_bit_rational) {
    using neg    = id<"[-3.5..-0.5] 1">; // ditto, below 0
    using thirds = id<key{grid{{-(3ll << 60), 3ll << 60}, 3}}>;
    const auto p = neg{rational{-7, 2}} * thirds{(3ll << 60) - 3};
    EXPECT_EQ(to_string(p), "-12105675798371893237.5");
    using clamped = id<key{grid_of<neg>, clamp | round_toward_zero}>;
    using wrapped = id<key{grid_of<neg>, wrap | round_floor}>;
    EXPECT_EQ(*clamped::try_make(p), -3.5_q);
    EXPECT_EQ(to_string(*wrapped::try_make(p)), "-1.5");
}

// A double into a grid whose limit no double holds (INT64_MAX): the range
// test built the double as a grid number, whose runtime ops stop at 64 bits
// under C++26 — 2^-20 needed a 2^72 denominator on the way and threw.
TEST(AssignmentTest, small_double_into_a_full_int64_grid) {
    constexpr std::int64_t i64_min = INT64_MIN;
    constexpr std::int64_t i64_max = INT64_MAX;
    using F                        = id<key{grid{i64_min, i64_max}, round_half_even}>;
    EXPECT_EQ(*F::try_make(0x1p-20), 0_q);
    EXPECT_EQ(*F::try_make(1e-4), 0_q);
    EXPECT_EQ(*F::try_make(-2.5), -2_q);
    using C = id<key{grid{i64_min, i64_max}, clamp | round_ceil}>;
    EXPECT_EQ(*C::try_make(0x1p-70), 1_q);
}

// A rational just outside the grid with a denominator near 2^62: rounding
// it onto the lattice threw bad_expected_access (v·64 passed the rational).
TEST(AssignmentTest, fine_rational_rounds_onto_the_grid) {
    using A                = id<"[0..1] 1/64 round_half_away">;
    const std::int64_t d   = (1ll << 62) + 1;
    const auto         top = rational{static_cast<std::uint64_t>(d + 1), d}; // 1 + 1/d
    EXPECT_EQ(*A::try_make(top), 1_q);
    EXPECT_EQ(*A::try_make(rational{1, -d}), 0_q);
    EXPECT_FALSE(conversion_overflows<A>(top));
    EXPECT_TRUE(conversion_rounds<A>(top));
}

// += of a large constant on a large Q-format grid: the raw add passed int64
// (UB). (Found with a rational right-hand side, which += no longer takes.)
TEST(AssignmentTest, add_a_large_constant_on_a_large_q_format_grid) {
    id<key{grid{{0, 1ll << 60}, per<4>}, clamp}> c{rational{1ll << 60}};
    c += 0x1p60_q;
    EXPECT_EQ(to_string(c), "1152921504606846976");
    id<key{grid{{0, 1ll << 60}, per<4>}, wrap}> w{rational{1ll << 60}};
    w += 0x1p60_q;
    EXPECT_EQ(to_string(w), "1152921504606846975.75");
}

// A num stored into a point grid skipped the range check: the raw map
// sends every raw onto the point's one raw, so 4 and 3.5 both "fit" {3}.
TEST(AssignmentTest, point_grid_checks_the_value) {
    using three  = id<"[3]">;                // a point grid
    using halves = id<"[0.5..10.5] 1">;      // Lower off the notch's multiples
    using small  = id<"[-7..5]">;
    static_assert(three::try_make(small{4}).error() == error::overflow);
    static_assert(three::try_make(halves{rational{7, 2}}).error() == error::overflow);
    static_assert(*three::try_make(small{3}) == 3);
    using clamped = id<"[3] clamp">;
    static_assert(*clamped::try_make(small{4}) == 3);
    three x{};
    static_assert(!test::can_add<three, small>);
    error ec{};
    x.on_error(ec) += small{3}; // 6 is not 3
    EXPECT_EQ(ec, error::overflow);
}

// A source the exact path stores (a fine or wide value) into a point grid
// divided by the point's zero notch inside noexcept code: std::terminate.
// wrap onto a point (no period) is a compile error (fail/wrap_point); a point
// type with wrap, as arithmetic makes one, still takes its own point.
TEST(AssignmentTest, point_grid_on_the_exact_path) {
    using three = id<"[3]">; // a point grid
    using fine  = id<key{grid{{0, 1}, per<(1ll << 62)>}}>;
    three x{};
    error ec{};
    x.on_error(ec) += fine{rational{1, 2}};
    EXPECT_NE(ec, error{});
    EXPECT_EQ(three::try_make(fine{rational{1, 2}} + 2_q).error(), error::overflow);
    using wrapped = id<"[3] wrap">;
    EXPECT_EQ(*wrapped::try_make(3_q), 3_q);
    const id<"[1..9] wrap|round_half_away"> a{3};
    const auto                                   zero = a * 0_q; // a point type that keeps wrap
    static_assert(has_flag(policy_of<decltype(zero)>, wrap));
    EXPECT_EQ(zero, 0_q);
}

// The exact store (mul<Out>, div<Out>, wide sums) tested the notch before the
// range: an off-notch value past a limit reported rounding_error, and clamp
// did not clamp it — the builtin stores range-check the value first.
TEST(AssignmentTest, exact_store_checks_range_before_notch) {
    using digit   = id<"[0..9]">;
    using fourths = id<"[-2..3] 1/4">;
    const fourths a{rational{-1, 4}}, b{rational{11, 4}}; // −11/16
    using clamped = id<"[0..9] clamp">;
    EXPECT_EQ(mul<clamped>(a, b), 0_q);
    EXPECT_EQ(mul<digit>(a, b).error(), error::overflow);
    EXPECT_EQ(mul<digit>(b, b).error(), error::rounding_error); // 121/16: in range, off the notch
}

// A rounding policy rounds before the range check (policies.md), as the
// lattices do: 9.5 floors onto 9. A bounded continuous grid checked the
// range first and reported overflow.
TEST(AssignmentTest, bounded_grid_rounds_before_the_range_check) {
    constexpr grid sevenths{interval{0, 1}, max_denominator{7}};
    constexpr grid wholes{interval{0, 9}, max_denominator{1}};
    static_assert(*id<key{wholes, round_floor}>::try_make(rational{19, 2}) == 9);
    static_assert(*id<key{sevenths, round_half_away}>::try_make(rational{22, 21}) == 1);
    static_assert(*id<key{sevenths, round_ceil}>::try_make(rational{-1, 50}) == 0);
    static_assert(id<key{sevenths, round_ceil}>::try_make(rational{22, 21}).error() == error::overflow);
    EXPECT_EQ((*id<key{wholes, round_floor}>::try_make(9.5)), 9);
    id<key{sevenths, round_half_away}> x{rational{5, 7}};
    error                             ec{};
    x.on_error(ec) += "1/3"_q; // 22/21 rounds to 1, in range
    EXPECT_EQ(x, 1);
    EXPECT_EQ(ec, error{});
}

// A value past the 64-bit rational (a double finer than 2^-62) lying within
// a bounded grid's limits reported overflow: it rounds onto the bound, or is
// off the grid (rounding_error).
TEST(AssignmentTest, bounded_grid_rounds_a_fine_double) {
    constexpr grid sevenths{interval{0, 1}, max_denominator{7}};
    EXPECT_EQ((*id<key{sevenths, round_half_away}>::try_make(5.1e-12)), 0);
    EXPECT_EQ((*id<key{sevenths, round_ceil}>::try_make(5.1e-12)), rational(1, 7));
    EXPECT_EQ(id<key{sevenths}>::try_make(5.1e-12).error(), error::rounding_error);
    EXPECT_EQ(id<key{sevenths}>::try_make(1e-300).error(), error::rounding_error);
}

// A failed store of a double finer than 2^-62 through error& or on_error
// replaced the destination with a value-initialised raw (0/0 on a
// continuous grid) instead of leaving it intact.
TEST(AssignmentTest, failed_fine_double_store_keeps_the_value) {
    using C = id<"[0..1] <1000>">;
    C     z{rational{1, 2}};
    error ec{};
    z.on_error(ec) = 1e-30; // finer than the bound: off the grid
    EXPECT_EQ(ec, error::rounding_error);
    EXPECT_EQ(z, rational(1, 2));
    C     w{rational{1, 2}};
    error cb{};
    w.on_error([&](auto&, error c, const char*) { cb = c; }) = 1e-30;
    EXPECT_EQ(cb, error::rounding_error);
    EXPECT_EQ(w, rational(1, 2));
}

// A double finer than 2^-62 stored into a default-constructed num copied
// its uninitialized raw (not a constant expression; indeterminate at run time).
TEST(AssignmentTest, fine_double_into_an_uninitialized_num) {
    constexpr grid sevenths{interval{0, 1}, max_denominator{7}};
    using M          = id<key{sevenths, round_half_away}>;
    constexpr auto f = [] {
        M x;
        x = 0x1p-70;
        return x;
    };
    static_assert(f() == 0);
    M x;
    x = 0x1p-70;
    EXPECT_EQ(x, 0);
    // A failure still reaches on_error with the destination's value; a clamp
    // policy saturates instead (no failure).
    using U = id<"[0..1] <1000>">;
    U     u{rational{1, 2}};
    error cb{};
    u.on_error([&](auto& v, error c, const char*) {
        cb = c;
        EXPECT_EQ(v, rational(1, 2));
    }) = 1e-30;
    EXPECT_EQ(cb, error::rounding_error);
    EXPECT_EQ(u, rational(1, 2));
    using C = id<"[1..2] <1000> clamp">;
    C w{rational{3, 2}};
    cb                                                       = {};
    w.on_error([&](auto&, error c, const char*) { cb = c; }) = 1e-30;
    EXPECT_EQ(cb, error{});
    EXPECT_EQ(w, 1);
}

// A double into uint64 (and any grid whose upper limit rounds to 2^64 as a
// double) did not compile: the range test built a rational of 2^64.
TEST(AssignmentTest, double_into_a_grid_reaching_2_pow_64) {
    EXPECT_EQ(uint64{3.0}, 3);
    EXPECT_EQ(uint64::try_make(1e19)->to<std::uint64_t>(), 10000000000000000000u);
    EXPECT_EQ(uint64::try_make(0x1p64).error(), error::overflow);
    EXPECT_EQ(uint64::try_make(-1.0).error(), error::overflow);
    const id<key{grid{0, UINT64_MAX}, clamp}> c{1e30};
    EXPECT_EQ(c.to<std::uint64_t>(), UINT64_MAX);
}

// A long double was narrowed to double: a store lost its low bits silently
// and the predicates disagreed with the range check.
TEST(AssignmentTest, long_double_is_taken_exactly) {
    if constexpr (sizeof(long double) > sizeof(double)) {
        using B             = id<"[0..10]">;
        const long double x = 1.0L + 0x1p-60L;
        EXPECT_EQ(B::try_make(x).error(), error::rounding_error);
        EXPECT_TRUE(conversion_rounds<B>(x));
        EXPECT_TRUE(conversion_overflows<B>(10.0L + 0x1p-60L));
        EXPECT_EQ(B::try_make(10.0L + 0x1p-60L).error(), error::overflow);
        EXPECT_EQ((test::store<id<"[0..100] round_ceil">>(x)), 2);
        EXPECT_EQ((id<"[0..100] round_floor">{1.0L - 0x1p-60L}), 0);
        EXPECT_EQ((id<"[0..100] wrap">{0x1p60L + 3.0L}), static_cast<int>(((1ull << 60) + 3) % 101));
#if LDBL_MAX_EXP > DBL_MAX_EXP // past the double range (not where long double is a double)
        EXPECT_EQ((test::store<id<"[0..100] clamp">>(test::at_run_time(1e4000L))), 100);
        EXPECT_EQ((id<"[0..100] wrap">::try_make(1e4000L).error()), error::overflow);
#endif
    }
    EXPECT_EQ((id<"[0..100]">{2.0L}), 2);
}

// The raw += / -= fast paths added R's raw and the bias before the delta
// was formed, overflowing their work type.
TEST(AssignmentTest, compound_add_raw_delta) {
    using I64             = std::int64_t;
    constexpr I64 I64_MAX = std::numeric_limits<I64>::max();
    constexpr I64 I64_MIN = std::numeric_limits<I64>::min();
    static_assert([] {
        using L = id<key{grid{{0, I64_MAX - 1}, 2}, wrap}>;
        using R = id<key{grid{{I64_MIN, I64_MAX - 1}, 2}}>;
        L x     = I64_MAX - 1;
        x += R{I64_MAX - 1};
        return x == I64_MAX - 3;
    }());
    constexpr std::uint64_t TOP = (std::uint64_t{1} << 63) + (std::uint64_t{1} << 62);
    using L2                    = id<key{grid{{0, (I64{1} << 62) - 2}, 2}, wrap}>;
    using R2                    = id<key{grid{{rational{I64_MIN}, rational{TOP}}, 2}}>;
    L2 z                        = 0;
    z -= R2{rational{TOP}};
    EXPECT_EQ(z, 0);
}

// A point source into a grid whose raw map is neither integer nor a 64-bit
// multiply-add (a 2^-62 notch, the full uint64 range) did not compile.
TEST(AssignmentTest, point_into_a_fine_or_full_width_grid) {
    using I64 = std::int64_t;
    using F   = id<key{grid{{-1, 1}, per<(I64{1} << 62)>}, round_ceil}>;
    const F f{std::cw<rational{1, 2}>};
    EXPECT_EQ(f, rational(1, 2));
    const uint64 q{5_q};
    EXPECT_EQ(q.to<std::uint64_t>(), 5u);
}

//---------------------------------------------------------------------------
// A double stored on a rounding grid with |Lower| ≫ 1. The
// cold store path forms (rhs − Lower)/Notch exactly; with a full-mantissa
// double source (den 2^54) that once dereferenced an empty result (terminate
// through the noexcept math engines). Now: offsets that fit 64 bits go
// through the rescued rational path, and offsets beyond it go through the
// exact wide index (exact_index) — both land on the correctly rounded slot.
//---------------------------------------------------------------------------
TEST(AssignmentTest, double_on_a_wide_rounding_grid_takes_the_exact_path) {
    using wide = id<"[-1024..1024] 1/16384 round_half_away">;

    {
        SCOPED_TRACE("negative value: offset fits after the 128-bit add rescue");
        wide slot{};
        slot = rational{std::uint64_t{9006646171630191}, std::int64_t{-18014398509481984}}; // ≈ -0.4999693
        // ·16384 = -8191.49692… → round_half_away → -8191/16384
        ASSERT_EQ(rational{slot}, (rational{std::uint64_t{8191}, std::int64_t{-16384}}));
    }

    {
        SCOPED_TRACE("positive value: exact offset needs > 64 bits → exact wide store");
        wide slot{};
        slot = rational{std::uint64_t{9006646171630191}, std::int64_t{18014398509481984}}; // ≈ +0.4999693
        // (1024 + v)·16384 = 16785407.49692… → round_half_away → slot 16785407
        // → value 8191/16384 (0.49993896…, the nearest grid point)
        ASSERT_EQ(rational{slot}, (rational{std::uint64_t{8191}, std::int64_t{16384}}));
    }

    // (No constexpr section: at constant evaluation the transient rational
    // overflow surfaces as the intentional constexpr_error build diagnostic
    // before the wide fallback can engage — the wide path is runtime-only in
    // practice, though itself constexpr-capable.)

    {
        SCOPED_TRACE("strict policy off-notch in the wide regime → rounding_error");
        using strict = id<"[-1024..1024] 1/16384">; // checked, no round flag
        strict slot{};
        error  ec{};
        slot.on_error(ec) =
            test::at_run_time(rational{std::uint64_t{9006646171630191}, std::int64_t{18014398509481984}});
        ASSERT_EQ(ec, error::rounding_error);
    }
}

TEST(AssignmentTest, dyadic_source_into_integer_grid_reads_the_value) {
    using RealWide = q::id<"[-8..8] 1/4">;
    using Int10    = q::id<"[0..10]">;
    using namespace q;
    using namespace q::formats;
    const RealWide half = RealWide{2.5};
    EXPECT_EQ(detail::to_value(Int10{half, clamp | round_half_away}), 3);
    Int10 i{0};
    error ec{}; // [-8, 8] may miss [0, 10]: the store reports
    i.on_error(ec, round_half_away) = half;
    EXPECT_EQ(detail::to_value(i), 3);
    EXPECT_EQ(ec, error{});
    Int10 j = test::store<Int10, round_toward_zero>(half * 2_q);
    EXPECT_EQ(detail::to_value(j), 5);
}

TEST(AssignmentTest, try_make_reports_on_checked_dyadic_target) {
    using RealWide = q::id<"[-8..8] 1/4">;
    using namespace q;
    using namespace q::formats;
    using Checked = id<"[0..4] 1/4">;
    EXPECT_EQ(Checked::try_make(RealWide{7.5}).error(), error::overflow);
}

//---------------------------------------------------------------------------
// A 64-bit unsigned source above INT64_MAX must not be read as negative.
//---------------------------------------------------------------------------
TEST(AssignmentTest, uint64_source_above_int64_max) {
    static constexpr unsigned long long big = ~0ull;

    constexpr auto checked_ok = [] {
        error                  ec{};
        id<"[-10..10] 1"> x{3};
        x.on_error(ec) = big;
        return std::pair{x.to<int>(), ec};
    }();
    static_assert(checked_ok.first == 3 && checked_ok.second == error::overflow);

    static_assert(id<"[0..10] 1">{1ull << 63, clamp}.to<int>() == 10);
    static_assert(id<"[-10..10] 1">{big, clamp}.to<int>() == 10);

    // (2^64 − 1 − Lower) mod 21 + Lower
    static_assert(id<"[-10..10] 1">{big, wrap}.to<long>() == static_cast<long>((big % 21 + 10) % 21) - 10);
    static_assert(id<"[5..9] 1">{big, wrap}.to<long>() == static_cast<long>((big - 5) % 5) + 5);
    static_assert(id<"[5..9] 1">{-7, wrap}.to<int>() == 8);

    // The on_clamp overshoot is a num over the source type's limits minus
    // the target's, so it is exact (it saturated at int64 before).
    id<"[-10..10] 1"> c{0};
    bool                   exact                                = false;
    c.on_clamp([&](auto&, auto o) { exact = (o == big - 10); }) = big;
    EXPECT_EQ(c.to<int>(), 10);
    EXPECT_TRUE(exact);
    c.on_clamp([&](auto&, auto o) { exact = (o == std::numeric_limits<std::int64_t>::max() - 10); }) =
        std::numeric_limits<std::int64_t>::max();
    EXPECT_TRUE(exact);
}

//---------------------------------------------------------------------------
// A double of magnitude 2^64 or more has no 64-bit rational form; it used to
// convert to a wrapped value (2^64 → 0) and be stored silently.
//---------------------------------------------------------------------------
TEST(AssignmentTest, huge_double_source) {
    constexpr auto rounded = [](double v) {
        error                                  ec{};
        id<"[0..100] 1 round_half_away"> x{5};
        x.on_error(ec) = v;
        return std::pair{x.to<int>(), ec};
    };
    static_assert(rounded(0x1p64).first == 5 && rounded(0x1p64).second == error::overflow);
    static_assert(rounded(1e300).second == error::overflow);
    static_assert(rounded(-1e300).second == error::overflow);

    constexpr auto wrap_of = [](double v) {
        error                     ec{};
        id<"[0..9] 1 wrap"> x{5};
        x.on_error(ec) = v;
        return std::pair{x.to<long>(), ec};
    };
    // wrap folds such a value exactly: 2^64 mod 10 (it reported overflow
    // before the exact fold).
    static_assert(wrap_of(0x1p64).first == 6 && wrap_of(0x1p64).second == error{});
    static_assert(wrap_of(0x1p62).first == static_cast<long>((1ull << 62) % 10));

    using third = id<"[0..1/3] 1/3 clamp">;
    static_assert(rational{third{1e300}} == rational{1, 3});
    static_assert(rational{third{-1e300}} == 0);

    constexpr id<"[0..10] 1/4"> x{1};
    static_assert(x < 18446744073709551616_q && x > -18446744073709551616_q && x < 1e300_q &&
                  !(x == 1e300_q));
    static_assert(conversion_overflows<id<"[0..10]">>(0x1p64));
    static_assert(!conversion_rounds<id<"[0..10]">>(0x1p64));

    // (A rational past 64 bits at run time is a precondition: the handler.)
    EXPECT_DEATH((void)rational{test::at_run_time(0x1p64)}, "2\\^64");
    EXPECT_EQ(rational{0x1p63}, rational{1ull << 63});
}

// += / -= / ++ on the full int64 range: the raw add must not overflow int64.
TEST(AssignmentTest, full_int64_grid_compound_ops) {
    constexpr std::uint64_t u64_max = std::numeric_limits<std::uint64_t>::max();
    constexpr std::int64_t  i64_min = std::numeric_limits<std::int64_t>::min();
    constexpr std::int64_t  i64_max = std::numeric_limits<std::int64_t>::max();
    using I64                       = id<key{grid{{i64_min, i64_max}, 1}}>;
    using I64W                      = id<key{grid{{i64_min, i64_max}, 1}, wrap}>;
    using I64C                      = id<key{grid{{i64_min, i64_max}, 1}, clamp}>;
    constexpr auto a                = [] {
        I64W x{i64_max};
        ++x;
        return x.raw();
    }();
    constexpr auto b = [] {
        I64W x{i64_min};
        --x;
        return x.raw();
    }();
    constexpr auto c = [] {
        I64C x{i64_max};
        ++x;
        return x.raw();
    }();
    constexpr auto d = [] {
        I64W x{i64_max};
        x += I64{5};
        return x.raw();
    }();
    constexpr auto e = [] {
        I64W x{i64_min};
        x -= I64{1};
        return x.raw();
    }();
    static_assert(a == i64_min && b == i64_max && c == i64_max && d == i64_min + 4 && e == i64_max);
    static_assert(I64W{u64_max} == -1);

    I64 y{i64_max};
    static_assert(!test::can_step<I64>);
    error ec{};
    y.on_error(ec) += 1_q;
    EXPECT_EQ(ec, error::overflow);
    EXPECT_EQ(y, i64_max);
}

// A value-raw source with Lower ≠ 0 mapped onto a coarser notch: the affine
// map read the raw (the value) as a 0-based offset.
TEST(AssignmentTest, value_raw_source_affine_mapping) {
    using R = id<"[-5..5]">; // int8 value raw
    using L = id<"[-6..6] 3 round_half_away">;
    static_assert(detail::integer_value_storage<R>);
    static_assert(rational{L{R{-5}}} == -6);
    static_assert(rational{L{R{-4}}} == -3);
    static_assert(rational{L{R{4}}} == 3);
    static_assert(rational{L{R{5}}} == 6);
    using LX = id<"[-6..6] 3 round_half_away">;
    static_assert(rational{LX{R{-5}}} == -6);

    L l{0};
    l = R{-2};
    EXPECT_EQ(rational{l}, -3);
}

// An exact value stores by its own rounding, not its double's: the double
// nearest to it may sit on a rounding boundary the exact value is not on
// (4096/961 · 2^48 is …523.388, its double …523.5, a tie).
TEST(AssignmentTest, store_rounds_the_exact_value_not_its_double) {
    using f48 = id<key{grid{{-8, 8}, per<(std::uint64_t{1} << 48)>}, round_half_away}>;
    const rational want{1199710202504523ull, std::int64_t{1} << 48};
    EXPECT_EQ((rational{f48{rational{4096, 961}}}), want);
    f48 a{0};
    a = rational{4096, 961};
    EXPECT_EQ(rational{a}, want);
    // A num source whose values are not doubles exactly takes the same route.
    using thirds = id<"[0..8] 1/961">;
    a            = thirds{rational{4096, 961}};
    EXPECT_EQ(rational{a}, want);

    // Directed modes: 1 + 2^-60 is above the grid point 1.0, its double is 1.0.
    using up   = id<"[0..2] 1/1024 round_ceil">;
    using down = id<"[0..2] 1/1024 round_floor">;
    const rational above{(std::uint64_t{1} << 60) + 1, std::int64_t{1} << 60};
    const rational below{(std::uint64_t{1} << 60) - 1, std::int64_t{1} << 60};
    EXPECT_EQ(rational{test::store<up>(above)}, (rational{1025, 1024}));
    EXPECT_EQ(rational{test::store<down>(below)}, (rational{1023, 1024}));
    EXPECT_EQ(rational{up{rational{1}}}, rational{1});
}

//---------------------------------------------------------------------------
// id::operator/= and operator%= (id/detail/core.hpp) with a num rhs
//---------------------------------------------------------------------------
// compound /= and %= with a rounding num rhs (run time)
TEST(AssignmentTest, compound_and_policy_handle_with_a_rounding_num) {
    // Integer division/modulo now flow through the num_like path; `round_toward_zero`
    // gives the same C++ trunc-toward-zero / dividend-signed-remainder semantics
    // the old raw-int compound assigns had.
    using sb = id<"[-100..100] round_toward_zero">;
    using d  = id<"[1..100]">; // a divisor without 0: /= and %= need no channel

    sb a{20};
    a /= d{3}; // integer division, truncates toward zero
    ASSERT_EQ(a, 6);

    sb n{-20};
    n /= d{3};
    ASSERT_EQ(n, -6);

    sb b{20};
    b %= d{7};
    ASSERT_EQ(b, 6);

    sb m{-20};
    m %= d{7};
    ASSERT_EQ(m, -6); // C++ remainder keeps the dividend's sign
}

//---------------------------------------------------------------------------
// a double store out of range under a reporting policy (the clamp/wrap arms
// are covered elsewhere; the range_fail arm was not).
//---------------------------------------------------------------------------
// double store out of range: checked policy
TEST(AssignmentTest, double_store_out_of_range_checked_policy) {
    using rbc = id<"[-1..1] 1/1024">;
    ASSERT_EQ(test::store_error<rbc>(test::at_run_time(5.0)), error::overflow); // out of range -> report
}

//---------------------------------------------------------------------------
// a num -> num store (assignment.hpp) on the rational
// (non-integer-mapping) path where the target offset is NEGATIVE, so
// raw_from_offset() is reached through the negated branch.
//---------------------------------------------------------------------------
// cross-grid conversion of a negative off-notch value
TEST(AssignmentTest, cross_grid_conversion_of_a_negative_off_notch_value) {
    // notch 1/2 source -> notch 1/3 target: Factor = 3/2 (non-integer mapping),
    // so the rational store path runs; the negative value drives the
    // negative-denominator branch.
    using src_t = id<"[-4..4] 1/2">;
    using dst_t = id<"[-4..4] 1/3 round_toward_zero">;

    src_t s{-1.5};
    dst_t d = s;
    // round_toward_zero truncates toward ZERO in value space (matching the scalar store
    // path and div_rounded): -1.5 on the 1/3 grid → -4/3. (Was -5/3 when the old
    // path truncated the non-negative offset — i.e. toward -inf in value space.)
    ASSERT_TRUE((static_cast<rational>(d) == rational{4, -3}));

    src_t s2{1.5};
    dst_t d2 = s2; // +1.5 toward zero → 4/3 (unchanged)
    ASSERT_TRUE((static_cast<rational>(d2) == rational{4u, 3}));
}

// round_to_lattice on a fine notch over a wide range: the notch index of
// 2^61 − 1 on a 1/8 grid is 2^64 − 8, past int64. It must round in place, not
// wrap to a negative index (it returned −1 when the index was narrowed to
// int64), and a result past the rational range is error::overflow.
TEST(AssignmentTest, round_to_lattice_keeps_notch_indices_past_int64) {
    using L       = id<key{grid{{0, 1ll << 61}, per<8>}}>;
    const auto v  = rational{(1ull << 61) - 1, 1};
    const auto nv = rational{(1ull << 61) - 1, -1};
    ASSERT_TRUE((*try_round_to_lattice<L, call_policy<round_half_even>>(v) == v));
    ASSERT_TRUE((*try_round_to_lattice<L, call_policy<round_floor>>(v) == v));
    ASSERT_TRUE((*try_round_to_lattice<L, call_policy<round_floor>>(nv) == nv));
    ASSERT_TRUE((*try_round_to_lattice<L, call_policy<round_ceil>>(nv) == nv));
    const auto off = rational{(1ull << 63) - 1, 4}; // a lattice point: index 2^64 − 2
    ASSERT_TRUE((*try_round_to_lattice<L, call_policy<round_half_away>>(off) == off));
    // ceil(uint64) on the 1/8 lattice is uint64 itself, but its index 8·uint64 is
    // past every rational: reported, not wrapped.
    ASSERT_TRUE((try_round_to_lattice<L, call_policy<round_ceil>>(rational{~0ull, 1}).error() == error::overflow));
}

// The unanchored branch (Lower 1/16 off the 1/8 notch's multiples): small
// values round onto {1/16 + k/8}; a far value whose index passes int64, and
// whose lattice neighbours pass the rational range, reports overflow instead
// of a wrapped index.
TEST(AssignmentTest, round_to_lattice_unanchored_rounds_and_reports_overflow) {
    using U = id<"[1/16..17/16] 1/8">;
    ASSERT_TRUE((*try_round_to_lattice<U, call_policy<round_floor>>(rational{5, 1}) == rational{79, 16}));
    ASSERT_TRUE((*try_round_to_lattice<U, call_policy<round_ceil>>(rational{5, 1}) == rational{81, 16}));
    ASSERT_TRUE((*try_round_to_lattice<U, call_policy<round_half_away>>(rational{5, -1}) == rational{81, -16}));
    ASSERT_TRUE(
        (*try_round_to_lattice<U, call_policy<round_half_even>>(rational{5, 1}) == rational{81, 16})); // index 40
    ASSERT_TRUE(
        (try_round_to_lattice<U, call_policy<round_floor>>(rational{(1ull << 61) - 1, 1}).error() == error::overflow));
}

// A value just past Upper rounding onto a 64-bit-raw grid whose span passes
// 2^64: its slot came from (v − Lower)/Notch in 64-bit rationals, unwrapped
// with .value(), and std::bad_expected_access escaped the store.
TEST(AssignmentTest, rounding_onto_a_span_past_two_to_the_64) {
    using wide_span = id<key{grid{{-(3_q * 0x1p62_q), 2_q * 0x1p62_q}, 4}, round_half_away}>;
    static_assert(sizeof(wide_span::raw_type) == 8);
    wide_span w{0};
    w = rational{(std::uint64_t{1} << 63) + 1}; // 2^63 + 1 rounds to Upper, 2^63
    EXPECT_TRUE(w == upper_of<wide_span>);
    w = rational{(std::uint64_t{1} << 63) - 1}; // in range: rounds to 2^63 too
    EXPECT_TRUE(w == upper_of<wide_span>);
    EXPECT_TRUE(conversion_rounds<wide_span>(rational{(std::uint64_t{1} << 63) + 1}));
    EXPECT_FALSE(conversion_overflows<wide_span>(rational{(std::uint64_t{1} << 63) + 1}));
}

// An anchored grid whose Lower/Notch passes int64 rounded the offset as if
// every value were positive and its own parity were the offset's: ties went
// up, toward zero went down, half_even picked odd value indices.
TEST(AssignmentTest, rounding_on_a_grid_whose_lower_index_passes_int64) {
    static constexpr grid R{{-3074457345618258603LL, -3074457345618258593LL}, per<3>}; // Lower/Notch = −2^63 − 1
    using halves  = id<key{grid{R.interval(), per<2>}}>;
    const auto at = []<policy_flag F>(std::integral_constant<policy_flag, F>, int raw) {
        return id<key{R, F}>{halves::from_raw(test::at_run_time(raw), unsafe)}.raw();
    };
    using std::integral_constant;
    EXPECT_EQ(at(integral_constant<policy_flag, round_half_away>{}, 1), 1); // a tie, away from zero
    EXPECT_EQ(at(integral_constant<policy_flag, round_toward_zero>{}, 1), 2);
    EXPECT_EQ(at(integral_constant<policy_flag, round_half_even>{}, 1), 1); // value index −2^63 is even
    EXPECT_EQ(at(integral_constant<policy_flag, round_floor>{}, 1), 1);
    EXPECT_EQ(at(integral_constant<policy_flag, round_ceil>{}, 1), 2);
    EXPECT_EQ(at(integral_constant<policy_flag, round_half_away>{}, 3), 4);
    static_assert(id<key{R, round_toward_zero}>{halves::from_raw(3, unsafe)}.raw() == 5);
}

// An unanchored grid whose −Lower/Notch is no 64-bit rational (2^-32 over a
// notch of 2^31 + 1): a store that rounds did not compile.
TEST(AssignmentTest, rounding_on_an_unanchored_grid_past_the_64_bit_lower_index) {
    constexpr grid G{{-0x1p-32_g, -0x1p-32_g + 2147483649_g}, 2147483649};
    using nearest = id<key{G, round_half_away}>;
    using to_zero = id<key{G, round_toward_zero}>;
    static_assert(nearest::try_make(0.25)->raw() == 0 && nearest::try_make(-0x1p-33)->raw() == 0);
    static_assert(to_zero::try_make(-0x1p-33)->raw() == 1); // below zero: up, toward it
    EXPECT_EQ(to_zero::try_make(test::at_run_time(-0x1p-33))->raw(), 1);
    EXPECT_EQ(to_zero::try_make(test::at_run_time(0.25))->raw(), 0);
}

} // namespace pinned_tests

// Arms no other test reaches, found by the reachability audit (gcov and an
// `if constexpr` probe over the suite).
namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// A non-negative rational is past an all-negative grid.
TEST(AssignmentArmTest, non_negative_rational_into_a_negative_grid) {
    EXPECT_EQ((id<"[-10..-1]">::try_make(rational{test::at_run_time(1), 3}).error()), error::overflow);
}

// A wide grid: NaN, and ±∞ without clamp, are not_finite; clamp saturates
// ±∞. (A run-time double needs a report channel, so a clamp hook alone takes
// none.)
TEST(AssignmentArmTest, non_finite_doubles_into_a_wide_grid) {
    using W = id<"[0..1180591620717411303424]">; // 2^70
    static_assert(detail::wide_valued<W>);
    const double inf = test::at_run_time(std::numeric_limits<double>::infinity());
    EXPECT_EQ(W::try_make(test::at_run_time(std::numeric_limits<double>::quiet_NaN())).error(), error::not_finite);
    EXPECT_EQ(W::try_make(inf).error(), error::not_finite);
    id<"[0..1180591620717411303424] clamp"> c{5};
    error                                        ec{};
    c.on_error(ec) = -inf;
    EXPECT_TRUE(c == 0 && ec == error{});
}

// wrap onto a continuous grid folds far values exactly.
TEST(AssignmentArmTest, wrap_of_far_values_onto_a_continuous_grid) {
    using C = id<"[0..1] <10> wrap">;
    EXPECT_EQ(C::try_make(test::at_run_time(0x1p70)), C{0});
    using D        = id<"[1/7..5/3] <21> wrap|round_half_away">; // a period of 32/21
    const auto far = std::numeric_limits<std::int64_t>::max();
    EXPECT_EQ(D::try_make(test::at_run_time(far)), (D{rational{11, 21}}));
    EXPECT_EQ(D::try_make(test::at_run_time(std::numeric_limits<std::int64_t>::min())), (D{rational{32, 21}}));
}

// An integer whose distance to Lower passes int64 folded by the wrong period.
TEST(AssignmentArmTest, wrap_of_far_integers_onto_a_fraction_of_one) {
    using T = id<"[-10..10] 1/10">; // a period of 20.1
    EXPECT_EQ((T{test::at_run_time(std::numeric_limits<std::int64_t>::max()), wrap}), T{-5.9_q});
    using Big = id<"[-9223372036854775808..9223372036854775807]">;
    for (const std::int64_t n : {std::numeric_limits<std::int64_t>::max(), std::numeric_limits<std::int64_t>::max() - 9,
                                 std::numeric_limits<std::int64_t>::min(), std::numeric_limits<std::int64_t>::min() + 7})
        EXPECT_EQ((T{n, wrap}), (T{Big{n}, wrap})) << n;
}

// A value inside a large range stays itself under wrap: the source's raw does not start at 0, and its notch is no 1.
TEST(AssignmentArmTest, wrap_leaves_values_inside_a_large_range) {
    const auto check = []<class S, class T>(std::type_identity<S>, std::type_identity<T>) {
        for (std::int64_t i = 0; S::from_step(i); ++i) {
            const S s = S::from_step(i).value();
            if (s < 0)
                continue;
            EXPECT_EQ((T{s, wrap | round_floor}), (T{s, clamp | round_floor})) << s;
            EXPECT_EQ((T{s, wrap | round_ceil}), (T{s, clamp | round_ceil})) << s;
            EXPECT_EQ((T{s, wrap | round_half_even}), (T{s, clamp | round_half_even})) << s;
        }
    };
    using S = id<"[-1..1] 1/64">;
    check(std::type_identity<S>{}, std::type_identity<id<"[0..18446744073709551615]">>{});
    check(std::type_identity<S>{}, std::type_identity<id<"[0..9223372036854775807]">>{});
    check(std::type_identity<S>{}, std::type_identity<id<"[0..4611686018427387904]">>{});
    check(std::type_identity<id<"[-3..2] 1/32">>{}, std::type_identity<id<"[-5..9223372036854775807]">>{});
}

// on_clamp's overshoot keeps the source's storage: a 64-bit rational for a
// bounded continuous source, the one value for a point.
TEST(AssignmentArmTest, clamp_overshoot_of_a_continuous_and_a_point_source) {
    using S = id<"[0..10] <100>">;
    id<"[0..5] <100> clamp"> c{0};
    rational                                      over{0};
    c.on_clamp([&](auto&, auto o) {
        static_assert(std::is_same_v<detail::raw_t<decltype(o)>, rational>);
        over = rational{o};
    }) = test::store<S>(rational{test::at_run_time(13), 2});
    EXPECT_TRUE((c == 5 && over == rational{3, 2}));

    id<"[5..5] clamp"> p{5};
    p.on_clamp([&](auto&, auto o) {
        static_assert(detail::point_storage<decltype(o)>);
        over = rational{o};
    }) = 7_q;
    EXPECT_TRUE((p == 5 && over == 2));
}

// A point stores a run-time double of its value.
TEST(AssignmentArmTest, point_from_a_run_time_double) {
    id<"[5..5]"> p;
    p = test::store<id<"[5..5]">>(test::at_run_time(5.0));
    EXPECT_TRUE(p == 5);
    EXPECT_EQ((id<"[5..5]">::try_make(test::at_run_time(4.0)).error()), error::overflow);
}

// An exact value past 64 bits off a bounded continuous grid's bound, folded
// by wrap, is off the grid; so is an off-notch value folded onto a wide grid
// without rounding.
TEST(AssignmentArmTest, wrap_of_an_exact_value_off_the_grid) {
    using F = id<"[0..2] <1180591620717411303424>">; // bound 2^70
    static_assert(detail::fraction_storage<F>);
    const F f = *parse_exact<F>("1180591620717411303425/1180591620717411303424"); // 1 + 2^-70
    EXPECT_EQ((id<"[0..1] <10> wrap">::try_make(f).error()), error::rounding_error);
    EXPECT_EQ((parse<id<"[0..1180591620717411303424] wrap">>("2361183241434822606848.5").error()),
              error::rounding_error); // 2^71 + 1/2
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// round_half_even onto a bound: a tie goes to the even numerator (1/4 → 0),
// else the smaller denominator (3/4 → 1).
TEST(AssignmentArmTest, half_even_tie_onto_a_bound) {
    using C = id<"[0..1] <2> round_half_even">;
    EXPECT_TRUE((test::store<C>(rational{test::at_run_time(1), 4}) == 0));
    EXPECT_TRUE((test::store<C>(rational{test::at_run_time(3), 4}) == 1));
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// A fraction raw past 64 bits rounds an exact value off its bound onto it
// (1/(2^71 + 1) → 0 on the bound 2^70).
TEST(AssignmentArmTest, fraction_raw_rounds_onto_its_bound) {
    using F = id<"[0..2] <1180591620717411303424> round_half_away">;
    EXPECT_TRUE((*parse<F>("1/2361183241434822606849") == 0));
}

// A double finer than 2^-62 past a notch-0 point reports overflow.
TEST(AssignmentArmTest, fine_double_past_a_point) {
    EXPECT_EQ((id<"[5]">::try_make(test::at_run_time(0x1p-70)).error()), error::overflow);
}

// The raw mapping 7/5 · raw past 64 bits takes the exact store; a value just
// off a bound that rounds past it (16/15 → 10/9) is out of range.
TEST(AssignmentArmTest, raw_mapping_past_64_bits_and_rounding_past_a_limit) {
    using L   = id<"[0..1152921504606846976] 1/7 round_half_away">; // [0, 2^60] by 1/7
    using R   = id<"[0..1152921504606846976] 1/5">;
    const R r = R::from_step(5764607523034234879_q); // 2^60 − 1/5
    EXPECT_TRUE((L{r} == L{rational{5764607523034234879u, 5}}));
    using C = id<"[0..1] <10> round_half_away">;
    EXPECT_EQ(C::try_make(rational{test::at_run_time(16), 15}).error(), error::overflow);
}
} // namespace reached_arms_tests

// x /= y rounds once: it is the store of the exact quotient, also where the grid has other steps than the integers
// (10 / 4 onto {0, 2, 4, ...} was 4, by way of 3) or does not hold the multiples of its notch.
template <q::key T, q::key D>
void check_divide_and_store() {
    using X          = q::id<T>;
    using Y          = q::id<D>;
    const auto check = [](const X& x, const Y& y, auto flags) {
        const auto want = X::try_make(x / y, flags);
        X          a{x}, b{x};
        q::error   ec{};
        a.on_error(ec, flags) /= y;
        ASSERT_EQ(ec, want ? q::error{} : want.error()) << x << " / " << y;
        ASSERT_EQ(a, want.value_or(x)) << x << " / " << y;
        b.with(flags | q::clamp) /= y;
        ASSERT_EQ(b, X::try_make(x / y, flags | q::clamp).value()) << x << " / " << y;
        q::id<q::key{q::grid_of<X>, q::policy_flag(flags | q::clamp)}> c{x};
        c /= y;
        ASSERT_EQ(c, b) << x << " / " << y;
    };
    for (const X x : q::values<X>)
        for (const Y y : q::values<Y>) {
            check(x, y, q::round_half_away);
            check(x, y, q::round_half_even);
            check(x, y, q::round_floor);
            check(x, y, q::round_ceil);
            check(x, y, q::round_toward_zero);
        }
}
TEST(AssignmentTest, divide_and_store_rounds_once) {
    check_divide_and_store<"[0..100] 2", "[1..10]">();
    check_divide_and_store<"[-70..70] 7", "[-9..-1]">();
    check_divide_and_store<"[0.5..10.5] 1", "[1..10]">();
    check_divide_and_store<"[-7/3..11/3] 2/3", "[1/2..5] 1/2">();
    check_divide_and_store<"[-10..10] 1/4", "[1/4..5] 1/4">();
    check_divide_and_store<"[-20..20]", "[1..9]">();
    check_divide_and_store<"[10..90] 20", "[1/3..2] 1/3">();
}
