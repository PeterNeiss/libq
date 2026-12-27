// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Policies and their hooks: one-shot policies and the policy handles
// (x.with(F)), the actions on_clamp/on_wrap/on_error, the error
// handler and the error vocabulary.

#include <q/id.hpp>
#include <q/id/arithmetic.hpp>
#include <q/id/casts.hpp>
#include <q/id/detail/numbers.hpp>
#include <q/id/detail/rational.hpp>
#include <q/id/formats.hpp>
#include <q/id/grid.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/math.hpp>

#include <gtest/gtest.h>

#include <array>
#include <atomic>
#include <cfloat>
#include <cmath>
#include <cstdint>
#include <expected>
#include <limits>
#include <random>
#include <ranges>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <type_traits>
#include <utility>
#include <vector>

#include "support.hpp"

// policy_actions
namespace policy_actions_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// clamp policy on assignment
// A character and a bool are no numbers: '5' is 53. int8_t and uint8_t, character types to C++, are.
template <class T, class A>
concept stores = std::constructible_from<T, A> || std::assignable_from<T&, A> || requires(A a) { T::try_make(a); };
template <class T, class A>
concept compares = requires(const T& x, A a) { x == a; } || requires(const T& x, A a) { x < a; };
template <class T, class A>
concept steps_by = requires(T& x, A a) { x += a; };
TEST(PolicyTest, a_character_or_a_bool_is_no_number) {
    using T = id<"[-128..1000] clamp">;
    using B = id<"[0..1]">;
    [&]<class... A>(std::type_identity<A>...) {
        static_assert(((!stores<T, A> && !compares<T, A> && !steps_by<T, A> && !stores<B, A>) && ...));
        static_assert((!std::constructible_from<T, A, decltype(clamp)> && ...));
    }(std::type_identity<bool>{}, std::type_identity<char>{}, std::type_identity<wchar_t>{},
      std::type_identity<char8_t>{}, std::type_identity<char16_t>{}, std::type_identity<char32_t>{});
    [&]<class... A>(std::type_identity<A>...) {
        static_assert(((stores<T, A> && compares<T, A> && steps_by<T, A>) && ...));
    }(std::type_identity<std::int8_t>{}, std::type_identity<std::uint8_t>{}, std::type_identity<short>{},
      std::type_identity<unsigned long long>{});
    static_assert(std::is_same_v<decltype(B{1}.to<bool>()), bool>); // out of a num, a bool is a target
    EXPECT_TRUE(B{1}.to<bool>());
}

// The flags of one store replace the type's own of their kind, whatever the form of the store:
// the constructor, with, try_make, on_error, parse and to.
TEST(PolicyFlagTest, a_stores_flags_replace_the_types) {
    using floor_t = id<"[0..9] round_floor">;
    using clamp_t = id<"[0..9] clamp">;
    using wrap_t  = id<"[0..9] wrap">;
    volatile double v = 3.5;
    volatile int    n = 12;
    error           ec{};

    floor_t x{0};
    EXPECT_TRUE((floor_t{3.5_q, round_ceil} == 4));
    x.with(round_ceil) = 3.5_q;
    EXPECT_TRUE(x == 4);
    x = floor_t{0};
    x.on_error(ec, round_ceil) = double(v);
    EXPECT_TRUE(x == 4 && ec == error{});
    x.with(round_ceil) /= 3_q; // 4/3
    EXPECT_TRUE(x == 2);
    EXPECT_TRUE(*floor_t::try_make(double(v), round_ceil) == 4 && *floor_t::try_make(double(v)) == 3);
    EXPECT_TRUE(*floor_t::try_make(double(v), make_policy<round_ceil>()) == 4);
    EXPECT_TRUE(*parse<floor_t>("3.5", round_ceil) == 4 && *parse<floor_t>("3.5") == 3);
    EXPECT_EQ((id<"[0..9] 1/2 round_floor">{3.5}.to<int>(round_ceil)), 4);
    x.with(clamp) = 12.5_q; // the type still rounds
    EXPECT_TRUE(x == 9);

    clamp_t c{0};
    EXPECT_TRUE((clamp_t{int(n), wrap} == 2));
    c.with(wrap) = int(n);
    EXPECT_TRUE(c == 2);
    EXPECT_TRUE(*clamp_t::try_make(int(n), wrap) == 2 && *clamp_t::try_make(int(n)) == 9);
    EXPECT_TRUE(*parse<clamp_t>("12", wrap) == 2);
    int carries = 0;
    c.on_wrap([&](auto&, auto carry) { carries += carry.template to<int>(); }) = 25_q;
    EXPECT_TRUE(c == 5 && carries == 2); // a hook names its handling too
    wrap_t w{0};
    w.with(clamp) = int(n);
    EXPECT_TRUE(w == 9);
    EXPECT_TRUE(*wrap_t::try_make(int(n), clamp) == 9);

    // Read out into another type: the call's flags, then the target's, then those the operands shared.
    id<"[0..100] 1/4 round_floor"> source{3.25};
    const id<"[0..100] round_ceil">      up = source.with(clamp);
    EXPECT_TRUE(up == 4);

    // sum takes a flag for its store.
    const std::array<id<"[0..9]">, 3> r{id<"[0..9]">{9}, id<"[0..9]">{8}, id<"[0..9]">{7}};
    EXPECT_TRUE(sum<id<"[0..9]">>(r, clamp) == 9 && sum<clamp_t>(r, wrap) == 4);
    static_assert(std::same_as<decltype(sum<id<"[0..9]">>(r, clamp)), id<"[0..9]">>);
    EXPECT_EQ(sum<id<"[0..9]">>(r).error(), error::overflow);
}

// `checked` has no bits of its own: a set has it when it does not name unsafe.
TEST(PolicyFlagTest, checked_is_every_policy_without_unsafe) {
    static_assert(has_flag(checked, checked) && has_flag(clamp | round_floor, checked));
    static_assert(!has_flag(unsafe, checked) && !has_flag(unsafe | round_floor, checked));
    static_assert(has_flag(policy_of<id<"[0..9] wrap">>, checked));
    static_assert(!has_flag(policy_of<id<"[0..9] unsafe">>, checked));
    static_assert(has_flag(clamp | round_floor, round_floor) && !has_flag(clamp, round_floor));
}

TEST(PolicyActionsTest, clamp_policy_on_assignment) {
    using pct = id<"[0..100] clamp">;
    pct over{150};
    ASSERT_EQ(over, 100);

    pct under{-5};
    ASSERT_EQ(under, 0);

    pct ok{50};
    ASSERT_EQ(ok, 50);

    // compound +
    pct a{90};
    a += id<"[0..100]">{20};
    ASSERT_EQ(a, 100);
}

// wrap policy on assignment
TEST(PolicyActionsTest, wrap_policy_on_assignment) {
    using angle = id<"[0..359] wrap">;
    angle a{370};
    ASSERT_EQ(a, 10);
    angle b{-10};
    ASSERT_EQ(b, 350);
    angle c{360};
    ASSERT_EQ(c, 0);
    angle d{180};
    ASSERT_EQ(d, 180);
}

// try_make on fixed-point grids
TEST(PolicyActionsTest, try_make_on_fixed_point_grids) {
    {
        SCOPED_TRACE("Q8.8 (notch 1/256) — try_make + in-place ++");
        using fp = id<key{grid{{0, 255}, 1.0 / 256}}>;
        static_assert(sizeof(fp) == 2);

        // notch-aligned in-range value
        auto ok = fp::try_make(42.5);
        ASSERT_TRUE(ok.has_value());
        ASSERT_TRUE(ok->to<double>() == 42.5);

        // out-of-range produces error::overflow
        auto high = fp::try_make(300.0);
        ASSERT_FALSE(high.has_value());
        ASSERT_EQ(high.error(), error::overflow);

        auto low = fp::try_make(-0.5);
        ASSERT_FALSE(low.has_value());

        // ++ may step past the upper bound: it names a channel
        static_assert(!test::can_step<fp>);
        fp    top = fp::try_make(255.0).value();
        error ec{};
        top.on_error(ec) += id<key{grid{notch_of<fp>}}>::from_raw({}, unsafe);
        ASSERT_EQ(ec, error::overflow);
    }

    {
        SCOPED_TRACE("half-step (notch 0.5) — uint8 storage");
        using sensor = id<"[0..50] 0.5">;
        static_assert(sizeof(sensor) == 1);

        auto s = sensor::try_make(23.5);
        ASSERT_TRUE(s.has_value());
        ASSERT_TRUE(s->to<double>() == 23.5);

        ASSERT_FALSE(sensor::try_make(50.5).has_value());
        ASSERT_FALSE(sensor::try_make(-1.0).has_value());
    }

    {
        SCOPED_TRACE("signed Q1.14 (notch 1/16384) — uint16 storage");
        using sample = id<"[-1..1] 1/16384 round_half_away">;
        static_assert(sizeof(sample) == 2);

        auto s = sample::try_make(0.5);
        ASSERT_TRUE(s.has_value());
        ASSERT_EQ(to<double>(*s), 0.5);

        ASSERT_FALSE(sample::try_make(1.5).has_value());
        ASSERT_FALSE(sample::try_make(-1.25).has_value());

        // boundaries ±1 are inclusive
        ASSERT_TRUE(sample::try_make(1.0).has_value());
        ASSERT_TRUE(sample::try_make(-1.0).has_value());
    }

    {
        SCOPED_TRACE("Q16.16 (notch 1/65536) — uint32 storage");
        using fp = id<"[0..65535] 1/65536">;
        static_assert(sizeof(fp) == 4);

        auto v = fp::try_make(1000.125);
        ASSERT_TRUE(v.has_value());
        ASSERT_TRUE(v->to<double>() == 1000.125);

        ASSERT_FALSE(fp::try_make(-0.001).has_value());
        ASSERT_FALSE(fp::try_make(70000.0).has_value());
    }
}

// on_wrap action receives num& and carry
TEST(PolicyActionsTest, on_wrap_action_receives_num_and_carry) {
    using sec = id<"[0..59] wrap">;
    sec          s{0};
    std::int64_t carry = 0;
    s.on_wrap([&](auto& self, auto c) {
        carry = to<std::int64_t>(c);
        (void)self;
    })                 = 65;
    ASSERT_EQ(s, 5);
    ASSERT_EQ(carry, 1);

    // handler may override the wrapped value
    sec s2{0};
    s2.on_wrap([](auto& self, auto c) {
        if (c > 0)
            self = 0;
    }) = 65;
    ASSERT_EQ(s2, 0);
}

// on_wrap carry is a num for a num RHS
TEST(PolicyActionsTest, on_wrap_carry_is_a_num_for_a_num_rhs) {
    // A num_like RHS routes the wrap through num arithmetic, so the carry is a
    // id<key{excess-grid}>. `carry + 0_q` is num+num (compiles only for a num;
    // an int64 carry would hit the grid-less-scalar guidance overload).
    using w10 = id<"[0..9] wrap">; // wraps at 10
    w10            x{8};
    id<"[0..5]"> add{4}; // num RHS
    std::int64_t   carry_val = -99;
    x.on_wrap([&](auto&, auto carry) { carry_val = to<std::int64_t>(carry + 0_q); }) += add;
    ASSERT_EQ(x, 2);         // 8 + 4 = 12 -> 12 mod 10
    ASSERT_EQ(carry_val, 1); // floor(12 / 10)

    // Fractional grid (notch 1/2) exercises the rational wrap path; the carry is
    // still a num (range = 3 + 0.5 = 3.5).
    using pos = id<"[0..3] 1/2 wrap">;
    pos                      p{2.5};
    id<"[0..2] 1/2"> fadd{1.5};
    std::int64_t             fcarry = -99;
    p.on_wrap([&](auto&, auto carry) { fcarry = to<std::int64_t>(carry + 0_q); }) += fadd;
    ASSERT_TRUE((p == 0.5_q));      // 2.5 + 1.5 = 4.0 -> 4.0 - 3.5 = 0.5
    ASSERT_EQ(fcarry, 1);           // floor(4.0 / 3.5)
}

// on_clamp action receives overshoot
TEST(PolicyActionsTest, on_clamp_action_receives_overshoot) {
    using u100 = id<"[0..100]">;
    u100         x{0};
    std::int64_t overshoot = 0;
    x.on_clamp([&](auto& self, auto over) {
        overshoot = to<std::int64_t>(over); // a num for every source
        (void)self;
    })                     = 150;
    ASSERT_EQ(x, 100);
    ASSERT_EQ(overshoot, 50);
}

// on_clamp overshoot is a num for a num RHS
TEST(PolicyActionsTest, on_clamp_overshoot_is_a_num_for_a_num_rhs) {
    // A num_like RHS routes clamp through num arithmetic, so the overshoot is a
    // id<key{grid_of<R> - grid_of<L>}>, read with to<std::int64_t>() (it would not compile
    // against a raw expected<rational>).
    using c100 = id<"[0..100] clamp">;
    c100             x{0};
    id<"[0..200]"> v{150}; // overlaps [0,100], runtime out of range
    std::int64_t     ov                                                = 0;
    x.on_clamp([&](auto&, auto over) { ov = to<std::int64_t>(over); }) = v;
    ASSERT_EQ(x, 100);
    ASSERT_EQ(ov, 50); // overshoot 150 - 100
}

// on_error action receives code and message
TEST(PolicyActionsTest, on_error_action_receives_code_and_message) {
    using c100 = id<"[0..100]">;
    c100 e{50};
    bool fired = false;
    e.on_error([&](auto& self, error code, std::string_view msg) {
        fired = (code == error::overflow) && !msg.empty();
        self  = 0;
    })         = 200;
    ASSERT_TRUE(fired);
    ASSERT_EQ(e, 0);
}

// A hook on a compound op: the sum overshoots the target, and the store back
// fires on_clamp.
TEST(PolicyActionsTest, compound_op_fires_on_clamp_on_the_store_back) {
    using c100 = id<"[0..100]">;
    c100         b{50};
    bool         cl   = false;
    std::int64_t over = 0;
    b.on_clamp([&](auto&, auto o) {
        cl   = true;
        over = to<std::int64_t>(o);
    }) += 200_q; // 50+200=250 overshoots [0,100]
    ASSERT_TRUE(cl);
    ASSERT_EQ(over, 150);
    ASSERT_EQ(b, 100);
}

// The free functions take a policy or an error&, no hook: a zero divisor is in
// the result, as for `/` (on_clamp / on_wrap / on_error are rejected, see
// fail/arith_unused_action).
TEST(PolicyActionsTest, free_div_and_mod_return_a_zero_divisor) {
    using c100   = id<"[0..100]">;
    using u100ic = id<"[0..100] round_toward_zero">;
    c100 d{50}, z{0};
    auto q = div(d, z, make_policy<round_half_away>());
    ASSERT_FALSE(q.has_value());
    ASSERT_EQ(q.error(), error::division_by_zero);
    u100ic l{7}, r{0};
    auto   m = mod(l, r);
    ASSERT_FALSE(m.has_value());
    ASSERT_EQ(m.error(), error::division_by_zero);
}

// A compound op whose exact result is off the grid fails like a store:
// on_error takes it, and the value is unchanged.
TEST(PolicyActionsTest, compound_store_failure_reaches_on_error) {
    using frac = id<key{grid{{0, 1}, max_denominator{std::int64_t{1} << 62}}}>;
    frac  f{rational{1, (std::int64_t{1} << 62) - 1}};
    error seen{};
    f.on_error([&](auto&, error c, const char*) { seen = c; }) += frac{rational{1, (std::int64_t{1} << 62) - 3}};
    ASSERT_EQ(seen, error::rounding_error); // the sum's denominator passes the bound
    ASSERT_EQ(f, (rational{1, (std::int64_t{1} << 62) - 1}));
}

// free-fn div with q::error& sets ec on div/0 / success path leaves ec clear
TEST(PolicyActionsTest, free_fn_div_with_an_error_ref_sets_ec_on_div_0__success_path_leaves_ec_clear) {
    using c100 = id<"[0..100]">;
    q::error   ec{};
    auto       q = div(c100{10}, c100{0}, ec);
    ASSERT_EQ(ec, error::division_by_zero);
    ASSERT_FALSE(q.has_value());

    {
        SCOPED_TRACE("success path leaves ec clear");
        q::error   ec2{};
        auto       r = div(c100{10}, c100{2}, ec2);
        ASSERT_EQ(ec2, error{});
        ASSERT_TRUE(r.has_value());
    }
}

// free-fn mod with q::error& sets ec on div/0
TEST(PolicyActionsTest, free_fn_mod_with_an_error_ref_sets_ec_on_div_0) {
    using u100ic = id<"[0..100] round_toward_zero">;
    q::error   ec{};
    auto       m = mod(u100ic{7}, u100ic{0}, ec);
    ASSERT_EQ(ec, error::division_by_zero);
    ASSERT_FALSE(m.has_value());
}

// free-fn div with q::error& compiles and leaves it clear on success
TEST(PolicyActionsTest, free_fn_div_with_an_error_ref_is_clear_on_success) {
    using c100 = id<"[0..100]">;
    q::error   ec{};
    const auto quotient = div(c100{40}, c100{50}, ec);
    ASSERT_EQ(ec, error{});
    ASSERT_TRUE(*quotient == 0.8_q);

    // SFINAE: the ec form must bind for div and mod.
    static_assert(requires(c100 x, c100 y, q::error& e) { div(x, y, e); });
    static_assert(requires(c100 x, c100 y, q::error& e) { mod(x, y, e); });
}

// no-arg div on div/0 returns an error without throwing
TEST(PolicyActionsTest, no_arg_div_on_div_0_returns_error_without_throwing) {
    // Regression guard for fix 1b's empty_ref/error_ref gate: the no-arg form
    // must NOT throw on div/0 — it should return error::division_by_zero.
    using c100 = id<"[0..100]">;
    ASSERT_NO_THROW((void)([] {
        auto q = div(c100{10}, c100{0});
        ASSERT_FALSE(q.has_value());
        ASSERT_EQ(q.error(), error::division_by_zero);
    }()));
}

// on_error catches rounding_error on float assignment
TEST(PolicyActionsTest, on_error_catches_rounding_error_on_float_assignment) {
    using coarse = id<"[0..10] 2">; // notch 2: 3.0 doesn't land
    coarse c{0};
    error  seen{};
    bool   fired = false;
    c.on_error([&](auto& self, error code, std::string_view) {
        fired = true;
        seen  = code;
        self  = 4; // recover to a valid notch value
    })           = 3.0;
    ASSERT_TRUE(fired);
    ASSERT_EQ(seen, error::rounding_error);
    ASSERT_EQ(c, 4);
}

// on_error(ec) catches rounding_error on float assignment
TEST(PolicyActionsTest, policy_ec_catches_rounding_error_on_float_assignment) {
    using coarse = id<"[0..10] 2">;
    coarse     c{0};
    q::error   ec{};
    c.on_error(ec) = 3.0;
    ASSERT_EQ(ec, error::rounding_error);
}

// The on_wrap carry is a num for every source kind, so it adds straight
// into another num; an `int64` callback parameter still binds.
TEST(PolicyActionsTest, on_wrap_carry_is_a_num_for_every_source) {
    using sec = id<"[0..59] wrap">;
    using min = id<"[0..59] clamp">; // (the carries stay in range)
    auto run  = [](auto src) {
        sec seconds{0};
        min minutes{0};
        seconds.on_wrap([&](auto&, auto carry) {
            static_assert(num_like<decltype(carry)>);
            minutes += carry;
        }) = src;
        EXPECT_EQ(seconds, 5);
        EXPECT_EQ(minutes, 2);
    };
    run(125);
    run(std::uint8_t{125});
    run(125_q);
    {
        // A double: a constant (a run-time one needs a report channel).
        sec seconds{0};
        min minutes{0};
        seconds.on_wrap([&](auto&, auto carry) {
            static_assert(num_like<decltype(carry)>);
            minutes += carry;
        }) = 125.0;
        EXPECT_EQ(seconds, 5);
        EXPECT_EQ(minutes, 2);
    }

    // An integer source's carry grid comes from its type's limits.
    sec s{0};
    s.on_wrap([](auto&, auto carry) {
        static_assert(grid_of<decltype(carry)> == grid{-3, 2}); // signed char into {0, 59}
    }) = static_cast<signed char>(5);

    std::int64_t c                                             = 0;
    s.on_wrap([&](auto&, auto k) { c = to<std::int64_t>(k); }) = 130;
    EXPECT_EQ(c, 2);
}

// The on_clamp overshoot is a num for every source kind, as the wrap carry
// is: the source minus the limit, exactly. Its grid holds every value of the
// source kind minus either limit.
TEST(PolicyActionsTest, on_clamp_overshoot_is_a_num_for_every_source) {
    using pct = id<"[0..100]">;
    auto run  = [](auto src, std::int64_t expected) {
        pct          x{0};
        std::int64_t got = -1;
        x.on_clamp([&](auto&, auto over) {
            static_assert(num_like<decltype(over)>);
            got = test::unwrap(to<std::int64_t>(over));
        })               = src;
        EXPECT_EQ(x, 100);
        EXPECT_EQ(got, expected);
    };
    run(150, 50);
    run(std::uint8_t{200}, 100);
    run(150_q, 50);
    // A double or a rational: a constant (a run-time one needs a report channel).
    for (const auto store :
         {+[](pct& x, std::int64_t& got) {
              x.on_clamp([&](auto&, auto over) { got = test::unwrap(to<std::int64_t>(over)); }) = 150.0;
          },
          +[](pct& x, std::int64_t& got) {
              x.on_clamp([&](auto&, auto over) { got = test::unwrap(to<std::int64_t>(over)); }) = rational{150};
          }}) {
        pct          x{0};
        std::int64_t got = -1;
        store(x, got);
        EXPECT_EQ(x, 100);
        EXPECT_EQ(got, 50);
    }

    // An integer source's overshoot grid is its type's limits minus the limits.
    pct y{0};
    y.on_clamp([](auto&, auto over) {
        static_assert(grid_of<decltype(over)> == grid{-100, 255}); // uint8_t into {0, 100}
    }) = std::uint8_t{101};

    // Below the range the overshoot is negative; it keeps the source's fraction.
    using q4 = id<"[0..10] 1/4">;
    q4   f{0};
    bool exact                                                      = false;
    f.on_clamp([&](auto&, auto over) { exact = over == 2.25_q; }) = 12.25;
    EXPECT_EQ(f, 10);
    EXPECT_TRUE(exact);
    f.on_clamp([&](auto&, auto over) { exact = over == -0.5_q; }) = -0.5;
    EXPECT_EQ(f, 0);
    EXPECT_TRUE(exact);
}

// The overshoot is exact for every source: a double's fraction below the
// target's notch, a rational's, a long double's past a double's precision, and
// a double past the int64 range. ±∞ reports the overshoot grid's end.
TEST(PolicyActionsTest, on_clamp_overshoot_is_exact) {
    using pct = id<"[0..100]">;
    pct  x{0};
    bool exact = false;
    // 150.7 is not 1507/10 in binary: the overshoot is the double minus 100.
    x.on_clamp([&](auto&, auto over) { exact = over == id<"[0..64] 0x1p-45">{150.7 - 100.0}; }) = 150.7;
    EXPECT_TRUE(exact);

    id<"[0..100] round_half_away"> r{0};
    r.on_clamp([&](auto&, auto over) { exact = over == id<"[0..64] 1/6">{rational{301, 6}}; }) =
        rational{901, 6};
    EXPECT_TRUE(exact);

    if constexpr (std::numeric_limits<long double>::digits > 53) {
        constexpr long double ld = 150.25L + 0x1p-55L; // past a double's precision at 150
        x.on_clamp([&](auto&, auto over) { exact = over == id<"[0..64] 0x1p-55">{50.25L + 0x1p-55L}; }) = ld;
        EXPECT_TRUE(exact);
    }

    using wide = id<"[-0x1p70..0x1p70] <3>">;
    wide w{0};
    w.on_clamp([&](auto&, auto over) { exact = over == id<"[-0x1p71..0]">{-0x1p70}; }) = -0x1p71;
    EXPECT_TRUE(exact);

    x.on_clamp([&](auto&, auto over) { exact = over == std::cw<upper_of<decltype(over)>>; }) =
        std::numeric_limits<double>::infinity();
    EXPECT_TRUE(exact);
    EXPECT_EQ(x, 100);
    x.on_clamp([&](auto&, auto over) { exact = over == std::cw<lower_of<decltype(over)>>; }) =
        -std::numeric_limits<double>::infinity();
    EXPECT_TRUE(exact);
    EXPECT_EQ(x, 0);
}
} // namespace policy_actions_tests

// with_methods
namespace with_methods_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

//---------------------------------------------------------------------------
// with(clamp)
//---------------------------------------------------------------------------
// with(clamp): integer rhs, both directions
TEST(PolicyHandleTest, clamp_integer_rhs_both_directions) {
    using u100 = id<"[0..100]">;
    u100 x{50};

    x.with(clamp) = 150;
    ASSERT_EQ(x, 100);
    x.with(clamp) = -50;
    ASSERT_EQ(x, 0);
    x.with(clamp) = 75;
    ASSERT_EQ(x, 75); // in-range passes through
}

// with(clamp): float rhs
TEST(PolicyHandleTest, clamp_float_rhs) {
    using u10 = id<"[0..10] 0.5">;
    u10 x{5};

    x.with(clamp) = 100.0;
    ASSERT_EQ(x, 10);
    x.with(clamp) = -5.0;
    ASSERT_EQ(x, 0);
    x.with(clamp) = 3.5;
    ASSERT_EQ(x, 3.5_r);
}

// with(clamp): num rhs
TEST(PolicyHandleTest, clamp_num_rhs) {
    using wide   = id<"[0..200]">;
    using narrow = id<"[0..100]">;
    narrow n{0};
    wide   over{150};

    n.with(clamp) = over;
    ASSERT_EQ(n, 100);

    wide under_zero{0};
    n.with(clamp) = under_zero;
    ASSERT_EQ(n, 0);
}

// with(clamp): signed num
TEST(PolicyHandleTest, clamp_signed_num) {
    using s = id<"[-100..100]">;
    s x{0};

    x.with(clamp) = 200;
    ASSERT_EQ(x, 100);
    x.with(clamp) = -200;
    ASSERT_EQ(x, -100);
}

//---------------------------------------------------------------------------
// with(wrap)
//---------------------------------------------------------------------------
// with(wrap): integer rhs, both directions
TEST(PolicyHandleTest, wrap_integer_rhs_both_directions) {
    using u10 = id<"[0..9]">;
    u10 x{5};

    x.with(wrap) = 13;
    ASSERT_EQ(x, 3); // 13 % 10
    x.with(wrap) = 23;
    ASSERT_EQ(x, 3); // 23 % 10
    x.with(wrap) = -1;
    ASSERT_EQ(x, 9); // -1 wraps to top
    x.with(wrap) = -11;
    ASSERT_EQ(x, 9);
    x.with(wrap) = 5;
    ASSERT_EQ(x, 5); // in-range
}

// with(wrap): signed num
TEST(PolicyHandleTest, wrap_signed_num) {
    using s = id<"[-5..5]">; // 11 values
    s x{0};

    // 6 ≡ -5 (mod 11) within [-5, 5]
    x.with(wrap) = 6;
    ASSERT_EQ(x, -5);
    // 17 = 6 + 11 ≡ -5 (mod 11)
    x.with(wrap) = 17;
    ASSERT_EQ(x, -5);
    // -6 ≡ 5 (mod 11)
    x.with(wrap) = -6;
    ASSERT_EQ(x, 5);
}

// with(wrap): num rhs
TEST(PolicyHandleTest, wrap_num_rhs) {
    using src = id<"[0..100]">;
    using dst = id<"[0..9]">;
    dst d{0};

    src high{45};
    d.with(wrap) = high;
    ASSERT_EQ(d, 5); // 45 % 10
}

//---------------------------------------------------------------------------
// with(round_toward_zero) (truncates toward zero)
//---------------------------------------------------------------------------
// with(round_toward_zero): num rhs with finer notch
TEST(PolicyHandleTest, round_toward_zero_num_rhs_with_finer_notch) {
    using coarse = id<"[0..10] 2">;
    using fine   = id<"[0..10] 1">;

    coarse c{0};
    c.with(round_toward_zero) = fine{3};
    ASSERT_EQ(c, 2); // 3 truncates toward zero -> 2
    c.with(round_toward_zero) = fine{4};
    ASSERT_EQ(c, 4); // exact
    c.with(round_toward_zero) = fine{5};
    ASSERT_EQ(c, 4); // 5 -> 4
    c.with(round_toward_zero) = fine{7};
    ASSERT_EQ(c, 6); // 7 -> 6
}

// with(round_toward_zero): float rhs not on notch
TEST(PolicyHandleTest, round_toward_zero_float_rhs_not_on_notch) {
    using coarse = id<"[0..10] 2">;
    coarse c{0};

    c.with(round_toward_zero) = 3.0;
    ASSERT_EQ(c, 2); // 3 truncates to 2
    c.with(round_toward_zero) = 3.99;
    ASSERT_EQ(c, 2);
    c.with(round_toward_zero) = 4.0;
    ASSERT_EQ(c, 4); // exact
}

//---------------------------------------------------------------------------
// with(round_half_away) (round half away)
//---------------------------------------------------------------------------
// with(round_half_away): float rhs
TEST(PolicyHandleTest, round_half_away_float_rhs) {
    using coarse = id<"[0..10] 2">;
    coarse c{0};

    c.with(round_half_away) = 3.0;
    ASSERT_EQ(c, 4); // halfway-up: 3 -> 4
    c.with(round_half_away) = 2.99;
    ASSERT_EQ(c, 2);
    c.with(round_half_away) = 3.01;
    ASSERT_EQ(c, 4);
    c.with(round_half_away) = 4.0;
    ASSERT_EQ(c, 4); // exact

    using half = id<"[0..10] 0.5">;
    half h;
    h.with(round_half_away) = 3.3;
    ASSERT_EQ(h, 3.5_r); // 3.5
    h.with(round_half_away) = 3.2;
    ASSERT_EQ(h, 3); // 3.0
}

// with(round_half_away): num rhs incompatible notches
TEST(PolicyHandleTest, round_half_away_num_rhs_incompatible_notches) {
    using coarse = id<"[0..10] 2">;
    using fine   = id<"[0..10] 1">;

    coarse c{0};
    c.with(round_half_away) = fine{3};
    ASSERT_EQ(c, 4); // 3 -> 4 (round half up)
    c.with(round_half_away) = fine{5};
    ASSERT_EQ(c, 6); // 5 -> 6
    c.with(round_half_away) = fine{4};
    ASSERT_EQ(c, 4); // exact
}

//---------------------------------------------------------------------------
// with(round_toward_zero) vs with(round_half_away) divergence
//---------------------------------------------------------------------------
// with(round_toward_zero) vs with(round_half_away) disagree on halfway
TEST(PolicyHandleTest, round_toward_zero_and_round_half_away_differ_on_a_tie) {
    using coarse = id<"[0..10] 2">;
    coarse c{0};

    c.with(round_toward_zero) = 3.0;
    ASSERT_EQ(c, 2); // toward zero
    c.with(round_half_away) = 3.0;
    ASSERT_EQ(c, 4); // half away from zero
}

//---------------------------------------------------------------------------
// with<Mode> — the Mode template parameter selects the rounding mode.
// One value driven through every mode; +3 / -3 sit halfway between notches so
// floor / ceil / truncate diverge by sign.
//---------------------------------------------------------------------------
// with<Mode> selects the rounding mode
TEST(PolicyHandleTest, the_handle_selects_the_rounding_mode) {
    using coarse = id<"[-10..10] 2">; // grid: … -4 -2 0 2 4 …
    coarse c{0};

    // +3 is halfway between 2 and 4.
    c.with(round_toward_zero) = 3.0;
    ASSERT_EQ(c, 2); // default == truncate toward zero
    c.with(round_toward_zero) = 3.0;
    ASSERT_EQ(c, 2); // explicit round_toward_zero == the default
    c.with(round_floor) = 3.0;
    ASSERT_EQ(c, 2); // toward −∞
    c.with(round_ceil) = 3.0;
    ASSERT_EQ(c, 4); // toward +∞
    c.with(round_half_away) = 3.0;
    ASSERT_EQ(c, 4); // half away from zero
    c.with(round_half_even) = 3.0;
    ASSERT_EQ(c, 4); // tie → even quotient

    // −3 is halfway between −4 and −2: floor / ceil / truncate now disagree.
    c.with(round_toward_zero) = -3.0;
    ASSERT_EQ(c, -2); // truncate toward zero
    c.with(round_floor) = -3.0;
    ASSERT_EQ(c, -4); // toward −∞
    c.with(round_ceil) = -3.0;
    ASSERT_EQ(c, -2); // toward +∞
    c.with(round_half_away) = -3.0;
    ASSERT_EQ(c, -4); // half away from zero
    c.with(round_half_even) = -3.0;
    ASSERT_EQ(c, -4); // tie → even quotient
}

// A snapped temporary returned by value: with(round_toward_zero) on an rvalue yields a
// value-owning policy_buffer (moves the product in), so this is safe — the buffer
// outlives the `num*num` temporary. Defined at namespace scope so the temporary is
// truly gone by the time the caller reads the result.
namespace {
using small_t = q::id<"[0..10] 1/10 clamp">;
auto square(small_t n) { return (n * n).with(round_toward_zero); }
} // namespace

//---------------------------------------------------------------------------
// with(round_toward_zero) as a value. On an lvalue it converts through a (reference) policy_ref;
// on a *temporary* it returns a value-owning policy_buffer, so the snapped result can
// be returned/stored without dangling. Either way the target's own policy (clamp) and
// the handle's rounding merge via uses_flag.
//---------------------------------------------------------------------------
// with(round_toward_zero) proxy converts to a value (RHS / return position)
TEST(PolicyHandleTest, the_handle_converts_to_a_value) {
    using small = small_t;
    small a     = 2.5; // exact (dyadic) on the 1/10 grid

    // a*a is 6.25 on the finer 1/100 grid — off small's notch. These compile because
    // the proxy converts to `small`, applying clamp (range) + round_toward_zero (notch).
    small trunc   = (a * a).with(round_toward_zero); // 6.25 → 6.2 (truncate)
    small nearest = (a * a).with(round_half_away);   // 6.25 → 6.3 (nearest)
    ASSERT_EQ(trunc, 6.2_r);
    ASSERT_EQ(nearest, 6.3_r);

    // Out-of-range still clamps, via small's own policy merged in at conversion.
    small four = 4;
    ASSERT_EQ(small((four * four).with(round_toward_zero)), 10); // 16 → clamp → 10

    // Safety: `auto square(){ return (n*n).with(round_toward_zero); }` returns the value-owning
    // buffer; converting it to `small` after the temporary is gone is well-defined.
    small from_temp = square(small{2.5});
    small sq        = square(small{4});
    ASSERT_EQ(from_temp, 6.2_r);
    ASSERT_EQ(sq, 10);

    // Receiver category picks the proxy kind: lvalue → policy_ref (reference),
    // rvalue → policy_buffer (owns the value). Both convert to small; neither to a
    // target whose interval the value can never enter (conversion stays constrained).
    using big = decltype(small{} * small{});
    static_assert(std::is_same_v<decltype(std::declval<big&>().with(round_toward_zero)),
                                 policy_ref<big, call_policy<round_toward_zero>>>);
    static_assert(std::is_same_v<decltype(std::declval<big>().with(round_toward_zero)),
                                 policy_buffer<big, call_policy<round_toward_zero>>>);
    static_assert(std::is_convertible_v<decltype(std::declval<big&>().with(round_toward_zero)), small>);
    static_assert(std::is_convertible_v<decltype(std::declval<big>().with(round_toward_zero)), small>);
    // big keeps small's clamp (a result keeps its operands' shared policy), so it
    // clamps into any target; a checked product stays constrained.
    static_assert(
        std::is_convertible_v<decltype(std::declval<big&>().with(round_toward_zero)), id<"[1000..2000] 1">>);
    using checked_big = decltype(id<"[0..10]">{} * id<"[0..10]">{});
    static_assert(!std::is_convertible_v<decltype(std::declval<checked_big&>().with(round_toward_zero)),
                                         id<"[1000..2000] 1">>);
}
} // namespace with_methods_tests

// The replaceable failure handler (q/id/detail/error.hpp). A
// failure a program can expect is a value (an expected, an error&, a hook); a
// store the grids cannot prove does not compile without one. What is left -
// a precondition such as a cursor stepped past its end - funnels through
// q::detail::raise -> the installed handler. By default that
// prints the message and aborts; set_error_handler swaps in a user handler
// (a bare-metal reset/log, or here a throw the test can observe).
namespace error_handler_tests {
using namespace q;
using namespace q::formats;

namespace {
// A custom [[noreturn]] handler that records the code, then escapes via a
// throw of its own type so the test can observe it (a bare-metal handler
// would reset/halt instead).
struct handler_fired {
    error       code;
    const char* what;
};
error g_seen{};

[[noreturn]] void recording_handler(error code, const char* what) {
    g_seen = code;
    throw handler_fired{code, what};
}

// RAII guard so a thrown handler still restores the default.
struct scoped_handler {
    error_handler_t prev;
    explicit scoped_handler(error_handler_t h) : prev(set_error_handler(h)) {}
    ~scoped_handler() { set_error_handler(prev); }
};

// A precondition broken at run time: a cursor stepped past its end.
void step_past_the_end() {
    cursor<id<"[0..3]">> t;
    t = end(t);
    ++t;
}
} // namespace

// The default handler prints the message and aborts.
TEST(ErrorHandlerTest, default_handler_prints_and_aborts) {
    EXPECT_DEATH(step_past_the_end(), "libq: value does not fit its range");
}

// What a program can expect is reported as a value, not to the handler.
TEST(ErrorHandlerTest, expected_failures_are_values) {
    using coarse = id<"[0..10] 2">; // notch 2: 3 doesn't land
    EXPECT_EQ(exact_cast<coarse>(test::at_run_time(3)).error(), error::rounding_error);
    using R = id<"[0..1] 1/16">;
    EXPECT_EQ(test::store_error<R>(test::at_run_time(std::numeric_limits<double>::infinity())), error::not_finite);
    using c100 = id<"[0..100]">;
    EXPECT_EQ(c100::try_make(test::at_run_time(200)).error(), error::overflow);
}

// set_error_handler redirects failures and is restorable
TEST(ErrorHandlerTest, set_error_handler_redirects_failures_and_is_restorable) {
    error_handler_t before = get_error_handler();
    {
        scoped_handler guard{&recording_handler};
        ASSERT_EQ(get_error_handler(), &recording_handler);

        g_seen = error{};
        try {
            step_past_the_end();
            FAIL() << "expected the handler";
        } catch (const handler_fired& f) {
            ASSERT_EQ(f.code, error::overflow);
            ASSERT_EQ(std::string_view{f.what}, error_message(error::overflow));
        }
        ASSERT_EQ(g_seen, error::overflow);
    }
    // Default restored after the guard.
    ASSERT_EQ(get_error_handler(), before);

    // A null handler restores the default too.
    set_error_handler(&recording_handler);
    set_error_handler(nullptr);
    ASSERT_EQ(get_error_handler(), before);
}

// A zero divisor in a compound division is no handler's: it needs a channel.
TEST(ErrorHandlerTest, compound_zero_divisor_names_a_channel) {
    using x_t    = id<"[0..10] round_toward_zero">;
    using zero_t = id<"[0..1]">;
    static_assert(!test::can_div<x_t, zero_t>);
    x_t   x{5};
    error ec{};
    x.on_error(ec) /= zero_t{0};
    EXPECT_EQ(ec, error::division_by_zero);
    EXPECT_EQ(x, 5);
}

// The handler is atomic: installing one while other threads raise is no data
// race (the weekly TSan run checks it).
TEST(ErrorHandlerTest, handler_swaps_while_other_threads_raise) {
    // No shared state in the handlers: only the handler pointer is contended.
    constexpr error_handler_t quiet  = [](error code, const char* what) { throw handler_fired{code, what}; };
    constexpr error_handler_t quiet2 = [](error code, const char* what) { throw handler_fired{code, what}; };
    const scoped_handler      guard{quiet};
    std::atomic<int>          caught{0};
    std::vector<std::thread>  raisers;
    for (int t = 0; t < 4; ++t)
        raisers.emplace_back([&] {
            for (int i = 0; i < 200; ++i)
                try {
                    step_past_the_end();
                } catch (const handler_fired&) {
                    ++caught;
                }
        });
    for (int i = 0; i < 200; ++i) {
        const error_handler_t prev = set_error_handler(quiet2);
        set_error_handler(prev);
    }
    for (auto& r : raisers)
        r.join();
    EXPECT_EQ(caught.load(), 4 * 200);
    EXPECT_EQ(get_error_handler(), quiet);
}
} // namespace error_handler_tests

// The error vocabulary has two shapes, each by role (see docs/internals.md):
//   policy cascade        — narrowing INTO a num,
//   std::expected<T,error> — every fallible result: division and modulo by a
//                           grid that holds 0, pow at its pole, queries.
// These tests cover the expected-lift operators that chain those results.
namespace error_vocabulary_tests {
using namespace q;
using namespace q::formats;

namespace {
using num_t = id<"[0..100]">;
using den_t = id<"[-5..5]">; // spans zero → division returns expected

std::expected<num_t, error> num_ok(int v) { return num_t::try_make(v); }
std::expected<num_t, error> num_err(error e) { return std::unexpected{e}; }
} // namespace

// expected-lift operators keep the cause end to end
TEST(ErrorVocabularyTest, expected_lift_operators_keep_the_cause_end_to_end) {
    // Value path: identical to the manual unwrap.
    auto r = num_t{3} / den_t{3} + num_t{4};
    static_assert(detail::expected_like<decltype(r)>);
    ASSERT_TRUE(r.has_value());
    ASSERT_EQ(*r, *(num_t{3} / den_t{3}) + num_t{4});
    ASSERT_EQ(*r, 5);

    // Error path: the error propagates through the whole chain.
    auto e = (num_t{3} / den_t{0} + num_t{4}) * num_t{2};
    ASSERT_TRUE(!e.has_value());
    ASSERT_EQ(e.error(), error::division_by_zero);

    // First (left) error wins when two errors meet.
    auto both = num_err(error::domain_error) + num_err(error::overflow);
    ASSERT_TRUE(!both.has_value());
    ASSERT_EQ(both.error(), error::domain_error);
}

// num division returns expected with the division_by_zero cause
TEST(ErrorVocabularyTest, num_division_reports_division_by_zero) {
    auto q = num_t{10} / den_t{2};
    static_assert(detail::expected_like<decltype(q)>);
    ASSERT_TRUE(q.has_value());
    ASSERT_EQ(rational{*q}, 5);

    auto z = num_t{10} / den_t{0};
    ASSERT_TRUE(!z.has_value());
    ASSERT_EQ(z.error(), error::division_by_zero);

    // A division error keeps its cause through the rest of the chain.
    auto chain = num_t{10} / den_t{0} * num_t{3} + num_t{1};
    ASSERT_TRUE(!chain.has_value());
    ASSERT_EQ(chain.error(), error::division_by_zero);
}

// division inside an expected chain reports its own cause
TEST(ErrorVocabularyTest, division_inside_an_expected_chain_reports_its_cause) {
    auto q = num_ok(10) / den_t{2};
    ASSERT_TRUE(q.has_value());
    ASSERT_EQ(rational{*q}, 5);

    auto z = num_ok(10) / den_t{0};
    ASSERT_TRUE(!z.has_value());
    ASSERT_EQ(z.error(), error::division_by_zero);
}

// operator% chains through expected
TEST(ErrorVocabularyTest, modulo_chains_through_expected) {
    // mod requires a rounding mode in the merged policy (integer-valued grids).
    using mnum = id<"[0..100] round_toward_zero">;
    using nz   = id<"[1..5] round_toward_zero">;     // divisor grid excludes zero
    using span = id<"[-5..5] round_toward_zero">;    // divisor grid spans zero
    auto en    = []() -> std::expected<mnum, error> { return mnum{17}; };

    auto m = en() % nz{5};
    ASSERT_TRUE(m.has_value());
    ASSERT_EQ(*m, 2);

    // value path and zero-divisor cause.
    auto q = en() % span{5};
    ASSERT_TRUE(q.has_value());
    ASSERT_EQ(rational{*q}, 2);
    auto z = en() % span{0};
    ASSERT_TRUE(!z.has_value());
    ASSERT_EQ(z.error(), error::division_by_zero);
}
} // namespace error_vocabulary_tests

// Pinned defects: each case failed before its fix.
namespace pinned_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

template <class T, class U = T>
constexpr bool proxy_add_ok = requires(T a, U b, error& e) { a.on_error(e) += b; };
template <class T, class U = T>
constexpr bool plain_add_ok = requires(T a, U b) { a += b; };
template <class Ref, class E>
concept stores_expected = requires(Ref r, E e) { r = e; };

// += of a num under wrap: the new raw's offset from a negative raw_lo
// passed the work type.
TEST(PolicyTest, wrap_offset_from_a_negative_lower) {
    using L = id<key{grid{-(1ll << 62), 1ll << 61}, wrap}>;
    using R = id<key{grid{0, 1ll << 62}}>;
    L x{1ll << 61};
    x += R{1ll << 62};
    EXPECT_EQ(x, -1_q);
    L y{-(1ll << 62)};
    y -= R{1ll << 62};
    EXPECT_EQ(to_string(y), "-2305843009213693951");
}

// wrap folds a value whose 64-bit rational steps overflow exactly: it
// reported error::overflow (a double past 2^63, INT64_MIN into a 1/4 grid, a
// far value on a 2^-62 grid).
TEST(PolicyTest, wrap_folds_past_the_64_bit_rational) {
    constexpr std::int64_t i64_min = INT64_MIN;
    constexpr std::int64_t i64_max = INT64_MAX;
    using full                     = id<key{grid{i64_min, i64_max}}>;
    using quarter_wrap             = id<"[-2..3] 1/4 wrap">;
    using halves_ceil              = id<"[0.5..10.5] 1 wrap|round_ceil">;
    using digit                    = id<"[0..9] wrap">;
    using fine                     = id<key{grid{{0, 1}, per<(1ll << 62)>}, wrap}>;
    EXPECT_EQ(*quarter_wrap::try_make(full{i64_min}), 2.5_q);
    EXPECT_EQ(*halves_ceil::try_make(full{i64_min}), 3.5_q);
    EXPECT_EQ(*digit::try_make(-0x1p63), 2_q);
    EXPECT_EQ(*digit::try_make(1e30), 6_q); // the double's exact value, mod 10
    EXPECT_EQ(to_string(*full::try_make(1e30, wrap)), "5076964154930102272");
    EXPECT_EQ(*fine::try_make(rational{4}), (rational{(1ull << 62) - 3, 1ll << 62})); // 4 mod (1 + 2^-62)
    EXPECT_EQ(digit::try_make(1.5).error(), error::rounding_error);                   // no rounding flag
}

// A flag (`clamp`, `round_floor`) or a const on_error(ec) as the constructor's
// one-shot policy did not compile: report() was non-const.
TEST(PolicyTest, named_policy_in_a_constructor) {
    using halves = id<"[0.5..10.5] 1">; // Lower off the notch's multiples
    using digit  = id<"[0..9]">;
    static_assert(digit{12, clamp} == 9 && digit{12, wrap} == 2);
    static_assert(halves{7, round_floor} == 6.5_q);
    error      ec{};
    const auto pol = make_policy<checked>(ec);
    digit      y{12, pol};
    (void)y;
    EXPECT_EQ(ec, error::overflow);
}

// clamp saturated every out-of-range value but a double finer than 2^-62:
// on a continuous grid it reported overflow.
TEST(PolicyTest, continuous_grid_clamps_a_fine_double) {
    constexpr grid sevenths{interval{0, 1}, max_denominator{7}};
    EXPECT_EQ(*(id<"[0..1] <1000> clamp">::try_make(-1e-20)), 0);
    EXPECT_EQ(*(id<"[1..2] <1000> clamp">::try_make(1e-20)), 1);
    EXPECT_EQ((*id<key{sevenths, clamp}>::try_make(-1e-20)), 0);
    EXPECT_EQ((id<"[0..1] <1000>">::try_make(-1e-20).error()), error::overflow);
}

TEST(PolicyTest, policy_handle_compound_is_constrained) {
    using sixteenth = id<"[0..8] 1/16">;
    using whole     = id<"[-100..100]">;
    static_assert(proxy_add_ok<whole, sixteenth> && !plain_add_ok<whole, sixteenth>); // some sums are whole
    static_assert(!proxy_add_ok<whole, decltype(0.5_q)>);                             // no sum is
    static_assert(proxy_add_ok<id<"[0..100]">> && proxy_add_ok<sixteenth, whole>);
}

// on_error was dropped when the value to store came from a continuous num
// (a quotient) and was off the notch: the store reported to the policy, which
// threw, instead of calling the handler.
TEST(PolicyTest, on_error_sees_rounding_from_a_continuous_source) {
    using I = id<"[0..100]">;
    I     w{7};
    error cb{};
    w.on_error([&](auto&, error c, const char*) { cb = c; }) /= I{2}; // 7/2
    EXPECT_EQ(cb, error::rounding_error);
    EXPECT_EQ(w, 7);
}

TEST(PolicyTest, policy_handle_expected_sink_reports_into_error) {
    using ref = decltype(std::declval<id<"[0..100]">&>().on_error(std::declval<error&>()));
    static_assert(!stores_expected<ref, std::expected<rational, error>>);
    static_assert(stores_expected<ref, rational>);
}

// A failed read-out through the error& proxy returned an uninitialized
// target (a compile error in constant evaluation).
TEST(PolicyTest, policy_handle_failed_read_out_is_initialized) {
    static_assert([] {
        error                ec{};
        id<"[0..100]">     x{50};
        const id<"[0..9]"> s = x.on_error(ec); // 50 is past 9: overflow into ec
        return ec == error::overflow && s == 0;
    }());
}

// wrap on a bounded continuous grid folded before it rounded.
TEST(PolicyTest, wrap_rounds_first_on_a_bounded_grid) {
    using S = id<"[0..1] <2> wrap|round_toward_zero">;
    using N = id<"[0..1] <2> wrap|round_half_away">;
    using C = id<"[0..1] <7> wrap|round_ceil">;
    EXPECT_EQ(S{-1.3}, 0);
    EXPECT_EQ(N{-1.25}, rational(1, 2));
    EXPECT_EQ(C{rational(-97, 8)}, 0);
    EXPECT_EQ(N{2.75}, 0);
}

// on_clamp did not fire for an infinity, though it was clamped.
TEST(PolicyTest, on_clamp_hears_of_infinities) {
    id<"[0..100]"> x{50};
    int              fired = 0;
    bool             top   = false;
    x.on_clamp([&](auto&, auto o) { // a num: ±∞ reports the end of its grid
        ++fired;
        top = o == std::cw<upper_of<decltype(o)>>;
    })                     = std::numeric_limits<double>::infinity();
    EXPECT_EQ(x, 100);
    EXPECT_EQ(fired, 1);
    EXPECT_TRUE(top);
    x.on_clamp([&](auto&, auto) { ++fired; }) = -std::numeric_limits<double>::infinity();
    EXPECT_EQ(x, 0);
    EXPECT_EQ(fired, 2);
}

// An on_error action ranked above the type's clamp / wrap policy: the store
// reported overflow (and kept the old value) instead of saturating or folding.
TEST(PolicyTest, on_error_does_not_preempt_clamp_or_wrap) {
    error code{};
    auto  record = [&](auto&, error c, const char*) { code = c; };

    id<"[0..100] clamp"> c{0};
    c.on_error(record) = 150;
    EXPECT_EQ(code, error{});
    EXPECT_EQ(c, 100);

    id<"[0..59] wrap"> w{0};
    w.on_error(record) = 61;
    EXPECT_EQ(code, error{});
    EXPECT_EQ(w, 1);

    id<"[1/2..21/2] 1 round_half_even|clamp"> h{rational{1, 2}};
    h.on_error(record) = 1e30;
    EXPECT_EQ(code, error{});
    EXPECT_EQ(h, rational(21, 2));

    id<"[0..100]"> u{7}; // no clamp: on_error still replaces the failure
    u.on_error(record) = 150;
    EXPECT_EQ(code, error::overflow);
    EXPECT_EQ(u, 7);
}

//---------------------------------------------------------------------------
// assignment<L, double> (assignment.hpp)
//
// `assign(num_like, double R)` checked for `uses_flag<L, P, clamp>` but not
// for `uses_flag<L, P, wrap>`. An `id<key{grid{...}, wrap}>` constructed from a
// double silently stores the unwrapped value (which may be out of range)
// because it falls through `range_fail` without `checked` set.
//
// Runtime-only: wrap policy is bypassed in constant evaluation (the
// `is_constant_evaluated()` throw in assignment::assign fires before the
// policy machinery can react).
//---------------------------------------------------------------------------
TEST(PolicyTest, wrap_fires_for_a_double) {
    using L = id<"[0..100] wrap">;

    // 120 wraps once into [0, 100] → 19 (since the range is 101 inclusive).
    ASSERT_EQ(L{double{120.0}}, 19);

    // negative wraps to the upper side
    ASSERT_EQ(L{double{-5.0}}, 96);

    // signed-range wrap
    using S = id<"[-50..50] wrap">;
    // 75 wraps once: 75 - 101 = -26.
    ASSERT_EQ(S{double{75.0}}, -26);
}

TEST(PolicyTest, one_shot_policy_applies_to_dyadic_target) {
    using RealSmall = q::id<"[0..4] 1/4">;
    using RealWide  = q::id<"[-8..8] 1/4">;
    using namespace q;
    using namespace q::formats;
    const RealWide big = RealWide{7.5}, low = RealWide{-1.0};
    EXPECT_EQ(rational{(RealSmall{big, clamp})}, rational{4.0});
    EXPECT_EQ(rational{(RealSmall{low, clamp})}, rational{0.0});
    EXPECT_EQ(rational{(RealSmall{big, wrap})}, rational{7.5 - 4.25});
    RealSmall r     = RealSmall{1.0};
    r.with(clamp) = big;
    EXPECT_EQ(rational{r}, rational{4.0});
}

//---------------------------------------------------------------------------
// clamp / wrap take an integral source whose whole type range misses the grid.
//---------------------------------------------------------------------------
TEST(PolicyTest, clamp_wrap_from_disjoint_integral_type) {
    static_assert(id<"[1000..2000] 1 clamp">{std::uint8_t{5}}.to<int>() == 1000);
    static_assert(id<"[1000..1009] 1 wrap">{std::uint8_t{5}}.to<int>() == 1005);
    static_assert(id<"[1000..2000]">{std::uint8_t{5}, clamp}.to<int>() == 1000);
}

// A policy_ref compound /= or %= with a zero divisor reports (or, under
// unsafe, no-ops) like the member operator, and never divides by zero.
TEST(PolicyTest, policy_handle_zero_divisor_does_not_divide) {
    using X = id<"[0..10] round_toward_zero">;
    using Z = id<"[0..10] unsafe">;
    X b{6};
    b.with(unsafe) /= X{0};
    b.with(unsafe) %= X{0};
    b.with(checked) /= Z{0};
    EXPECT_EQ(b, 6);
    // A checked divisor that may be 0 needs a channel for it.
    static_assert(!test::can_div<decltype(b.with(checked)), X> &&
                  !test::can_mod<decltype(b.with(checked)), X>);
    error ec{};
    b.on_error(ec) %= X{0};
    EXPECT_EQ(ec, error::division_by_zero);
    EXPECT_EQ(b, 6);
    ec = error{};
    b.on_error(ec) /= X{3};
    EXPECT_EQ(ec, error{});
    EXPECT_EQ(b, 2);
}

//---------------------------------------------------------------------------
// id.hpp — operator+=(num_like) result out of range, checked policy with
// no clamp/wrap handler: a channel, which reports.
//---------------------------------------------------------------------------
// checked += num_like overflow reports
TEST(PolicyTest, checked_compound_overflow_reports) {
    using c100 = id<"[0..100]">;
    static_assert(!test::can_add<c100, c100>);
    c100  a{80};
    c100  b{50};
    error ec{};
    a.on_error(ec) += b; // 130 not in [0,100]
    ASSERT_EQ(ec, error::overflow);
    ASSERT_EQ(a, 80);
}

//---------------------------------------------------------------------------
// assignment<L, double> (assignment.hpp) — an error_action on an
// out-of-interval *fractional* rhs.
// The existing on_error test assigns an integer (a different assign overload);
// this drives the fractional (double) overload.
//---------------------------------------------------------------------------
// on_error fires for an out-of-range double assignment
TEST(PolicyTest, on_error_fires_for_an_out_of_range_double_assignment) {
    using c100 = id<"[0..100]">;
    c100 e{50};
    bool fired = false;
    e.on_error([&](auto& self, error code, std::string_view msg) {
        fired = (code == error::overflow) && !msg.empty();
        self  = 0;
    })         = 200.5; // fractional, out of [0,100]
    ASSERT_TRUE(fired);
    ASSERT_EQ(e, 0);
}

//---------------------------------------------------------------------------
// id/detail/call_policy.hpp — action-decorated operator-=(num_like) on the path that does
// not fail (existing tests only exercise the failing arm).
//---------------------------------------------------------------------------
// An error_set records each failure's code (not their order), and a failed store leaves the value, as an error&
// does: a plain store onto an integer grid without a branch (its value a select), a compound op behind one.
TEST(PolicyTest, error_set_records_each_failed_code) {
    using b200   = id<"[0..200]">;
    using wide   = id<"[0..400]">;
    using coarse = id<"[0..10] 2">;
    error_set set;
    EXPECT_TRUE(set.empty());
    EXPECT_FALSE(set);
    b200 c{7};
    c.on_error(set) = wide{120}; // in range
    EXPECT_EQ(c, 120);
    EXPECT_TRUE(set.empty());
    c.on_error(set) = wide{250}; // past 200: left, recorded
    EXPECT_EQ(c, 120);
    EXPECT_TRUE(set.contains(error::overflow));
    c.on_error(set) += b200{100}; // a compound op
    EXPECT_EQ(c, 120);
    coarse k{4};
    k.on_error(set) = 3.0; // off the notch
    EXPECT_EQ(k, 4);
    EXPECT_TRUE(set.contains(error::rounding_error));
    EXPECT_TRUE(set.contains(error::overflow));
    EXPECT_FALSE(set.contains(error::division_by_zero));
    error_set built;
    const b200 x{250, make_policy<checked>(built)}; // a run-time value through make_policy
    EXPECT_TRUE(built.contains(error::overflow));
    static_assert([] {
        error_set s;
        b200      v{7};
        v.on_error(s) = wide{250};
        v.on_error(s) += b200{100};
        return v == 107 && s.contains(error::overflow);
    }());
    (void)x;
}

// Every code has its own bit: a set of one holds that one alone, and a full set all of them.
TEST(PolicyTest, error_set_holds_every_code) {
    constexpr error codes[] = {error::domain_error,   error::division_by_zero, error::overflow,
                               error::rounding_error, error::not_finite,       error::invalid_format,
                               error::missing_unit,   error::unknown_unit,     error::incompatible_unit};
    error_set       all;
    for (const error e : codes) {
        EXPECT_FALSE(all.contains(e)) << error_message(e);
        error_set one;
        one.record(false, e);
        EXPECT_TRUE(one.empty()) << error_message(e);
        one.insert(e);
        EXPECT_FALSE(one.empty()) << error_message(e);
        for (const error other : codes)
            EXPECT_EQ(one.contains(other), other == e) << error_message(e) << " / " << error_message(other);
        all.insert(e);
    }
    for (const error e : codes)
        EXPECT_TRUE(all.contains(e)) << error_message(e);
}

//---------------------------------------------------------------------------
// on_error compound subtract that does not fail
TEST(PolicyTest, on_error_compound_subtract_that_does_not_fail) {
    using c100 = id<"[0..100]">;
    c100 acc{50};
    bool fired = false;
    acc.on_error([&](auto&, error, const char*) { fired = true; }) -= 10_q; // 40, in range
    ASSERT_FALSE(fired);
    ASSERT_EQ(acc, 40);
}

//---------------------------------------------------------------------------
// an off-notch fractional store (assignment.hpp) on a policy with `clamp`:
// clamp handles only the range, so without a rounding mode the value is a rounding
// error; `clamp | round_toward_zero` truncates an in-range off-notch value.
//---------------------------------------------------------------------------
// clamp | round_toward_zero truncates an in-range off-notch value; clamp
// alone handles only the range, so the off-notch value is a rounding error.
TEST(PolicyTest, clamp_truncates_an_off_notch_value_in_range) {
    using strict = id<"[0..10] 1/2 clamp">;
    ASSERT_EQ(strict::try_make(0.3).error(), error::rounding_error);

    using b = id<"[0..10] 1/2 clamp|round_toward_zero">; // notch 1/2
    b x{0};
    x = 0.3; // in range, off the 1/2 grid → truncates to 0
    ASSERT_EQ(x, 0);

    x = 0.9; // 0.9 → 1.8 half-notches → truncates to 1 half → 0.5
    ASSERT_TRUE((static_cast<rational>(x) == rational{1u, 2}));
}

// error_message stringifies every error
TEST(PolicyTest, error_message_stringifies_every_error) {
    ASSERT_EQ(std::string_view{error_message(error::domain_error)}, "argument outside the function's domain");
    ASSERT_EQ(std::string_view{error_message(error::division_by_zero)}, "division by zero");
    ASSERT_EQ(std::string_view{error_message(error::overflow)}, "value does not fit its range");
    ASSERT_EQ(std::string_view{error_message(error::rounding_error)}, "value is not on the grid");
    ASSERT_EQ(std::string_view{error_message(error::not_finite)}, "non-finite floating-point value");
    ASSERT_EQ(std::string_view{error_message(error::invalid_format)}, "malformed number");
    ASSERT_EQ(std::string_view{error_message(error::missing_unit)}, "number without its unit");
    ASSERT_EQ(std::string_view{error_message(error::unknown_unit)}, "unknown unit");
    ASSERT_EQ(std::string_view{error_message(error::incompatible_unit)},
              "unit does not convert exactly to the quantity's");
    ASSERT_EQ(std::string_view{error_message(static_cast<error>(999))}, "unknown libq error");
}

//---------------------------------------------------------------------------
// Case 1 — runtime range branch elision under `unsafe`
//---------------------------------------------------------------------------
// unsafe + no action: out-of-range int rhs stores without throwing
TEST(PolicyTest, unsafe_stores_without_a_range_check) {
    using L = id<"[0..100] unsafe">;
    // The += must not throw, even with an out-of-range value. Storage holds
    // the raw value as-is (UB on read, but that's the `unsafe` contract).
    L b{50};
    // A delta num with Lower==0 keeps the raw-add fast path (a singleton `200_q`
    // would widen to a disjoint grid that only clamp/wrap can absorb).
    ASSERT_NO_THROW((void)((b += id<"[0..200]">{200})));
    // No assertion on the value — `unsafe` doesn't promise meaningful behaviour
    // for out-of-range writes, only that they don't throw.
}

// checked + no action: range check still fires
TEST(PolicyTest, checked_range_check_fires) {
    using L = id<"[0..100]">;
    L b{50};
    static_assert(!test::can_add<L, id<"[0..200]">>);
    error ec{};
    b.on_error(ec) += id<"[0..200]">{200};
    ASSERT_EQ(ec, error::overflow);
}

// clamp policy: range check still fires
TEST(PolicyTest, clamp_range_check_fires) {
    using L = id<"[0..100] clamp">;
    L b{50};
    b += id<"[0..200]">{200};
    ASSERT_EQ(b, 100);
}

// wrap policy: range check still fires
TEST(PolicyTest, wrap_range_check_fires) {
    using L = id<"[0..100] wrap">;
    L b{50};
    b += id<"[0..200]">{200};
    ASSERT_EQ(b, 48); // (50 + 200 - 0) mod 101 + 0 = 250 mod 101 = 48
}

} // namespace pinned_tests

// Arms no other test reaches, found by the reachability audit (gcov and an
// `if constexpr` probe over the suite).
namespace reached_arms_tests {
using namespace q;
using namespace q::formats;

// policy_ref %= by an unsafe zero divisor reports nothing and leaves the value.
TEST(PoliciesArmTest, policy_ref_remainder_by_an_unsafe_zero) {
    id<"[0..10]">         b{7};
    volatile int            zero = 0;
    id<"[0..10] unsafe"> z{static_cast<int>(zero)};
    b.with(wrap) %= z;
    EXPECT_TRUE(b == 7);
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;

// policy_ref %= by a nonzero divisor stores the remainder.
TEST(PoliciesArmTest, policy_ref_remainder) {
    id<"[0..10]"> b{7};
    volatile int    four = 4;
    b.with(wrap) %= test::store<id<"[1..10]">>(static_cast<int>(four));
    EXPECT_TRUE(b == 3);
}
} // namespace reached_arms_tests

//---------------------------------------------------------------------------
// The wrap carry is exact for every source: none saturates at int64.
//---------------------------------------------------------------------------
namespace wrap_carry_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// The carry of v into a wrap grid, through the hook.
template <class L, class V, class Want>
bool carry_is(V v, Want want) {
    L    x{};
    bool ok                                                   = false;
    x.on_wrap([&](auto&, auto carry) { ok = carry == want; }) = v;
    return ok;
}
// The same for a constant V (a double or a rational through a hook is a
// constant: a run-time one needs a report channel).
template <class L, auto V, class Want>
bool carry_is(Want want) {
    L    x{};
    bool ok                                                   = false;
    x.on_wrap([&](auto&, auto carry) { ok = carry == want; }) = V;
    return ok;
}

TEST(PolicyActionsTest, wrap_carry_past_int64_is_exact) {
    using digit   = id<"[0..9] wrap">;
    using quarter = id<"[0..10] 1/4 wrap">; // period 10.25
    using W       = id<"[0..1180591620717411303424]">;
    // A num source past 64 bits: ⌊2^70 / 10⌋ and ⌊2^70 / 10.25⌋.
    EXPECT_TRUE((carry_is<digit>(W{1180591620717411303424_g}, 118059162071741130342_q)));
    EXPECT_TRUE((carry_is<quarter>(W{1180591620717411303424_g}, 115179670313893785699_q)));
    // A uint64 source: (2^64 − 1) / 10, past int64.
    EXPECT_TRUE(
        (carry_is<digit>(test::at_run_time(std::numeric_limits<std::uint64_t>::max()), 1844674407370955161_q)));
    // A double source: the carry grid spans the double's range.
    EXPECT_TRUE((carry_is<digit, 0x1p100>(126765060022822940149670320537_q)));
    EXPECT_TRUE((carry_is<digit, -0x1p100>(-126765060022822940149670320538_q)));
    // A rational source, and a num one into a fractional destination.
    EXPECT_TRUE((carry_is<quarter, rational{229, 4}>(5)));
    EXPECT_TRUE((carry_is<quarter>(id<"[0..20] 1/4">{15}, 1)));
    // The carry's type holds every carry of the source kind.
    digit d{};
    d.on_wrap([](auto&, auto carry) { static_assert(upper_of<decltype(carry)> == 1844674407370955161_g); }) =
        std::uint64_t{0};
}
} // namespace wrap_carry_tests

// Rounding comes before the range check in the proof too: a store is proven exactly when every value of the source
// rounds inside, by the exact store over the whole source.
namespace rounding_proof_tests {
using namespace q;
namespace bd = q::detail;

template <class L, class R>
void proven_when_all_fit() {
    bool all = true;
    for (const R x : values<R>) {
        error ec{};
        L     want;
        bd::assign_exact<R>(want, bd::exact_of(x), make_policy<>(ec), bd::no_action{});
        all = all && ec == error{};
        if constexpr (bd::store_proven<L, R>) {
            const L got{x};
            EXPECT_EQ(got.raw(), want.raw()) << x.template to<double>();
        } else if constexpr (bd::may_store<L, R, policy_of<L>>) {
            const auto got = L::try_make(x);
            ASSERT_EQ(got.has_value(), ec == error{}) << x.template to<double>();
            if (got) {
                EXPECT_EQ(got->raw(), want.raw()) << x.template to<double>();
            }
        } else {
            EXPECT_NE(ec, error{}) << x.template to<double>();
        }
    }
    // Toward zero onto a lattice without 0, the two points around 0 count whether or not a value reaches them.
    if constexpr (bd::rounding_of(policy_of<L>) == bd::round_mode::trunc
                  && !bd::anchored<L> && lower_of<R> < 0 && upper_of<R> > 0)
        EXPECT_TRUE((!bd::store_proven<L, R> || all));
    else
        EXPECT_EQ((bd::store_proven<L, R>), all) << typeid(L).name() << " <- " << typeid(R).name();
}
template <class L>
void from_every_source() {
    proven_when_all_fit<L, id<"[0..9.5] 1/2">>();
    proven_when_all_fit<L, id<"[0..9.5) 1/4">>();
    proven_when_all_fit<L, id<"[-0.5..9.25] 1/4">>();
    proven_when_all_fit<L, id<"[-0.25..9] 1/8">>();
    proven_when_all_fit<L, id<"[-5.5..-4.5] 1/2">>();
    proven_when_all_fit<L, id<"[9.25..9.75] 1/4">>();
    proven_when_all_fit<L, id<"[-1/3..28/3] 1/3">>();
    proven_when_all_fit<L, id<"[1/3..31/3] 1">>();
    proven_when_all_fit<L, id<"[10..12]">>();
}
template <policy_flag M>
void onto_every_target() {
    from_every_source<bd::with_flags_t<id<"[0..9]">, M>>();
    from_every_source<bd::with_flags_t<id<"[-5..10]">, M>>();
    from_every_source<bd::with_flags_t<id<"[1/2..19/2] 1">, M>>();  // unanchored: half-integers
    from_every_source<bd::with_flags_t<id<"[-9/2..9/2] 3">, M>>();
    from_every_source<bd::with_flags_t<id<"[0..9] 9/10">, M>>();
}
TEST(RoundingProofTest, proven_exactly_when_every_value_rounds_inside) {
    onto_every_target<round_floor>();
    onto_every_target<round_ceil>();
    onto_every_target<round_toward_zero>();
    onto_every_target<round_half_away>();
    onto_every_target<round_half_even>();
}
TEST(RoundingProofTest, products_quotients_and_integers) {
    using nine = id<"[0..9] round_floor">;
    using half = id<"[0..9.5] 1/2">;
    static_assert(std::same_as<decltype(mul<nine>(half{}, 1_q)), nine>);
    static_assert(std::same_as<decltype(div<nine>(half{}, 1_q)), nine>);
    static_assert(std::same_as<decltype(mul<id<"[0..9]">>(half{}, 1_q, round_floor)), id<"[0..9]">>);
    static_assert(std::same_as<decltype(mul<id<"[0..9]">>(half{}, 1_q, round_ceil)), std::expected<id<"[0..9]">, error>>);
    // Every std::uint8_t rounds down into [0..250], but 255 does not round up into it.
    static_assert(bd::store_proven<id<"[0..250] 10 round_floor">, std::uint8_t>);
    static_assert(!bd::store_proven<id<"[0..250] 10 round_ceil">, std::uint8_t>);
    for (int n = 0; n <= 255; ++n)
        EXPECT_EQ(id<"[0..250] 10 round_floor">{static_cast<std::uint8_t>(n)}, n / 10 * 10) << n;
    // The store itself, on counts past int64.
    using fine = id<"[0..2] 0x1p-61">;
    const id<"[0..2) 1/65536 round_floor"> x{fine{1.75_q} * 1_q, clamp};
    EXPECT_EQ(x, 1.75_q);
}
} // namespace rounding_proof_tests

// ---------------------------------------------------------------------------
// A wrap of any integer or double onto a fine notch
// ---------------------------------------------------------------------------
namespace far_wrap_tests {
using namespace q;

TEST(FarWrapTest, integers) {
    using binary  = id<"[-4..4) 1/1024 wrap">;
    using decimal = id<"[3..10) 1/1000 wrap">;
    std::mt19937_64 g{2};
    for (int k = 0; k < 50'000; ++k) {
        const std::int64_t v = static_cast<std::int64_t>(g()) >> (g() % 64);
        binary             b{0};
        decimal            d{3};
        b = v;
        d = v;
        ASSERT_EQ(b.to<double>(), static_cast<double>((v & 7) - ((v & 7) >= 4 ? 8 : 0))) << v;
        const std::int64_t r = ((v % 7) + 7) % 7; // in [0, 7)
        ASSERT_EQ(d.to<double>(), static_cast<double>(r < 3 ? r + 7 : r)) << v;
    }
}

TEST(FarWrapTest, doubles) {
    using fold = id<"[-4..4) 1/1024 wrap|round_floor">;
    std::mt19937_64 g{3};
    for (int k = 0; k < 50'000; ++k) {
        const auto   m     = static_cast<double>(static_cast<std::int64_t>(g()) >> 11);
        const double v     = std::ldexp(m, static_cast<int>(g() % 80) - 60);
        const double floor = std::floor(std::fmod(v, 8.0) * 1024) / 1024; // in [-8, 8)
        ASSERT_EQ(fold::try_make(v).value().to<double>(), std::fmod(floor + 20, 8.0) - 4) << v;
    }
}
} // namespace far_wrap_tests
