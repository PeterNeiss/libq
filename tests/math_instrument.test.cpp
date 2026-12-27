// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// LIBQ_MATH_INSTRUMENT: the driver counts its integer-path calls, deep
// steps and guesses (results still undecided at the cap), and IntegerOnly
// sends every call to the integer path.

#define LIBQ_MATH_INSTRUMENT 1
#include <q/math.hpp>
#include <q/units/math.hpp>

#include "support.hpp"

#include <gtest/gtest.h>

#include <cmath>
#include <random>
#include <vector>

using namespace q;
namespace engine = q::math::detail::engine;
namespace am     = q::math;
using detail::wide_rational;
using detail::wide_sint;
using q::math::driver;

namespace {
using eighths = id<"[0..1] 1/8 round_half_away">;

// 1/16, a tie between 0 and 1/8, within ±4 units at every precision: never
// decided. With deep_extra past the cap (4·24 bits), the driver runs it once
// more at 24 + deep_extra bits.
struct never_decided {
    template <int W>
    constexpr engine::approx<8> run() const {
        return {engine::to_q<W, 8>(detail::exact_of<8>(rational{1, 16})), W, 4};
    }
};
struct never_decided_deep : never_decided {
    static constexpr int deep_extra = 200;
};

// 1/16 + 2^-40: decided once W passes 40.
struct near_tie {
    template <int W>
    constexpr engine::approx<8> run() const {
        const auto v = detail::exact_of<8>(rational{1, 16}) + wide_rational<8>{wide_sint<8>{1}, wide_sint<8>{1} << 40};
        return {engine::to_q<W, 8>(v), W, 4};
    }
};

struct counts {
    std::uint64_t Deep, Guesses;
};
counts read() { return {driver.Deep.load(), driver.Guesses.load()}; }
} // namespace

TEST(MathInstrumentTest, a_decided_result_counts_nothing) {
    const counts before = read();
    EXPECT_EQ((engine::evaluate<eighths, 24>(near_tie{})), eighths{0.125});
    EXPECT_EQ(read().Deep, before.Deep);
    EXPECT_EQ(read().Guesses, before.Guesses);
}

TEST(MathInstrumentTest, an_undecided_result_counts_one_guess) {
    const counts before = read();
    // The guess: the slot nearest the midpoint, 1/16 rounded away from zero.
    EXPECT_EQ((engine::evaluate<eighths, 24>(never_decided{})), eighths{0.125});
    EXPECT_EQ(read().Deep, before.Deep);
    EXPECT_EQ(read().Guesses, before.Guesses + 1);
}

TEST(MathInstrumentTest, the_deep_step_counts_and_then_the_guess) {
    const counts before = read();
    EXPECT_EQ((engine::evaluate<eighths, 24>(never_decided_deep{})), eighths{0.125});
    EXPECT_EQ(read().Deep, before.Deep + 1);
    EXPECT_EQ(read().Guesses, before.Guesses + 1);
}

TEST(MathInstrumentTest, constant_evaluation_gives_the_same_guess) {
    static_assert(engine::evaluate<eighths, 24>(never_decided{}) == eighths{0.125});
    static_assert(engine::evaluate<eighths, 24>(never_decided_deep{}) == eighths{0.125});
}

TEST(MathInstrumentTest, integer_only_skips_the_fast_tiers) {
    using in         = id<"[-4..4] 1/128 round_half_away">; // 1025 slots
    using out        = id<"[-1..1] 1/1024 round_half_away">;
    const auto sweep = [] {
        const std::uint64_t before = driver.IntegerRuns.load();
        for (int i = -512; i <= 512; ++i)
            (void)am::sin<out>(q::test::store<in>(rational{i, 128}));
        return driver.IntegerRuns.load() - before;
    };
    driver.IntegerOnly = true;
    EXPECT_EQ(sweep(), 1025u);
    driver.IntegerOnly = false;
#ifndef LIBQ_MATH_NO_FP
    EXPECT_LT(sweep(), 1025u); // the double tier decides most of them
#else
    EXPECT_EQ(sweep(), 1025u);
#endif
}

// Notches finer than 2^-53 and 10^-16, inputs and outputs alike: the dd tier, whose notches and indices
// (in 64 bits or 128) are pairs of doubles. It gives the integer path's results, and leaves it nearly none.
namespace {
// Values of T: its ends and 0 with their neighbours, where the kernels' reductions meet their limits, and random ones.
template <class T>
std::vector<T> fine_values(std::mt19937_64& g) {
    using W = wide_sint<4>;
    std::vector<T> r;
    const W        last{static_cast<W>(grid_of<T>.step_count())}, zero{-static_cast<W>(detail::slot_base<T>)};
    const auto     step = [&](const W& i) {
        if (!i.negative() && i <= last)
            r.push_back(T::from_raw(detail::raw_of_slot<T>(i), unsafe));
    };
    for (int k = 0; k < 12; ++k) {
        step(W{k});
        step(last - W{k});
        step(zero + W{k}); // (past the end where T has no 0)
        step(zero - W{k});
    }
    for (int k = 0; k < 250; ++k) {
        W u{0};
        for (int limb = 0; limb < 3; ++limb)
            u = (u << 62) + W{static_cast<std::int64_t>(g() >> 2)};
        step(u % (last + W{1}));
    }
    return r;
}

template <class In, class F>
void fine_check(const char* what, F f) {
    std::mt19937_64 g{60};
    int             bad = 0;
    std::uint64_t   integer = 0;
    const auto      xs = fine_values<In>(g), ys = fine_values<In>(g);
    for (std::size_t i = 0; i < xs.size(); ++i) {
        const In&           x = xs[i];
        const In&           y = ys[(i * 7) % ys.size()];
        const std::uint64_t before = driver.IntegerRuns.load();
        const auto          fast   = f(x, y);
        integer += driver.IntegerRuns.load() - before;
        driver.IntegerOnly = true;
        bad += !(fast == f(x, y));
        driver.IntegerOnly = false;
    }
    EXPECT_EQ(bad, 0) << what;
    if (engine::fp_tier_available) {
        EXPECT_LE(integer, xs.size() / 4) << what; // (exact results, such as sin 0, take it)
    }
}
} // namespace

// Every function on the 2^-64 family; on the others five, one of each kind (an absolute error bound, a relative one,
// a table, an exact root, two inputs): a family is read and decided by code that no function has a part in.
// With LIBQ_SLOW_TESTS (the weekly CI run) every function on every family.
namespace {
#ifdef LIBQ_SLOW_TESTS
constexpr bool every_function = true;
#else
constexpr bool every_function = false;
#endif
} // namespace

#define FINE_CHECK(fn, In) fine_check<In>(#fn, [](auto x, auto) { return am::fn<out>(x); })
TEST(MathInstrumentTest, fine_notches_take_the_dd_tier) {
    const counts before = read();
    const auto   sweep  = []<bool All, class sym, class open, class pos, class ge1, class out, class out22>() {
        static_assert(!engine::fp_tier_available || (engine::dd_tier<out, sym> && engine::dd_tier<out, ge1>));
        FINE_CHECK(sin, sym);
        FINE_CHECK(exp, sym);
        FINE_CHECK(log, ge1);
        FINE_CHECK(sqrt, pos);
        fine_check<sym>("atan2", [](auto x, auto y) { return am::atan2<out>(y, x); });
        if constexpr (All) {
            FINE_CHECK(cos, sym);
            FINE_CHECK(tan, sym);
            FINE_CHECK(asin, sym);
            FINE_CHECK(acos, sym);
            FINE_CHECK(atan, sym);
            FINE_CHECK(exp2, sym);
            FINE_CHECK(sinh, sym);
            FINE_CHECK(cosh, sym);
            FINE_CHECK(tanh, sym);
            FINE_CHECK(asinh, sym);
            fine_check<open>("atanh", [](auto x, auto) { return am::atanh<out22>(x); }); // (up to 21, next to ±1)
            FINE_CHECK(cbrt, sym);
            FINE_CHECK(log2, ge1);
            FINE_CHECK(log10, ge1);
            FINE_CHECK(acosh, ge1);
            fine_check<sym>("hypot", [](auto x, auto y) { return am::hypot<out>(x, y); });
            fine_check<ge1>("pow", [](auto x, auto y) { return am::pow<out>(x, y); });
            fine_check<open>("pow_base", [](auto x, auto) { return am::pow_base<3, out>(x); });
        }
    };
    sweep.operator()<every_function,
                     id<"[-1..1] 0x1p-60 round_half_away">,
                     id<"(-1..1) 0x1p-60 round_half_away">,
                     id<"[0..1] 0x1p-60 round_half_away">,
                     id<"[1..1.5] 0x1p-60 round_half_away">,
                     id<"[-4..4] 0x1p-60 round_half_away">,
                     id<"[-22..22] 0x1p-57 round_half_even">>();
    sweep.operator()<every_function,
                     id<"[-1..1] 1e-18 round_half_away">,
                     id<"(-1..1) 1e-18 round_half_away">,
                     id<"[0..1] 1e-18 round_half_away">,
                     id<"[1..1.5] 1e-18 round_half_away">,
                     id<"[-4..4] 1e-18 round_floor">,
                     id<"[-22..22] 1e-17 round_ceil">>();
    // A notch whose denominator is no double.
    sweep.operator()<every_function,
                     id<"[-1..1] 1/1000000000000000003 round_half_away">,
                     id<"(-1..1) 1/1000000000000000003 round_half_away">,
                     id<"[0..1] 1/1000000000000000003 round_half_away">,
                     id<"[1..2] 1/1000000000000000003 round_half_away">,
                     id<"[-4..4] 1/1000000000000000003 round_half_away">,
                     id<"[-22..22] 1/100000000000000003 round_toward_zero">>();
    // Past 64 bits: 2^-64 from 2^-64; 2^-80 from doubles; 10^-24 and a notch that is no power, from themselves.
    sweep.operator()<true,
                     id<"[-1..1] 0x1p-64 round_half_away">,
                     id<"(-1..1) 0x1p-64 round_half_away">,
                     id<"[0..1] 0x1p-64 round_half_away">,
                     id<"[1..1.5] 0x1p-64 round_half_away">,
                     id<"[-4..4] 0x1p-64 round_half_away">,
                     id<"[-24..24] 0x1p-64 round_half_even">>();
    sweep.operator()<every_function,
                     id<"[-1..1] 1/65536 round_half_away">,
                     id<"(-1..1) 1/65536 round_half_away">,
                     id<"[0..1] 1/65536 round_half_away">,
                     id<"[1..1.5] 1/65536 round_half_away">,
                     id<"[-4..4] 0x1p-80 round_floor">,
                     id<"[-24..24] 0x1p-80 round_half_away">>();
    sweep.operator()<every_function,
                     id<"[-1..1] 1e-24 round_half_away">,
                     id<"(-1..1) 1e-24 round_half_away">,
                     id<"[0..1] 1e-24 round_half_away">,
                     id<"[1..1.5] 1e-24 round_half_away">,
                     id<"[-4..4] 1e-24 round_ceil">,
                     id<"[-30..30] 1e-23 round_toward_zero">>();
    sweep.operator()<every_function,
                     id<"[-1..1] 1/1000000000000000000000007 round_half_away">,
                     id<"(-1..1) 1/1000000000000000000000007 round_half_away">,
                     id<"[0..1] 1/1000000000000000000000007 round_half_away">,
                     id<"[1..2] 1/1000000000000000000000007 round_half_away">,
                     id<"[-4..4] 1/1000000000000000000000007 round_half_even">,
                     id<"[-30..30] 1/1000000000000000000000007 round_half_away">>();
    EXPECT_EQ(read().Guesses, before.Guesses);
    // Past 2^94 steps from 0 the integer path stays alone.
    static_assert(!engine::dd_tier<id<"[-8..8] 0x1p-92 round_half_away">, id<"[-1..1] 0x1p-60">>);
}
#undef FINE_CHECK

// The quick kernel of sin and cos (dd.hpp), which leaves its sum as it is: of a double onto notches from 2^-41
// to 2^-58, dyadic or not, whether the output holds [-1, 1] or cuts it, for small arguments and large ones.
namespace {
template <class Out, class In, bool Quick = true>
void quick_check(const char* what) {
#ifndef LIBQ_MATH_NO_FP
    static_assert(engine::quick_first<Out, engine::fp_sin, In> == Quick);
    static_assert(engine::quick_first<Out, engine::fp_cos, In> == Quick);
    static_assert(!engine::quick_first<Out, engine::fp_sinh, In>);
#endif
    fine_check<In>(what, [](auto x, auto) { return am::sin<Out>(x); });
    fine_check<In>(what, [](auto x, auto) { return am::cos<Out>(x); });
}
} // namespace
TEST(MathInstrumentTest, the_quick_kernel_gives_the_integer_paths_results) {
    const counts before = read();
    using near = id<"[-4..4] 0x1p-20">;
    using far  = id<"[-1000..1000] 0x1p-12">;
    using fine = id<"[-8..8] 0x1p-45">;
    quick_check<id<"[-1..1] 0x1p-52 round_half_away">, near>("2^-52");
    quick_check<id<"[-1..1] 0x1p-52 round_half_even">, fine>("2^-52, half even");
    quick_check<id<"[-2..2] 0x1p-52 round_toward_zero">, far>("2^-52, large arguments");
    quick_check<id<"[-1..1] 0x1p-58 round_half_away">, near>("2^-58");
    quick_check<id<"[-1..1] 0x1p-57 round_floor">, fine>("2^-57, floor");
    quick_check<id<"[-63/64..1] 0x1p-55 round_ceil|clamp">, near>("clamped"); // (the integer path does the clamping)
    quick_check<id<"[-1..1] 1e-15 round_half_away">, near>("10^-15");
    quick_check<id<"[-1000..1000] 1e-14 round_floor">, fine>("10^-14, floor");
    quick_check<id<"[-1..1] 1/1000000000000007 round_half_even">, far>("a prime denominator");
    // A clamp decides values far past an end, on either side of 0 and with no 0 in the range.
    quick_check<id<"[-1/2..1/2] 0x1p-52 round_half_away|clamp">, near>("clamped on both sides");
    quick_check<id<"[1/4..3/4] 1e-15 round_floor|clamp">, far>("clamped above 0");
    quick_check<id<"[-3/4..-1/4] 0x1p-55 round_half_even|clamp">, fine>("clamped below 0");
    quick_check<id<"[-1/8..1/2] 0x1p-70 round_ceil|clamp">, near, false>("clamped, 2^-70");
    // Next to asin(1/2) the kernel's high part passes the end and its low part does not.
    quick_check<id<"[-7/8..1/2] 0x1p-52 round_half_away|clamp">, id<"[1072/2048..1073/2048] 0x1p-30">>("next to an end");
    // Past its bound the lean kernel goes first.
    quick_check<id<"[-1..1] 0x1p-62 round_half_away">, near, false>("2^-62");
    quick_check<id<"[-1..1] 0x1p-52 round_half_away">, id<"[-1000000..1000000] 1/8">, false>("arguments up to 10^6");
    EXPECT_EQ(read().Guesses, before.Guesses);
}

#ifndef LIBQ_MATH_NO_FP
// Which outputs hold every result, so that their range is not checked: the deduced one and wider ones.
namespace results = q::math::detail::entry::results;
static_assert(results::inside_v<results::exp, id<"[0..60] 0x1p-52">, engine::fp_exp, id<"[-4..4] 0x1p-20">>);
static_assert(!results::inside_v<results::exp, id<"[0..54] 0x1p-52">, engine::fp_exp, id<"[-4..4] 0x1p-20">>);
static_assert(!results::inside_v<results::exp, id<"[1/8..60] 0x1p-52">, engine::fp_exp, id<"[-4..4] 0x1p-20">>);
static_assert(results::inside_v<results::sin, id<"[-1..1] 0x1p-52">, engine::fp_sin, id<"[-4..4] 0x1p-20">>);
static_assert(!results::inside_v<results::sin, id<"[-1/2..1/2] 0x1p-52">, engine::fp_sin, id<"[-1/2..1/2] 0x1p-20">>);
static_assert(!results::inside_v<results::atan, id<"[-1/4..1] 0x1p-52">, engine::fp_atan, id<"[-4..4] 0x1p-20">>);
// The decision on a kernel's parts takes dyadic notches with indices of 64 bits.
static_assert(engine::decides_parts<id<"[-1..1] 0x1p-52">> && !engine::decides_parts<id<"[-1..1] 1e-15">>);
static_assert(!engine::decides_parts<id<"[-1..1] 0x1p-70">>);
#endif

// The same of exp, whose bound grows with the result, and of atan, on both sides of 1.
TEST(MathInstrumentTest, the_quick_kernels_of_exp_and_atan) {
    const counts before = read();
    const auto exps = []<class Out, class In, bool Quick = true>(const char* what) {
#ifndef LIBQ_MATH_NO_FP
        static_assert(engine::quick_first<Out, engine::fp_exp, In> == Quick);
#endif
        fine_check<In>(what, [](auto x, auto) { return am::exp<Out>(x); });
    };
    const auto atans = []<class Out, class In, bool Quick = true>(const char* what) {
#ifndef LIBQ_MATH_NO_FP
        static_assert(engine::quick_first<Out, engine::fp_atan, In> == Quick);
#endif
        fine_check<In>(what, [](auto x, auto) { return am::atan<Out>(x); });
    };
    using near = id<"[-4..4] 0x1p-20">;
    using far  = id<"[-1000000..1000000] 0x1p-12">;
    using fine = id<"[-1..1] 0x1p-48">;
    exps.operator()<id<"[0..60] 0x1p-52 round_half_away">, near>("2^-52");
    exps.operator()<id<"[0..3] 0x1p-55 round_half_even">, fine>("2^-55, half even");
    exps.operator()<id<"[0..60] 1e-15 round_floor">, near>("10^-15, floor");
    exps.operator()<id<"[0..1] 0x1p-57 round_half_away">, id<"[-700..0] 0x1p-20">>("down to e^-700");
    exps.operator()<id<"[1/2..2] 0x1p-52 round_toward_zero|clamp">, near>("clamped on both sides");
    exps.operator()<id<"[0..5] 1e-15 round_half_away|clamp">, id<"[-10..10] 0x1p-30">>("clamped");
    // An output that holds every result, though not every value of exp, is not range-checked.
    exps.operator()<id<"[1/2..2] 0x1p-55 round_ceil">, id<"[-1/2..1/2] 0x1p-40">>("the range of the input's results");
    // Results past an end by more notches than an index of 64 bits counts.
    exps.operator()<id<"[0..5] 0x1p-52 round_half_away|clamp">, id<"[-12..11] 0x1p-20">>("far past an end");
    exps.operator()<id<"[0..60] 0x1p-60 round_half_away">, near, false>("2^-60");
    atans.operator()<id<"[-2..2] 0x1p-52 round_half_away">, near>("2^-52");
    atans.operator()<id<"[-2..2] 0x1p-60 round_half_even">, far>("2^-60, large arguments");
    atans.operator()<id<"[-2..2] 0x1p-64 round_floor">, fine>("2^-64, floor");
    atans.operator()<id<"[-1000..1000] 1e-15 round_ceil">, near>("10^-15, ceil");
    atans.operator()<id<"[-1/4..1] 0x1p-55 round_toward_zero|clamp">, near>("clamped");
    // Next to the points of its table, whose steps are 1/32 of an octave from 2^-7 to 2^7; and up to 2^45, no further.
    atans.operator()<id<"[-2..2] 0x1p-60 round_half_away">, id<"[-1/8..1/8] 0x1p-12">>("the table's steps below 1/8");
    atans.operator()<id<"[-2..2] 0x1p-60 round_half_away">, id<"[-256..256] 1/2">>("the table's steps to 128");
    atans.operator()<id<"[-2..2] 0x1p-52 round_half_even">, id<"[-1/128..1/128] 0x1p-50">>("below the first point");
    atans.operator()<id<"[-2..2] 0x1p-60 round_half_away">, id<"[-0x1p45..0x1p45] 1/8">>("2^45");
    atans.operator()<id<"[-2..2] 0x1p-60 round_half_away">, id<"[-0x1p46..0x1p46] 1/8">, false>("2^46");
    atans.operator()<id<"[-2..2] 0x1p-70 round_half_away">, near, false>("2^-70");
    EXPECT_EQ(read().Guesses, before.Guesses);
}

// The same of the inverse functions and of pow.
TEST(MathInstrumentTest, the_quick_kernels_of_asin_and_asinh) {
    const counts before = read();
    const auto arcs = []<class Out, class In, bool Quick = true>(const char* what) {
#ifndef LIBQ_MATH_NO_FP
        static_assert(engine::quick_first<Out, engine::fp_asin, In> == Quick);
        static_assert(engine::quick_first<Out, engine::fp_acos, In> == Quick);
#endif
        fine_check<In>(what, [](auto x, auto) { return am::asin<Out>(x); });
        fine_check<In>(what, [](auto x, auto) { return am::acos<Out>(x); });
    };
    arcs.operator()<id<"[-2..4] 0x1p-52 round_half_away">, id<"[-1..1] 0x1p-20">>("2^-52");
    arcs.operator()<id<"[-2..4] 0x1p-58 round_half_even">, id<"[-1..1] 0x1p-53">>("2^-58, next to 1");
    arcs.operator()<id<"[-2..4] 0x1p-55 round_floor">, id<"[-1/64..1/64] 0x1p-40">>("next to 0");
    arcs.operator()<id<"[-2..4] 1e-15 round_ceil">, id<"[-1..1] 0x1p-12">>("10^-15, ceil");
    arcs.operator()<id<"[-1..1] 0x1p-52 round_toward_zero|clamp">, id<"[-1..1] 0x1p-30">>("clamped");
    arcs.operator()<id<"[-2..4] 0x1p-68 round_half_away">, id<"[-1..1] 0x1p-20">, false>("2^-68");
    const auto areas = []<class Out, class Near, class Far, class Unit, bool Quick = true>(const char* what) {
#ifndef LIBQ_MATH_NO_FP
        static_assert(engine::quick_first<Out, engine::fp_asinh, Far> == Quick);
        static_assert(engine::quick_first<Out, engine::fp_acosh, Near> == Quick);
        static_assert(engine::quick_first<Out, engine::fp_atanh, Unit> == Quick);
#endif
        fine_check<Far>(what, [](auto x, auto) { return am::asinh<Out>(x); });
        fine_check<Near>(what, [](auto x, auto) { return am::acosh<Out>(x); });
        fine_check<Unit>(what, [](auto x, auto) { return am::atanh<Out>(x); });
    };
    using past_one = id<"[1..1025/1024] 0x1p-52">;
    using wide     = id<"[-0x1p30..0x1p30] 0x1p-20">;
    using open     = id<"[-0x0.fffffffffffffp0..0x0.fffffffffffffp0] 0x1p-52">;
    using halves   = id<"[-1/2..1/2] 0x1p-20">;
    areas.operator()<id<"[-64..64] 0x1p-48 round_half_away">, id<"[1..100] 0x1p-20">, wide, halves>("2^-48");
    areas.operator()<id<"[-64..64] 0x1p-52 round_floor">, past_one, id<"[-1/8..1/8] 0x1p-54">, open>("2^-52, the ends");
    areas.operator()<id<"[-64..64] 1e-15 round_ceil">, past_one, wide, open>("10^-15");
    areas.operator()<id<"[-2..1] 0x1p-52 round_half_even|clamp">, id<"[1..100] 0x1p-20">, wide, open>("clamped");
    areas.operator()<id<"[-64..64] 0x1p-62 round_half_away">, past_one, wide, open, false>("2^-62");
    EXPECT_EQ(read().Guesses, before.Guesses);
}

TEST(MathInstrumentTest, the_quick_kernel_of_pow) {
    const counts before = read();
    // The exponent is the second value, scaled into its own grid.
    const auto powers = []<class Out, class B, class E, bool Quick = true>(const char* what) {
#ifndef LIBQ_MATH_NO_FP
        static_assert(engine::quick_pow_first<Out, B, E> == Quick);
#endif
        std::mt19937_64 g{61};
        const auto      es = fine_values<E>(g);
        std::size_t     i  = 0;
        fine_check<B>(what, [&](auto b, auto) { return am::pow<Out>(b, es[(i++ / 2 * 5) % es.size()]); });
    };
    using base = id<"[1/2..4] 0x1p-44">;
    using cube = id<"[-3..3] 0x1p-44">;
    powers.operator()<id<"[0..64] 0x1p-44 round_half_away">, base, cube>("2^-44");
    powers.operator()<id<"[0..64] 0x1p-51 round_half_even">, base, cube>("2^-51");
    powers.operator()<id<"[0..64] 0x1p-50 round_floor">, id<"[1/2..4] 1/8">, id<"[-3..3] 1/4">>("many exact ones");
    powers.operator()<id<"[1..2] 0x1p-50 round_ceil|clamp">, base, cube>("clamped");
    powers.operator()<id<"[0..4] 0x1p-50 round_half_away|clamp">, id<"[0x1p-20..16] 0x1p-20">, id<"[-12..12] 1/8">>(
      "far past an end");
    powers.operator()<id<"[0..64] 0x1p-60 round_half_away">, base, cube, false>("2^-60");
    EXPECT_EQ(read().Guesses, before.Guesses);
}

// An exact power with a root degree past 64: (2^128)^(1/128) = 2 is a
// rounding boundary of a floor or ceil output, decided exactly (no guess).
TEST(MathInstrumentTest, an_exact_power_past_root_64_is_decided) {
    using base          = id<"[1..340282366920938463463374607431768211456]">; // [1, 2^128]
    using exponent      = id<"[0..1] 1/128">;
    using down          = id<"[0..4] 1/1024 round_floor">;
    using up            = id<"[0..4] 1/1024 round_ceil">;
    const counts before = read();
    const base   b{340282366920938463463374607431768211456_g};
    EXPECT_TRUE((am::pow<down>(b, exponent{rational{1, 128}}) == 2));
    EXPECT_TRUE((am::pow<up>(b, exponent{rational{1, 128}}) == 2));
    EXPECT_EQ(read().Guesses, before.Guesses);
}

#ifndef LIBQ_MATH_NO_FP
// Under a directed mode a rational result lies on the boundary that the fast
// tiers look at. The usual ones are recognised before the integer path; next
// to them nothing changes.
namespace {
// f() with and without the fast tiers. Returns whether the integer path ran.
template <class F>
bool as_the_integer_path(const F& f) {
    const auto runs    = driver.IntegerRuns.load();
    const auto fast    = f();
    const bool ran     = driver.IntegerRuns.load() != runs;
    driver.IntegerOnly = true;
    const auto slow    = f();
    driver.IntegerOnly = false;
    EXPECT_EQ(fast, slow);
    return ran;
}

// log2 and log10 at every power of their base in In, and one step beside it.
template <class Out, class In>
void logarithms() {
    for (const int base : {2, 10})
        for (int k = -12; k <= 12; ++k) {
            const double power = std::pow(base, k);
            const auto   at    = In::try_make(power, round_half_away);
            if (!at)
                continue;
            for (const int beside : {-1, 0, 1}) {
                const auto x = In::from_step(static_cast<std::uint64_t>(at->step()) + static_cast<std::uint64_t>(beside));
                if (!x)
                    continue;
                const bool two = as_the_integer_path([&] { return am::log2<Out>(*x); });
                const bool ten = as_the_integer_path([&] { return am::log10<Out>(*x); });
                if (std::fabs(x->template to<double>() - power) < 1e-9 * power) {
                    EXPECT_FALSE(base == 2 ? two : ten) << base << "^" << k;
                }
            }
        }
}

// exp2 on all of In: 2^k is on Out's grid from `least` on.
template <class Out, class In>
void powers(int least) {
    for (const In x : values<In>) {
        const bool   ran = as_the_integer_path([&] { return am::exp2<Out>(x); });
        const double v   = x.template to<double>();
        if (v == std::floor(v) && v >= least) {
            EXPECT_FALSE(ran) << v;
        }
    }
}

// Every angle of A, in degrees: at a multiple of 30° or 45° a rational result on Out's grid is known.
template <class Out, class A>
void angles(bool halves) {
    for (const A a : values<A>) {
        const double t    = a.numerical_value_in(si::degree).template to<double>();
        const bool   sine = as_the_integer_path([&] { return am::sin<Out>(a); });
        const bool   cosi = as_the_integer_path([&] { return am::cos<Out>(a); });
        if (std::fmod(t, 90) == 0) {
            EXPECT_FALSE(sine) << t;
            EXPECT_FALSE(cosi) << t;
        }
        const double half = std::fmod(t + 3600, 180);
        if (halves && (half == 30 || half == 150)) {
            EXPECT_FALSE(sine) << t;
        }
        if (halves && (half == 60 || half == 120)) {
            EXPECT_FALSE(cosi) << t;
        }
    }
}
template <class Out, class A>
void tangents() {
    for (const A a : values<A>) {
        const double t   = a.numerical_value_in(si::degree).template to<double>();
        const bool   ran = as_the_integer_path([&] { return am::tan<Out>(a); });
        if (std::fmod(t, 45) == 0) {
            EXPECT_FALSE(ran) << t;
        }
    }
}

using dyadic = id<"[0x1p-12..4096] 0x1p-12">;
template <class Out>
void exact_results() {
    logarithms<Out, dyadic>();
    powers<Out, id<"[-20..10] 1/4">>(-20);
    angles<Out, id<"[-720..720] 5 [deg]">>(true);
    tangents<Out, id<"[-85..85] 5 [deg]">>();
}
} // namespace

TEST(MathInstrumentTest, exact_results_do_not_take_the_integer_path) {
    exact_results<id<"[-2000..2000] 0x1p-40 round_floor">>();
    exact_results<id<"[-2000..2000] 0x1p-40 round_ceil">>();
    exact_results<id<"[-2000..2000] 0x1p-40 round_toward_zero">>();
}

// Roots of cubes, of sums of squares, and powers, on every tier and under every mode (where a tie is as hard).
namespace {
template <class Out>
void exact_roots() {
    using in = id<"[-4096..4096] 1/8">;
    for (int k = -40; k <= 40; ++k) {
        const double y = k / 4.0;
        for (const int beside : {-1, 0, 1}) {
            const auto x = id<"[-1000..1000] 1/64">::try_make(y * y * y + beside / 64.0);
            if (!x)
                continue;
            const bool ran = as_the_integer_path([&] { return am::cbrt<Out>(*x); });
            if (beside == 0) {
                EXPECT_FALSE(ran) << "cbrt of " << y * y * y;
            }
        }
    }
    const int triples[][3]{{3, 4, 5}, {-5, 12, 13}, {8, -15, 17}, {0, 7, 7}, {-9, 0, 9}, {0, 0, 0}, {20, 21, 29}};
    for (const auto& t : triples)
        for (const double scale : {1.0, 0.5, 8.0}) {
            const auto x = *in::try_make(t[0] * scale), y = *in::try_make(t[1] * scale);
            EXPECT_FALSE(as_the_integer_path([&] { return am::hypot<Out>(x, y); })) << t[2] * scale;
        }
    (void)as_the_integer_path([&] { return am::hypot<Out>(in{1}, in{1}); });
    using base     = id<"[1/8..512] 1/8">;
    using exponent = id<"[-10..10] 1/8">;
    for (const double b : {0.125, 0.25, 0.5, 1.0, 1.5, 2.0, 2.25, 3.0, 4.0, 9.0, 16.0, 81.0, 256.0, 100.0})
        for (const exponent e : values<exponent>) {
            const double v   = std::pow(b, e.template to<double>());
            const bool   ran = as_the_integer_path([&] { return am::pow<Out>(*base::try_make(b), e); });
            if (v <= 2000 && v * 64 == std::floor(v * 64)) {
                EXPECT_FALSE(ran) << b << "^" << e.template to<double>();
            }
        }
    for (const id<"[-6..10] 1/2"> e : values<id<"[-6..10] 1/2">>) {
        const double t   = e.template to<double>();
        const bool   two = as_the_integer_path([&] { return am::pow_base<2, Out>(e); });
        const bool   ten = as_the_integer_path([&] { return am::pow_base<10, Out>(e); });
        if (t == std::floor(t)) {
            EXPECT_FALSE(two) << "2^" << t;
            if (t >= 0) {
                EXPECT_FALSE(ten) << "10^" << t;
            }
        }
    }
}
} // namespace

TEST(MathInstrumentTest, exact_roots_and_powers) {
    exact_roots<id<"[-2000..2000] 0x1p-40 round_floor|clamp">>();
    exact_roots<id<"[-2000..2000] 0x1p-50 round_ceil|clamp">>();
    exact_roots<id<"[-2000..2000] 0x1p-20 round_toward_zero|clamp">>();
    exact_roots<id<"[-2000..2000] 1/1000 round_half_away|clamp">>();
    exact_roots<id<"[-2000..2000] 1/2 round_half_even|clamp">>();
}

// Inputs on decimal grids: 0.5 is a double there, 0.1 is not.
TEST(MathInstrumentTest, exact_roots_on_decimal_grids) {
    using tenths = id<"[0..100] 1/10">;
    using out    = id<"[0..2000] 1/1000 round_floor|clamp">;
    for (const tenths x : values<tenths>) {
        const double v   = x.to<double>();
        const bool   ran = as_the_integer_path([&] { return am::pow<out>(x, id<"[0..2] 1/2">{2}); });
        (void)as_the_integer_path([&] { return am::cbrt<out>(x); });
        (void)as_the_integer_path([&] { return am::hypot<out>(x, tenths{4}); });
        if (v > 0 && v * 2 == std::floor(v * 2)) {
            EXPECT_FALSE(ran) << v;
        }
    }
}

// Outputs of the double tier, on grids without a power of two, and results that miss the grid.
TEST(MathInstrumentTest, exact_results_on_other_grids) {
    using quarters  = id<"[-2000..2000] 1/4 round_floor">;
    using millionth = id<"[-2000..2000] 1/1000000 round_floor">;
    logarithms<quarters, dyadic>();
    logarithms<millionth, id<"[1/1000..100000] 1/1000">>();
    logarithms<millionth, id<"[5..5000] 5">>();
    powers<quarters, id<"[-20..10] 1/5">>(-2);
    powers<millionth, id<"[-20..10] 2">>(-6);
    angles<millionth, id<"[-720..720] [deg]">>(true);
    angles<id<"[-1000..1000] round_floor">, id<"[-720..720] 15 [deg]">>(false);
    tangents<quarters, id<"[95..265] [deg]">>();
}
#endif
