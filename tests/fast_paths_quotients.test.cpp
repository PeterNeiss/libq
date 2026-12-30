// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The fast paths on wide counts, continued: quotients, constant divisors, small counts, the store into an error_set,
// doubles next to ties, comparisons and hooks, against the exact paths.
#include "fast_paths.hpp"

#include <cmath>
#include <cstdint>
#include <limits>
#include <random>

namespace fast_path_tests {
// Numerators past 64 bits whose divisor is odd·2^s, with s large enough for 64 bits past the shift and just too small,
// and divisors past 64 bits themselves: a product of two.
template <int Bits, int Twos>
using odd_and_twos = id<key{grid{{-power<Bits>, power<Bits>}, bd::rational{1, 625} * grid_number{1} / power<Twos>}}>;
TEST(FastPathTest, constant_divisors_with_twos_match_the_exact_store) {
    using coarse = id<"[-1000..1000] 1/16">;
    [&]<int... D>(std::integer_sequence<int, D...>) {
        (count_stores<coarse, odd_and_twos<12, 28 + 4 * D>>(), ...);
        (count_stores<id<"[-60000..60000] 0x1p-36">, odd_and_twos<13 + D, 54>>(), ...);
    }(std::make_integer_sequence<int, 6>{});
}
// R's values at every half notch of L around 0, and up to three of R's own steps beside it.
template <class L, class R>
void next_to_ties() {
    using W = bd::wide_sint<4>;
    const W zero = static_cast<W>(bd::exact_quotient(-lower_of<R>, notch_of<R>));
    const W half = static_cast<W>(bd::exact_quotient(notch_of<L>, notch_of<R> * grid_number{2}));
    under_every_policy([&]<policy_flag F>() {
        if constexpr (bd::may_store<L, R, F>)
            for (int k = -7; k <= 7; ++k)
                for (int d = -3; d <= 3; ++d) {
                    const R x = R::from_raw(bd::raw_of_slot<R>(zero + W{k} * half + W{d}), unsafe);
                    same_result<L, F>(fast_store<L, F>(x), exact_store<L, F>(x), x);
                }
    });
}
template <int Twos>
using past_64_bits = id<key{grid{{grid_number{-2}, grid_number{2}},
                                 grid_number{1} / (grid_number{81} * grid_number{298023223876953125} * power<Twos>)}}>;
TEST(FastPathTest, constant_divisors_past_64_bits_match_the_exact_store) {
    count_stores<id<"[-1..1] 0x1p-50">, past_64_bits<43>>();
    count_stores<id<"[-1..1] 0x1p-20">, past_64_bits<10>>();
    count_stores<id<"[-1..1] 1/1000">, past_64_bits<3>>();
    next_to_ties<id<"[-1..1] 0x1p-40">, past_64_bits<43>>();
    next_to_ties<id<"[-1..1] 0x1p-8">, past_64_bits<10>>();
    next_to_ties<id<"[-60000..60000] 0x1p-36">, odd_and_twos<13, 54>>(); // and one of 64 bits past a shift
}
TEST(FastPathTest, quotients_of_wide_counts_match_the_exact_store) {
    count_quotients<q16_16, q16_16, q16_16>();
    count_quotients<id<"[0..262144] 0x1p-14">, id<"[-0x1p28..0x1p28] 0x1p-12">, id<"[-0x1p24..0x1p24] 0x1p-20">>();
    count_quotients<id<"[-10..10] 1/3">, wave50, id<"[-1..1] 1/1000">>();
    count_quotients<id<"[-9e18..9e18]">, id<"[-9e18..9e18]">, id<"[-1000..1000] 1/8">>();
    count_quotients<id<"[-100..100] 1/7">, id<"[1/7..50/7] 1/14">, id<"[-9/2..11/2]">>();
    // periods of 2^k: a mask folds them
    count_quotients<id<"[-0x1p20..0x1p20) 1/4096">, q16_16, q16_16>();
    count_quotients<id<"[-3..4]">, id<"[-1e9..1e9] 1/4">, id<"[-1000..1000] 1/8">>();
    count_quotients<id<"[0..0x1p40) 1/1024">, id<"[-1e9..1e9] 1/4">, id<"[-1000..1000] 1/8">>();
}
// Small counts, every value of both grids: the 32-bit lanes, and the quotients through a double.
TEST(FastPathTest, small_counts_match_the_exact_store) {
    using half   = id<"[-7..7] 1/2">;
    using third  = id<"[-5/3..4] 1/3">;
    using whole  = id<"[-20..20]">;
    using narrow = id<"[-1..3/2] 1/4">;         // most values pass its limits
    using off    = id<"[-7/3..29/3] 1/2">;      // off 0
    using above  = id<"[3..21] 3/2">;
    count_stores<narrow, id<"[-5..5] 1/12">>();
    count_stores<off, id<"[-5..5] 1/12">>();
    count_stores<above, id<"[-9/2..9/2] 1/7">>();
    count_stores<id<"[-5..5] 5/3">, whole>();
    count_products<narrow, half, third>();
    count_products<off, whole, third>();
    count_products<above, half, half>();
    count_products<id<"[-3..3] 1/7">, off, narrow>();
    count_quotients<narrow, half, third>();
    count_quotients<whole, half, narrow>();
    count_quotients<id<"[0..5] 1/3">, id<"[0..9] 1/2">, id<"[1..12]">>();
    count_quotients<id<"[-3..3] 1/5">, off, whole>();
}
// The store into an error_set, without a branch, in the narrowest integers: against the checked one, for raws of every
// width, with offsets and factors between the two grids.
template <class L, class R>
void recorded_stores() {
    const auto v = samples<R>(200);
    for (const L& before : {samples<L>(0).front(), samples<L>(0).back()})
        for (const R& x : v) {
            error_set set;
            L         got     = before;
            got.on_error(set) = x;
            const auto want = L::try_make(x);
            EXPECT_EQ(got, want.value_or(before)) << bd::exact_to_string(bd::exact_of(x));
            EXPECT_EQ(set.empty(), want.has_value()) << bd::exact_to_string(bd::exact_of(x));
            if (!want) {
                EXPECT_TRUE(set.contains(want.error()));
            }
        }
}
TEST(FastPathTest, stores_into_an_error_set_match_the_checked_store) {
    recorded_stores<id<"[0..200]">, id<"[0..255]">>();
    recorded_stores<id<"[0..200]">, id<"[0..256]">>();
    recorded_stores<id<"[0..200]">, id<"[-1..400]">>();
    recorded_stores<id<"[-100..100]">, id<"[-128..127]">>();
    recorded_stores<id<"[-128..127]">, id<"[-256..254]">>();
    recorded_stores<id<"[-32768..32767]">, id<"[-65536..65534]">>();
    recorded_stores<id<"[0..65535]">, id<"[0..131070]">>();
    recorded_stores<id<"[1000..1100]">, id<"[900..1200]">>();                 // offsets
    recorded_stores<id<"[0..60] 1/4">, id<"[-10..70]">>();                    // a factor of 4
    recorded_stores<id<"[-1000..1000] 1/65536">, id<"[-1001..1001] 1/256">>();
    recorded_stores<id<"[1/2..201/2] 1">, id<"[-7/2..401/2] 1">>();
    recorded_stores<id<"[0..2147483647]">, id<"[-1..2147483648]">>();
    recorded_stores<id<"[-2147483648..2147483647]">, id<"[-4294967296..4294967294]">>();
    recorded_stores<id<"[-4e18..4e18]">, id<"[-4.5e18..4.5e18]">>();
}
// Counts whose numerators end just below and just above 31, 63 and 127 bits, where the work type changes.
template <int Bits>
using about = id<key{grid{{-power<Bits>, power<Bits>}, bd::rational{1, 5}}}>;
template <int Bits>
void bordering_counts() {
    [&]<int... D>(std::integer_sequence<int, D...>) {
        (count_stores<id<"[-1000..1000] 1/8">, about<Bits - 8 + D>>(), ...);
    }(std::make_integer_sequence<int, 5>{});
}
TEST(FastPathTest, counts_at_the_borders_of_the_work_types) {
    bordering_counts<31>();
    bordering_counts<63>();
    bordering_counts<127>();
}
// Doubles next to every tie and every notch of a few steps, at notches that a double holds and at others:
// adding a half before the floor would round the greatest double below 1/2 up.
template <class L, policy_flag F>
void ties_of_doubles() {
    const double notch = bd::point_v<notch_of<L>>.template to<double>();
    for (int k = -9; k <= 9; ++k)
        for (const double at : {k * notch, (k + 0.5) * notch}) {
            double down = at, up = at;
            for (int i = 0; i < 3; ++i) {
                expect_same<L, F>(down, "below");
                expect_same<L, F>(up, "above");
                down = std::nextafter(down, -1e300), up = std::nextafter(up, 1e300);
            }
        }
    expect_same<L, F>(-0.0, "-0");
}
TEST(FastPathTest, doubles_next_to_ties_match_the_exact_store) {
    under_every_policy([]<policy_flag F>() {
        ties_of_doubles<id<"[-100..100]">, F>();
        ties_of_doubles<id<"[-5..5]">, F>();
        ties_of_doubles<id<"[-4..4] 0x1p-20">, F>();
        ties_of_doubles<id<"[-4..4] 1/10">, F>();
        ties_of_doubles<id<"[-0x1p40..0x1p40] 0x1p20">, F>();
        ties_of_doubles<id<"[0..200] 1/3">, F>();
        ties_of_doubles<id<"[-9e18..9e18]">, F>();
        ties_of_doubles<id<"[-64..64] 4">, F>();     // past a notch of 1 the least doubles have no quotient
        ties_of_doubles<id<"[-600..600] 60">, F>();
    });
}
// Steps so fine that a double has only a few bits left below them: one value in eight or more lies on a half as a double,
// and the error of the product decides.
template <class L, policy_flag F>
void near_halves(double most) {
    const double                           k = 1 / bd::point_v<notch_of<L>>.template to<double>();
    std::mt19937_64                        gen{9};
    std::uniform_real_distribution<double> any{-most, most};
    int                                    halves = 0;
    for (int i = 0; i < 2000; ++i) {
        const double v = any(gen), x = v * k;
        halves += std::fabs(x - std::trunc(x)) == 0.5;
        expect_same<L, F>(v, "fine steps");
    }
    EXPECT_GT(halves, 100);
}
TEST(FastPathTest, doubles_that_the_product_puts_on_a_half) {
    under_every_policy([]<policy_flag F>() {
        near_halves<id<"[-90..90] 1e-13">, F>(89.9);
        near_halves<id<"[-180..180) 1e-13">, F>(179.9);
        near_halves<id<"[-1000..1000] 1/700000000000">, F>(999);
        near_halves<id<key{grid{{bd::rational{-1801, 20}, 90}, bd::rational{1, 10000000000000}}}>, F>(89.9);
    });
}
// Notches past 2^-51: v·K in 128 bits.
template <class L, policy_flag F>
void fine_doubles() {
#if LIBQ_HAS_INT128
    static_assert(bd::double_plan_of<grid_of<L>, round_half_even, false>.Kernel == bd::double_kernel::fine);
#endif
    std::mt19937_64 gen{5};
    ties_of_doubles<L, F>();
    const double lo = bd::point_v<lower_of<L>>.template to<double>(), hi = bd::point_v<upper_of<L>>.template to<double>();
    for (const double at : {lo, hi, 0.0, 1.0, 0.1, 5e-324, 0x1p-1022, 0x1p-120, 0x1p-74, 0x1p-60}) {
        expect_same<L, F>(at, "end");
        expect_same<L, F>(-at, "end");
        expect_same<L, F>(std::nextafter(at, 1e300), "end");
        expect_same<L, F>(std::nextafter(at, -1e300), "end");
    }
    for (int i = 0; i < 300; ++i) {
        const double v = std::ldexp(static_cast<double>(static_cast<std::int64_t>(gen())), -63 - static_cast<int>(gen() % 70));
        expect_same<L, F>(v * hi, "random");
        expect_same<L, F>(v, "random");
    }
}
TEST(FastPathTest, doubles_onto_fine_notches_match_the_exact_store) {
    under_every_policy([]<policy_flag F>() {
        fine_doubles<id<"[-50..50] 1e-17">, F>(); // the slot passes int64
        fine_doubles<id<"[0..1) 1e-18">, F>();
        fine_doubles<id<"[0..200] 1/30000000000000001">, F>();
        fine_doubles<id<"[-5e8..5e8] 1e-10">, F>();
    });
}
// Comparisons whose common units pass 64 bits, of two nums and of a num and a scalar: against the exact values.
template <class A, class B>
void exact_order() {
    for (const A& x : samples<A>(60))
        for (const B& y : samples<B>(60)) {
            const auto a = bd::exact_of(x), b = bd::exact_of(y);
            EXPECT_EQ(x == y, a == b) << bd::exact_to_string(a) << ' ' << bd::exact_to_string(b);
            EXPECT_EQ(x < y, a < b) << bd::exact_to_string(a) << ' ' << bd::exact_to_string(b);
            EXPECT_EQ(y < x, b < a) << bd::exact_to_string(a) << ' ' << bd::exact_to_string(b);
        }
}
TEST(FastPathTest, wide_comparisons_match_the_exact_order) {
    exact_order<id<"[-4..4] 0x1p-60">, id<"[-1..1] 1/1000000007">>();
    exact_order<id<"[-9e18..9e18]">, id<"[-8..8] 0x1p-60">>();
    exact_order<id<"[-0x1p100..0x1p100] 1/1000">, id<"[-5e8..5e8] 1e-17">>();
    exact_order<id<"[-0x1p100..0x1p100] 1/1000">, id<"[-0x1p100..0x1p100] 1/8">>();
    exact_order<id<"[1/7..50/7] 1/14">, id<"[-1/3..29/3] 1/1000000007000000000">>();
}
TEST(FastPathTest, wide_nums_against_scalars) {
    using wide = id<"[-0x1p100..0x1p100] 1/1000">;
    const std::int64_t ends[] = {std::numeric_limits<std::int64_t>::min(), -1, 0, 1, 7,
                                 std::numeric_limits<std::int64_t>::max()};
    for (const wide& x : samples<wide>(100)) {
        const auto a = bd::exact_of(x);
        for (const std::int64_t n : ends) {
            const auto b = bd::exact_of(n);
            EXPECT_EQ(x == n, a == b) << bd::exact_to_string(a) << ' ' << n;
            EXPECT_EQ(x < n, a < b) << bd::exact_to_string(a) << ' ' << n;
            EXPECT_EQ(x > n, b < a) << bd::exact_to_string(a) << ' ' << n;
        }
    }
    for (const std::int64_t n : ends) {
        const wide x{n};
        EXPECT_TRUE(x == n && !(x < n) && !(x > n)) << n;
        EXPECT_TRUE(wide::try_make(0.001_q).value() + x > n) << n;
    }
}
// The hooks still hear of what passes the limits, by the exact overshoot and carry.
TEST(FastPathTest, hooks_of_wide_counts) {
    using fine = id<"[-4..4] 0x1p-60">;
    using fold = id<"[-2..2) 0x1p-50 round_floor">;
    const fine x{3.5_q};
    id<"[-2..2] 0x1p-50 round_floor"> y;
    double over{}, turns{};
    y.on_clamp([&](auto&, auto by) { over = by.template to<double>(); }) = x;
    EXPECT_EQ(y, 2_q);
    EXPECT_EQ(over, 1.5);
    fold z;
    z.on_wrap([&](auto&, auto by) { turns = by.template to<double>(); }) = x;
    EXPECT_EQ(z, -0.5_q);
    EXPECT_EQ(turns, 1);
}
} // namespace fast_path_tests
