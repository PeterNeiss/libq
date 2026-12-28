// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Stores, products and sums of counts past 32 and 64 bits, by the fast paths and by the exact ones.
#include "fast_paths.hpp"

#include <cstdint>
#include <random>

namespace fast_path_tests {

TEST(FastPathTest, stores_of_wide_counts_match_the_exact_store) {
    count_stores<wave50, id<"[-4..4] 0x1p-60">>();
    count_stores<id<"[-1..1] 1/1000000007">, id<"[-1.25..1.25] 0x1p-61">>();  // a prime denominator
    count_stores<id<"[-21..21] 7/10000000000">, wave50>();                      // a notch with a numerator
    count_stores<id<"[1/7..50/7] 1/14">, id<"[-1/3..29/3] 1/1000000007000000000">>();       // off 0 on both sides
    count_stores<id<"[0..1000] 0x1p-50">, id<"[-5e8..5e8] 1e-17">>();         // three limbs, past the 64-bit rational
    count_stores<id<"[-9e18..9e18]">, id<"[-0x1p100..0x1p100] 1/1000">>();    // a wide raw
}
TEST(FastPathTest, products_of_wide_counts_match_the_exact_store) {
    count_products<wave50, wave50, wave50>();
    count_products<id<"[-2500..2500] 1e-15">, id<"[-50..50] 1e-17">, id<"[-50..50] 1e-17">>();
    count_products<id<"[0..0x1p36] 0x1p-4">, id<"[0..262144] 0x1p-14">, id<"[0..262144] 0x1p-14">>();
    count_products<id<"[-10..10] 1/3">, id<"[1/7..50/7] 1/14">, wave50>();
    count_products<q16_16, q16_16, q16_16>();
    count_products<id<"[-60000..60000] 0x1p-36">, id<"[-30000..30000] 1/10000">, wave50>(); // Den = 5^4·2^18
    count_products<id<"[-1000..1000] 1/3486784401">, id<"[-9e18..9e18]">, id<"[-9e18..9e18]">>(); // three limbs
}
// The product of two counts of up to 64 bits, exact in two limbs and in more: its signs and its ends.
template <class A, class B>
void exact_products() {
    for (const A& x : samples<A>(40))
        for (const B& y : samples<B>(40))
            EXPECT_EQ(bd::exact_of(x * y), bd::exact_of(x) * bd::exact_of(y))
                << bd::exact_to_string(bd::exact_of(x)) << ' ' << bd::exact_to_string(bd::exact_of(y));
}
TEST(FastPathTest, wide_products_are_exact) {
    using all  = id<"[-9223372036854775808..9223372036854775807]">;
    using upto = id<"[0..18446744073709551615]">; // past int64
    exact_products<all, all>();
    exact_products<all, upto>();
    exact_products<upto, upto>();
    exact_products<wave50, wave50>();
    exact_products<all, id<"[1/7..50/7] 1/14">>();
    exact_products<id<"[-0x1p100..0x1p100] 1/1000">, all>(); // four limbs
}
// The sum of a constant and a rate times a number, a + r·t: its lattice misses 0, so its unit is finer than its notch
// and the raw is an exact quotient, here of 128 bits.
template <class A, class R, class T>
void exact_sums() {
    using term = decltype(R{} * T{});
    using sum  = decltype(A{} + term{});
    constexpr grid_number unit{gcd(bd::unit_of<A>, bd::unit_of<term>)};
    static_assert(bd::divides_units<sum, unit>);
    static_assert(bd::is_wide_int_v<bd::index_work_t<sum, A, unit, term, unit, unit>>);
    for (const T& t : samples<T>(300)) {
        EXPECT_EQ(bd::exact_of(A{} + R{} * t), bd::exact_of(A{}) + bd::exact_of(R{}) * bd::exact_of(t));
        EXPECT_EQ(bd::exact_of(A{} - R{} * t), bd::exact_of(A{}) + -(bd::exact_of(R{}) * bd::exact_of(t)));
    }
}
TEST(FastPathTest, sums_off_zero_are_exact) {
    using t52 = id<"[-50..50] 0x1p-52">;
    exact_sums<id<"[5249/50000]">, id<"[-537899/100000]">, t52>();
    exact_sums<id<"[1157/2000]">, id<"[2645719/2000]">, t52>();
    exact_sums<id<"[-1/3]">, id<"[1000000007]">, t52>();
    exact_sums<id<"[1/3]">, id<"[1/5]">, id<"[-0x1p30..0x1p30] 0x1p-40">>(); // a raw past 64 bits
    exact_sums<id<"[1/7]">, id<"[22/7]">, id<"[-1000000000..1000000000] 1/1000000007">>();
}
// Sums into an unsafe 64-bit number whose exact range passes int64: its low bits, forward and back.
TEST(FastPathTest, unsafe_sums_of_64_bits_match_the_exact_sum) {
    using total = id<"[-9e18..9e18] unsafe">;
    using index = id<"[-1/3..8999999999999999999/3] 1 unsafe">; // counts from its lower limit
    std::mt19937_64 gen{9};
    const auto      run = [&]<class T, class D>(T t, D) {
        auto exact = bd::exact_of(t);
        for (int i = 0; i < 2000; ++i) {
            const std::int64_t r = static_cast<std::int64_t>(gen()) >> 14;
            const D d = D::from_raw(static_cast<bd::raw_t<D>>(std::signed_integral<bd::raw_t<D>> || r > 0 ? r : -r), unsafe);
            if (i % 3 != 0) { // it stays far inside, and the exact sum of the types does not
                t += d;
                exact = exact + bd::exact_of(d);
            } else {
                t -= d;
                exact = exact + -bd::exact_of(d);
            }
            ASSERT_EQ(bd::exact_of(t), exact) << i;
        }
    };
    run(total{0}, id<"[-9e18..9e18]">{});
    run(total{0}, id<"[1000..18000000000000000000]">{}); // a delta that counts from 1000
    run(index::from_raw(1'500'000'000'000'000'000, unsafe), id<"[-9e18..9e18]">{});
}
} // namespace fast_path_tests
