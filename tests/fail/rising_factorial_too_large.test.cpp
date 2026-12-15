// EXPECT: the result would pass 16384 bits
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The result's limit is computed while compiling: 10^18 · (10^18 + 1) ··· of 300 factors has about
// 17940 bits, past math::detail::max_count_bits. (As for factorial, whose limit takes 1755 factors to
// pass it, and the compiler three times as long.)
#include <q/id.hpp>
#include <q/math.hpp>

int main() {
    using namespace q;
    (void)math::rising_factorial(id<"[0..1'000'000'000'000'000'000]">{}, id<"[0..300]">{});
}
