// EXPECT: write q::math::abs.x., from <q/math.hpp>
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// min and max are found by argument-dependent lookup, abs is not: the message names it.
#include <q/id.hpp>

int main() {
    using namespace q::literals;
    auto a = abs(q::id<"[-5..5] 1/2">{-2_q});
    (void)a;
}
