// EXPECT: store a quantity with value_cast<Q>
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A sum of two lengths has its unit: try_make takes a number.
#include <q/units.hpp>

using namespace q;

int main() {
    using length = id<"[0..10] [m]">;
    const length a{3_q * si::metre}, b{4_q * si::metre};
    (void)length::try_make(a + b);
}
