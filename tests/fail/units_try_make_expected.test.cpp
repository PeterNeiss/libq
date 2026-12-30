// EXPECT: store its value with value_cast<Q>
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// try_make takes no std::expected quantity.
#include <q/units.hpp>

using namespace q;

int main() {
    using length = id<"[0..10] [m]">;
    const length a{3_q * si::metre}, b{4_q * si::metre};
    (void)length::try_make(value_cast<length>(a + b));
}
