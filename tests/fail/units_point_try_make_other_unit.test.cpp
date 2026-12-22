// EXPECT: and check it with exact_cast
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// 300 in kelvin into a point type in degrees names no origin, as for its constructor.
#include <q/units.hpp>

int main() {
    using namespace q;
    auto t = id<"[-40..60] [deg_C] @ice_point">::try_make(300, si::kelvin);
    (void)t;
}
