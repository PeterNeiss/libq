// EXPECT: store a point with value_cast<P>
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A point names its unit and origin: try_make takes a number.
#include <q/units.hpp>

using namespace q;

int main() {
    using celsius = id<"[0..100] [deg_C] @ ice_point">;
    const celsius p{20_q, si::degree_Celsius};
    (void)celsius::try_make(p, clamp);
}
