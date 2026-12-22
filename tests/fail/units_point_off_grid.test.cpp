// EXPECT: the point, in this unit and from this origin, may fall off this type's grid
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// 0 ... 500 K does not fit -40 ... 60 degrees: the store names clamp, a rounding mode or exact_cast.
#include <q/units.hpp>

int main() {
    using namespace q;
    const id<"[0..500] 1/100 [K] @absolute_zero"> k{300, si::kelvin};
    id<"[-40..60] 1/10 [deg_C] @ice_point">       t{k};
    (void)t;
}
