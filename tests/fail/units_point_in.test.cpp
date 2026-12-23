// EXPECT: a point in another unit is p.point_in
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// 20 degrees Celsius counted from the ice point are 20 K from there, but 293.15 K.
#include <q/units.hpp>

using namespace q;

int main() {
    const id<"[-40..60] [deg_C] @ice_point"> t{20, si::degree_Celsius};
    (void)t.in(si::kelvin);
}
