// EXPECT: units: \+\+ and -- may step out of this quantity's number
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A point's ++ says what to do instead, as a quantity's does.
#include <q/units.hpp>

int main() {
    q::id<"[-40..60] [deg_C] @ice_point"> t{20, q::si::degree_Celsius};
    ++t;
}
