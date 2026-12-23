// EXPECT: this can never succeed: no value of the source lies on the target
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// 5.5 m into whole metres.
#include <q/units.hpp>

using namespace q;

int main() {
    (void)id<"[0..100] [m]">::try_make(550_q, si::centi(si::metre));
}
