// EXPECT: this can never succeed: no value of the source lies on the target
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// exact_cast of a value that is known not to fit.
#include <q/id.hpp>

using namespace q;

int main() {
    (void)exact_cast<id<"[0..10]">>(2.5_q);
}
