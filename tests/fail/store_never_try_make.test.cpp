// EXPECT: this can never succeed: no value of the source lies on the target
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A store that reports needs a source with some value on the grid: 0.5, 1.5, … has no integer.
#include <q/id.hpp>

using namespace q;

int main() {
    const id<"[0.5..9.5] 1"> half{4.5_q};
    (void)id<"[0..10]">::try_make(half);
}
