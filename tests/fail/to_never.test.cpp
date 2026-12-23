// EXPECT: no value of the grid is an integer of this type
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// to<T> of a num that never is an integer.
#include <q/id.hpp>

using namespace q;

int main() {
    const id<"[0.5..9.5] 1"> half{4.5_q};
    (void)half.to<int>();
}
