// EXPECT: a flag is an argument
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// As flag_in_brackets_with, for to<T>.
#include <q/id.hpp>

using namespace q;

int main() {
    const id<"[0..9] 1/2"> x{2.5};
    auto n = x.to<int, round_floor>();
    (void)n;
}
