// EXPECT: a flag is an argument - write f
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// As flag_in_brackets_with, for a math function.
#include <q/math.hpp>

using namespace q;

int main() {
    auto y = math::exp<round_floor>(id<"[0..1] 1/64">{0.5});
    (void)y;
}
