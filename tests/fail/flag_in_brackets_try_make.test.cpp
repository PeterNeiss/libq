// EXPECT: a flag is an argument
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// As flag_in_brackets_with, for try_make.
#include <q/id.hpp>

using namespace q;

int main() {
    auto x = id<"[0..9]">::try_make<clamp>(12);
    (void)x;
}
