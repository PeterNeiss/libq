// EXPECT: a flag is an argument
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The spelling of 0.14: the message names the new one.
#include <q/id.hpp>

using namespace q;

int main() {
    id<"[0..9]"> x{5};
    x.with<clamp>() = 12;
}
