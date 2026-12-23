// EXPECT: a character or a bool is no number
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A comparison takes no bool either.
#include <q/id.hpp>

using namespace q;

int main() {
    const id<"[0..1]"> x{1};
    return x == true;
}
