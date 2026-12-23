// EXPECT: a character or a bool is no number
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// '5' is 53 in ASCII: a character is converted to a number first.
#include <q/id.hpp>

using namespace q;

int main() {
    id<"[0..100]"> x{'5'};
    (void)x;
}
