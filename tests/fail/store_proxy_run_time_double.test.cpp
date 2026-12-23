// EXPECT: is not a constant expression
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Through a proxy without a report channel a double is a constant only.
#include <q/id.hpp>

using namespace q;

int main(int argc, char**) {
    id<"[0..100]"> x{0};
    x.with(round_floor) = argc * 0.5;
}
