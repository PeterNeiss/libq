// EXPECT: a flag is an argument
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// As flag_in_brackets_with, for a quantity.
#include <q/units.hpp>

using namespace q;

int main() {
    error ec{};
    id<"[0..9] 1/2 [m]"> x{2.5, si::metre};
    x.on_error<round_floor>(ec) = x;
}
