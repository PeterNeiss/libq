// EXPECT: this can never succeed: no value of the source lies on the target
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The same through on_error.
#include <q/id.hpp>

using namespace q;

int main() {
    id<"[0..10]"> x{3};
    error         ec{};
    x.on_error(ec) = 2.5_q;
}
