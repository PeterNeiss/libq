// EXPECT: a dynid compares exactly
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <q/dynid.hpp>
bool f(const q::dynid& x) { return x == 0.1; }
