// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: a function rounds once, onto the grid it returns.
#include "qty.hpp"

#include <q/math.hpp>

#include <type_traits>

using namespace q;

int main() {
    // [listing]
    using angle = qty<"[-8..8] 1/16384 round_half_away">;
    auto s = math::sin(angle{1});                 // 0.84149169921875, the nearest 1/16384
    static_assert(grid_of<decltype(s)> == grid{{-1, 1}, per<(1 << 14)>});
    auto c = math::cos<per<(1 << 8)>>(angle{1});  // 0.5390625: a coarser notch, named

    using level = qty<"[0..4] 1/256 round_half_away">;
    auto r = math::sqrt(level{2.25});  // 1.5, on [0, 2]
    // math::sqrt(qty<"[-4..4] 1/256 round_half_away">{2.25}) does not compile:
    // the grid reaches below 0, so take abs(x) or store x into a non-negative grid first
    // [/listing]
    if (s != 0.84149169921875_q || c != 0.5390625_q)
        return 1;
    if (r != 1.5_q)
        return 1;
    return 0;
}
