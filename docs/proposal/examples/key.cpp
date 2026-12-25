// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: a type is its text, and every spelling of one grid is one type.
#include "qty.hpp"

#include <q/id.hpp>

#include <type_traits>

using namespace q;

int main() {
    // [listing]
    using digit    = qty<"[0..9]">;         // 0, 1, …, 9
    using quarters = qty<"[0..10) 1/4">;    // 0, 1/4, …, 39/4
    using heading  = qty<"[0..360) wrap">;  // 0 … 359, modular
    using ratio    = qty<"[0..1] 1/1000 clamp|round_half_away">;

    static_assert(std::is_same_v<qty<"(-1..10)">, digit>);       // one grid, one type
    static_assert(std::is_same_v<qty<key{grid{0, 9}}>, digit>);  // from values, for generic code
    static_assert(sizeof(digit) == 1 && sizeof(ratio) == 2);
    // [/listing]
    if (lower_of<digit> != 0 || upper_of<quarters> != per<4> * 39 || upper_of<heading> != 359 || notch_of<ratio> != per<1000>)
        return 1;
    return 0;
}
