// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: arcs and roots of quantities, rounded once in the unit that is named.
#include "qty.hpp"

#include <q/units.hpp>
#include <q/units/math.hpp>

using namespace q;

int main() {
    // [listing]
    using metres  = qty<"[-1000..1000] 1/10 [m]">;
    using bearing = qty<"[-180..180] 1/100 [deg] round_half_away">;
    metres east{300, si::metre}, north{400, si::metre};

    auto b = math::atan2<bearing>(east, north);          // 36.87°, rounded once, in degrees
    auto d = math::hypot(east, north, round_half_away);  // 500 m
    // [/listing]
    if (b.numerical_value_in(si::degree) != 36.87_q || d.numerical_value_in(si::metre) != 500)
        return 1;
    return 0;
}
