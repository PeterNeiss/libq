// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: a range follows its unit and its origin.
#include "qty.hpp"

#include <q/units.hpp>
#include <q/units/international.hpp>
#include <q/units/math.hpp>

#include <type_traits>

using namespace q;

int main() {
    // [listing]
    using body = qty<"[30..45] 1/10 [deg_C] @ice_point">;  // a clinical thermometer
    body t{36.6_q, si::degree_Celsius};

    auto k = t.point_in(si::kelvin);                        // 309.75 K: the range moved with the origin
    static_assert(lower_of<decltype(k)>.quantity_from_zero() == 303.15_q * si::kelvin);
    auto f = t.point_in(international::degree_Fahrenheit);  // 97.88 ℉, on [86, 113]

    using bearing = qty<"[0..360) [deg] wrap">;
    bearing b{350, si::degree};
    b += 20_q * si::degree;                                                      // 10°
    auto rad = value_cast<si::radian, qty<"[0..7] 1/1000 round_half_away">>(b);  // 0.175 rad
    // [/listing]
    if (k.quantity_from_zero().numerical_value_in(si::kelvin) != 309.75_q ||
        f.quantity_from_origin().numerical_value_in(international::degree_Fahrenheit) != 97.88_q)
        return 1;
    if (b.numerical_value_in(si::degree) != 10 || rad.numerical_value_in(si::radian) != 0.175_q)
        return 1;
    return 0;
}
