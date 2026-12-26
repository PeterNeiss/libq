// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: points count from an origin, and change origin exactly.
#include "qty.hpp"

#include <q/units.hpp>
#include <q/units/international.hpp>

#include <type_traits>

using namespace q;

template <class A, class B>
concept addable = requires(A a, B b) { a + b; };

int main() {
    // [listing]
    auto room = point<si::degree_Celsius>(qty<"[-50..50] 1/10">{20});
    auto k    = room.point_in(si::kelvin);                        // 293.15 K, exactly
    auto f    = room.point_in(international::degree_Fahrenheit);  // 68 ℉, exactly
    auto warm = room + 5_q * si::kelvin;                          // 25 ℃: a point plus a difference
    auto rise = warm - room;                                      // 5 ℃, a quantity: a difference
    static_assert(!addable<decltype(room), decltype(room)>);      // points do not add
    // [/listing]
    if (k.quantity_from_zero().numerical_value_in(si::kelvin) != 293.15_q)
        return 1;
    if (f.quantity_from_origin().numerical_value_in(international::degree_Fahrenheit) != 68 ||
        rise.numerical_value_in(si::kelvin) != 5)
        return 1;
    return 0;
}
