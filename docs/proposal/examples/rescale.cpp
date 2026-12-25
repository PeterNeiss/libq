// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: a conversion rescales the grid and keeps the raw; a mixed-unit sum is exact.
#include "qty.hpp"

#include <q/units.hpp>

#include <type_traits>

using namespace q;

template <class A, class B>
concept addable = requires(A a, B b) { a + b; };

int main() {
    // [listing]
    constexpr auto km = si::kilo(si::metre);
    qty<"[0..500] 1/1000 [km]"> trip{12.5, km};  // 12.5 km, to the metre
    auto m = trip.in(si::metre);                 // 12500 m: the same raw, grid × 1000
    static_assert(grid_of<decltype(m)::rep> == grid{0, 500'000});

    auto total = trip + 800_q * si::metre;  // 13300 m: the sum runs in metres
    auto speed = total / qty<"[1..600] [min]">{20, si::minute};
    auto kmh   = speed.in(km / si::hour);                                      // 39.9 km/h, exactly
    qty<"[0..1000] round_half_away|clamp"> laps = trip / (400_q * si::metre);  // 31: km / m is a number
    static_assert(!addable<decltype(trip), decltype(1_q * si::second)>);       // another dimension
    // [/listing]
    if (m.numerical_value_in(si::metre).raw() != trip.numerical_value_in(km).raw() ||
        m.numerical_value_in(si::metre) != 12'500)
        return 1;
    if (total.numerical_value_in(si::metre) != 13'300 || kmh.numerical_value_in(km / si::hour) != 39.9_q || laps != 31)
        return 1;
    return 0;
}
