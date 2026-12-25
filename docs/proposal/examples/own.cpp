// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: a base dimension, a quantity kind and units of your own.
#include "qty.hpp"

#include <q/units.hpp>

#include <type_traits>

using namespace q;

template <class A, class B>
concept addable = requires(A a, B b) { a + b; };

// [listing]
namespace q::units  // units of your own live here, where a quantity's text reads them
{
  inline constexpr auto euro = base_unit<"EUR", "currency">;
  inline constexpr auto cent = unit<"ct", 0.01_q * euro>;
}

using price = qty<"[0..100] 1/100 [EUR/kg]">;
using mass  = qty<"[0..10] 1/1000 [kg]">;

constexpr auto cost  = price{3.49_q, euro / si::kilogram} * mass{1.25_q, si::kilogram};
constexpr auto cents = cost.in(cent);
static_assert(cost == 4.3625_q * euro && cents.numerical_value_in(cent) == 436.25_q);  // exactly
static_assert(!addable<decltype(cost), mass>);  // money never adds to a mass
// [/listing]

int main() {
    if (cost.numerical_value_in(euro) != 4.3625_q || cents.numerical_value_in(cent) != 436.25_q)
        return 1;
    return 0;
}
