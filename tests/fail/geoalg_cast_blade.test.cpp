// EXPECT: no part for one of the blades
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// value_cast into a multivector type drops no part.
#include <q/units/geoalg.hpp>

using namespace q;

namespace q::units {
    inline constexpr auto x = basis_vector<"x", geometric<+1>>;
    inline constexpr auto y = basis_vector<"y", geometric<+1>>;
    inline constexpr auto z = basis_vector<"z", geometric<+1>>;
} // namespace q::units

int main() {
    using plane = multivector<id<"[0..9] [x]">, id<"[0..9] [y]">>;
    (void)value_cast<plane>(1_q * units::x + 1_q * units::z);
}
