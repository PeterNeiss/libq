// EXPECT: math::exp: no closed form
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// e₁e₂ + e₃e₄ + e₅e₆ in G(6,0): the products of two of the parts are three blades, not one.
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/math.hpp>

namespace q::units {
inline constexpr auto e1 = q::basis_vector<"e1", q::geometric<1>>;
inline constexpr auto e2 = q::basis_vector<"e2", q::geometric<1>>;
inline constexpr auto e3 = q::basis_vector<"e3", q::geometric<1>>;
inline constexpr auto e4 = q::basis_vector<"e4", q::geometric<1>>;
inline constexpr auto e5 = q::basis_vector<"e5", q::geometric<1>>;
inline constexpr auto e6 = q::basis_vector<"e6", q::geometric<1>>;
} // namespace q::units

int main() {
    using namespace q;
    using I = id<"[-1..1] 1/64 round_half_away">;
    (void)math::exp<I>(I{1} * (e1 * e2) + I{1} * (e3 * e4) + I{1} * (e5 * e6));
}
