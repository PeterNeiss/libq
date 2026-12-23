// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Complex numbers as the even part of the geometric algebra G(2,0): two basis vectors square to +1 and anticommute,
// and their product is the unit i. That i·i = -1 is stated nowhere: it follows.

#include <iostream>

#include <q/id.hpp>
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

using namespace q;

namespace q::units
{
  inline constexpr auto e1 = basis_vector<"e₁", geometric<+1>, {.ascii = "e1"}>; // e₁e₁ = 1
  inline constexpr auto e2 = basis_vector<"e₂", geometric<+1>, {.ascii = "e2"}>; // e₂e₂ = 1
  inline constexpr auto i  = unit<"i", e1 * e2>;
} // namespace q::units

int main()
{
  static_assert(i * i == -one);

  // 1. The product, the conjugate (the reverse), |z|² and the exact quotient.
  const auto z{3_q + 4_q * i};
  const auto w{1_q - 2_q * i};
  std::cout << "z = " << z << ", w = " << w << ", z w = " << z * w << ", conj z = " << reverse(z)
            << ", |z|² = " << squared_norm(z) << ", z / w = " << z / w << '\n';
  if (to_string(z * w) != "11 - 2 i" || to_string(reverse(z)) != "3 - 4 i" || !(squared_norm(z) == 25)
      || !(z / w == -1_q + 2_q * i))
    return 1;

  // 2. A vector in metres: v·i turns it by +90°, and e₁·v is v as a complex number.
  const auto v{2_q * si::metre * e1 + si::metre * e2};
  std::cout << "v = " << v << ", v i = " << v * i << ", e₁ v = " << e1 * v << '\n';
  if (to_string(v * i) != "-1 m·e₁ + 2 m·e₂" || !(part(e1 * v, i) == si::metre))
    return 1;
  const auto one_plus_i{1_q + i};
  const auto fourth    {one_plus_i * one_plus_i * one_plus_i * one_plus_i};
  std::cout << "(1 + i)⁴ = " << fourth << '\n';
  if (!(fourth == -4_q * one))
    return 1;

  // 3. Gaussian integers with parts in [-10, 10]: a product's real part ac - bd is in [-200, 200], by its type.
  using gaussian = multivector<id<"[-10..10]">, id<"[-10..10] [i]">>;
  const gaussian a{2_q + i};
  const gaussian b{2_q - i};
  const auto     p{a * b};
  static_assert(std::same_as<decltype(part(p, one)), id<"[-200..200]">>);
  std::cout << "(" << a << ")(" << b << ") = " << p << '\n';
  if (!(p == 5_q * one))
    return 1;

  // 4. The current through an impedance Z = R + X i, exactly.
  const auto Z{(3_q + 4_q * i) * si::ohm};
  const auto V{10_q * si::volt};
  const auto I{(V / Z).in(si::ampere)};
  std::cout << "Z = " << Z << ", I = V / Z = " << I << '\n';
  if (to_string(I) != "1.2 A - 1.6 A·i")
    return 1;

  // 5. Euler's identity: exp rounds each part once onto 2^-20, where e^(iπ) is -1.
  using fine_angle = id<"[-4..4] 1/1048576 round_half_away">;
  const fine_angle pi = math::pi; // π rounded onto 2^-20
  const auto       euler{math::exp(pi * i)};
  std::cout << "e^(iπ) = " << euler << '\n';
  if (!(euler == -one))
    return 1;
  return 0;
}
