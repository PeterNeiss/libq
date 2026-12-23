// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Quaternions as the even part of the geometric algebra G(3,0): of three basis vectors that square to +1,
// the bivectors i, j and k satisfy Hamilton's rules. Nothing else is stated.

#include <iostream>

#include <q/id.hpp>
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

using namespace q;

namespace q::units
{
  inline constexpr auto e1 = basis_vector<"e₁", geometric<+1>, {.ascii = "e1"}>;
  inline constexpr auto e2 = basis_vector<"e₂", geometric<+1>, {.ascii = "e2"}>;
  inline constexpr auto e3 = basis_vector<"e₃", geometric<+1>, {.ascii = "e3"}>;

  inline constexpr auto i = unit<"i", e1 * e2>;
  inline constexpr auto j = unit<"j", e3 * e1>; // -e₁e₃: the unit tracks the sign
  inline constexpr auto k = unit<"k", e2 * e3>;
} // namespace q::units

int main()
{
  // 1. Hamilton's rules, at compile time.
  static_assert(i * i == -1);
  static_assert(i * i == j * j);
  static_assert(j * j == k * k);
  static_assert(i * i == k * k);
  static_assert(i * j * k == -1);
  static_assert(i * j == k && j * i == -k);
  static_assert(j * k == i && k * i == j);

  // 2. p q ≠ q p, and |pq|² = |p|²|q|² (Euler's four-square identity), exactly.
  const auto p{1_q    + 2_q    * i + 3_q    * j + 4_q    * k};
  const auto q{0.5_q + 0.5_q * i + 0.5_q * j + 0.5_q * k};
  std::cout << "p = " << p << ", q = " << q << '\n';
  std::cout << "p q = " << p * q << ", q p = " << q * p << '\n';
  std::cout << "|p q|² = " << squared_norm(p * q) << " = |p|² |q|² = " << squared_norm(p) << " · "
            << squared_norm(q) << '\n';
  if (p * q == q * p || !(squared_norm(p * q) == squared_norm(p) * squared_norm(q))
      || to_string(p * q) != "-4 + 1 i + 3 j + 2 k")
    return 1;

  // 3. q turns a vector a third of a turn about (1, 1, 1), exactly. q v q⁻¹ has a grade-3 part, which is 0 for a
  // rotor; sandwich(q, v) leaves it out.
  const auto v   {si::metre * e1 + 2_q * si::metre * e2 + 3_q * si::metre * e3};
  const auto r   {sandwich(q, v)};
  const auto full{q * v * inverse(q)};
  std::cout << "q⁻¹ = " << inverse(q) << '\n';
  std::cout << "v = " << v << ", q v q⁻¹ = " << r << " (and " << part(full, e1 * e2 * e3) << " e₁e₂e₃)\n";
  if (to_string(r) != "2 m·e₁ + 3 m·e₂ + 1 m·e₃" || !(grade<3>(full) == multivector<>{}))
    return 1;

  // 4. q³ = -1: three turns of 120° make a full turn, which a rotor represents by -1.
  std::cout << "q³ = " << q * q * q << '\n';
  if (!(q * q * q == -one))
    return 1;

  // 5. q from its angle, exp(θ/2 · n) with θ/2 = π/3 and n = (i + j + k)/√3, so each coefficient is π/(3√3).
  // exp rounds each part once, to exactly ½: it is q.
  using coefficient = id<"[-1..1] 1/1048576 round_half_away">;
  using rotor_part  = id<"[-1..1] 1/65536 round_half_away">;
  using rotor       = multivector<rotor_part, id<"[-1..1] 1/65536 [i] round_half_away">,
                                  id<"[-1..1] 1/65536 [j] round_half_away">, id<"[-1..1] 1/65536 [k] round_half_away">>;
  const coefficient c{0.6045997880780726_q};
  const rotor       from_angle = math::exp<rotor>(c * i + c * j + c * k);
  std::cout << "exp(π/3 · (i + j + k)/√3) = " << from_angle << '\n';
  if (!(from_angle == q))
    return 1;
  return 0;
}
