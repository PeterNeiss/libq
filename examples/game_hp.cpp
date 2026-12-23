// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A game character's health with fixed-point damage multipliers.
// Health is a base dimension of its own, in HP,
// so a multiplier stays a plain number and HP never adds to a count of anything else. (rifle.cpp: wrap.)

#include <iostream>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;

namespace q::units
{
  inline constexpr auto HP = base_unit<"HP", "health">;
} // namespace q::units

int main()
{
  using hit_points = id<"[0..100] [HP] clamp">; // saturates at 0 and 100
  hit_points hp{75, HP};
  std::cout << "starting health: " << hp << "\n";

  // One hit with three multipliers in [0, 4] at 1/16: * multiplies them exactly, the grid widening at each step,
  // and mul<dealt_damage> scales the base damage and rounds once to whole HP.
  using base_damage  = id<"[0..50] [HP]">;
  using multiplier   = id<"[0..4] 1/16 round_half_away">;
  using dealt_damage = id<"[0..3200] [HP] round_half_away">;

  base_damage base{10, HP};
  multiplier  crit{2.0};  // 2x on a crit
  multiplier  vuln{1.25}; // 1.25x on a vulnerable target
  multiplier  pen {1.5};  // 1.5x armor penetration

  auto       chain{crit * vuln * pen}; // [0, 64] at 1/4096
  const auto dealt{mul<dealt_damage>(base, chain)};
  std::cout << "damage chain (2.0 * 1.25 * 1.5) on base 10 HP = " << dealt << "\n";

  hp -= dealt; // 75 − 38 stays in range: nothing to clamp
  std::cout << "after hit: " << hp << "\n";

  // More damage than is left: on_clamp fires the "downed" hook.
  bool downed{false};
  hp.on_clamp(
    [&](auto& self, auto overshoot)
    {
      if (self == 0_q * HP)
      {
        std::cout << "[downed — overshoot " << overshoot << "]\n"; // a quantity: "-163 HP"
        downed = true;
      }
    }) -= 200_q * HP;
  std::cout << "after big hit: " << hp << "  (downed=" << std::boolalpha << downed << ")\n";

  // A heal saturates at full health.
  hp.on_clamp([&](auto&, auto) { std::cout << "[heal saturated to max HP]\n"; }) += 250_q * HP;
  std::cout << "after heal: " << hp << "\n";

  // A level-scaled bonus may pass 100 HP: hit_points' clamp policy clips the conversion, no flag needed.
  using scaled_pool = id<"[0..1000] [HP]">;
  scaled_pool bonus{180, HP};
  hit_points  capped = bonus;
  std::cout << "\nlevel bonus 180 HP -> hit_points (implicit clamp): " << capped << "\n";

  if (to_string(dealt) != "38 HP" || !downed || to_string(hp) != "100 HP" || to_string(capped) != "100 HP")
    return 1;
  return 0;
}
