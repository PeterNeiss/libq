// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A quadrature oscillator: a 16-bit phase counter in slots of 2π/65536 rad, a unit of our own. It wraps at exactly one
// turn, and sin and cos reduce such an angle exactly, so nothing drifts.

#include <iostream>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

using namespace q;

namespace q::units
{
  inline constexpr auto slot = unit<"slot", "1/32768"_q * pi * si::radian>; // 65536 slots are a full turn
} // namespace q::units

int main()
{
  using phase_slots = id<"[0..65535] [slot] wrap">;

  // A fixed frequency, 1/8 turn per sample: on_wrap counts the completed cycles.
  std::cout << "Fixed-frequency oscillator (1/8 turn per sample, 8 samples = 1 cycle):\n";
  std::cout << "  i   sin              cos\n";
  {
    phase_slots           phase    {0, slot};
    constexpr phase_slots increment{65536 / 8, slot};
    int                   cycles   {0};
    for (int i = 0; i < 8; ++i)
    {
      std::cout << "  " << i << "   " << math::sin<per<(1 << 14)>>(phase) << "   "
                << math::cos<per<(1 << 14)>>(phase) << "\n";
      phase.on_wrap([&](auto&, auto) { ++cycles; }) += increment;
    }
    std::cout << "  completed cycles: " << cycles << "\n";
    if (cycles != 1 || phase != 0_q * slot)
      return 1;
    // 1/8 turn is 45°: sin and cos both round to 11585/16384.
    if (math::sin<per<(1 << 14)>>(increment) != "11585/16384"_q
        || math::cos<per<(1 << 14)>>(phase_slots{65536 / 4, slot}) != 0)
      return 1;
  }

  // A swept frequency, the increment growing each step, as in a chirp generator or a vibrato LFO.
  std::cout << "\nSwept-frequency oscillator (increment grows each step):\n";
  std::cout << "  i   inc        phase        sin\n";
  {
    // increment / 4 truncates. The growth stays far below 65535, but the grids cannot show that, so clamp says it.
    using increment_slots = id<"[1..65535] [slot] round_toward_zero|clamp">;
    phase_slots     phase    {0  , slot};
    increment_slots increment{256, slot}; // 1/256 turn
    for (int i = 0; i < 12; ++i)
    {
      std::cout << "  " << i << "   " << increment << "    " << phase << "    "
                << math::sin<per<(1 << 14)>>(phase) << "\n";
      phase     += increment;
      increment += increment / 4_q; // ×1.25
    }
  }
  return 0;
}
