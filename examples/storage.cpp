// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Which raw a num stores: the smallest integer that numbers every point of its grid. A fixed wire layout has fields of
// its own types.

#include <cstdint>
#include <iostream>

#include <q/id/formats.hpp>
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;
using namespace q::formats;

namespace q::units
{
  inline constexpr auto LSB = base_unit<"LSB", "pcm_code">; // a PCM code: one least significant bit
} // namespace q::units

constexpr auto deg_C = si::degree_Celsius;
constexpr auto m     = si::metre;

int main()
{
  // 1. The value itself, or below 0 the value in notches, where that costs no width. Else the index from the lower
  // limit. A unit adds no byte.
  using register_value = id<"[5..100]">;                     // uint8_t, raw == value
  using offset         = id<"[200..300]">;                   // uint8_t, raw == value − 200
  using half_steps     = id<"[-5..5] 0.5">;                  // int8_t, raw == value / 0.5
  using percentage     = id<"[0..100] [%]">;                 // uint8_t, raw == value
  using celsius        = id<"[-40..85] [deg_C] @ice_point">; // int8_t, raw == value
  using altitude       = id<"[-500..9000] [m]">;             // int16_t
  static_assert(sizeof(half_steps) == 1 && sizeof(percentage) == 1 && sizeof(celsius) == 1
                && sizeof(altitude) == 2);
  const celsius cold{-12, deg_C};
  const auto    cold_number{cold.quantity_from_origin().numerical_value_in(deg_C)}; // the num it stores
  std::cout << to_string_debug(offset{242}) << "\n" << cold << ": " << to_string_debug(cold_number) << "\n";
  if (register_value{42}.raw() != 42 || offset{242}.raw() != 42 || cold_number.raw() != -12
      || half_steps{-4.5}.raw() != -9)
    return 1;

  // The result grid widens, so its raw does where it has to.
  const auto climb{altitude{4500, m} - altitude{-200, m}};
  std::cout << "climb " << climb << "\n";
  if (climb != 4700_q * m)
    return 1;

  // 2. The predefined formats at native widths, here as the numbers of PCM samples.
  static_assert(sizeof(uint8) == 1 && sizeof(int16) == 2 && sizeof(unorm16) == 2 && sizeof(uq8_8) == 2
                && sizeof(uq16_16) == 4);
  using sample = id<quantity_key<LSB, int16>>;
  static_assert(sizeof(sample) == 2);
  sample mixed{0, LSB};
  mixed.with(clamp) = sample{30000, LSB} + sample{20000, LSB};                  // a mix: 50000 saturates
  const sample out{mul<sample>(unorm16{0.5_q}, sample{10001, LSB}, round_half_away)}; // a gain, rounded once
  std::cout << "mix " << mixed << ", gain " << out << "\n";
  if (mixed != 32767_q * LSB || out != 5001_q * LSB)
    return 1;

  // 3. A fixed wire layout.
  struct packet
  {
    std::uint16_t slot;
  };
  using slot = id<"[0..1000]">;
  const packet p{slot{750}}; // an index converts to an integer that holds its grid
  std::cout << "packet slot " << p.slot << "\n";
  if (p.slot != 750)
    return 1;
  return 0;
}
