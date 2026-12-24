// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Fixed point as grids: a notch of 1/2^n is a Qm.n format, and any other notch works the same way.
// Products are exact, on a finer grid; storing back rounds by the policy.

#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>

#include <q/id/formats.hpp>
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;
using namespace q::formats;

int main()
{
  // The predefined Q formats and two of our own.
  using q1_7       = id<"[0..1] 1/128">;
  using half_steps = id<"[-50..50] 0.5">; // 201 values: one byte
  static_assert(sizeof(uq4_4) == 1 && sizeof(uq8_8) == 2 && sizeof(uq16_16) == 4);
  static_assert(sizeof(q1_7) == 1 && sizeof(half_steps) == 1);

  std::cout << std::left << std::setw(13) << "format" << std::setw(8) << "bytes" << "x + x\n";
  auto row = [](const char* name, auto x)
  {
    std::cout << std::left << std::setw(13) << name << std::setw(8) << sizeof(x) << x + x << "\n";
  };
  row("Q4.4"      , uq4_4{3.25});
  row("Q1.7"      , q1_7{0.75});
  row("Q8.8"      , uq8_8{42.5});
  row("Q16.16"    , uq16_16{1000.125});
  row("half steps", half_steps{-12.5});

  // Sums and products are exact: the product of two Q8.8 has a notch of 1/65536.
  const uq8_8 a{3.5}, b{7.25};
  std::cout << "\n3.5 + 7.25 = " << a + b << ", 3.5 * 7.25 = " << a * b << "\n";
  if (a * b != 25.375_q)
    return 1;

  // Back onto Q8.8, rounded once: an expected, since the product can pass its range.
  const uq8_8 gain  {"257/256"_q}; // 1.00390625
  const auto  scaled{mul<uq8_8>(b, gain)};
  if (!scaled)
    return 1;
  std::cout << "7.25 * 1.00390625 = " << b * gain << " -> Q8.8 " << *scaled << "\n";
  if (*scaled != "1863/256"_q) // 1863.25/256 rounds to 1863/256
    return 1;

  // A signed format's raw is its two's complement word, so Q15 samples in a buffer are read as they are.
  using q15 = id<"[-1..1) 1/32768 round_half_away">;
  const std::array<std::int16_t, 3> dma{16384, -32768, 3};
  std::cout << "Q15 words";
  for (const std::int16_t word : dma)
    std::cout << " " << word << " = " << q15::from_raw(word, unsafe);
  std::cout << "\n";
  if (q15::from_raw(dma[0], unsafe) != 0.5_q || q15{-0.25}.raw() != -8192)
    return 1;

  // A 0.5 ℃ grid with its unit: readings are points, and body − room is a difference.
  using celsius = id<"[-40..60] 0.5 [deg_C] @ice_point round_half_away">;
  const celsius room{21.4, si::degree_Celsius}; // rounds to 21.5
  const celsius body{37, si::degree_Celsius};
  std::cout << "room " << room << ", body - room " << body - room << " = " << (body - room).in(si::kelvin) << "\n";
  if (to_string(room) != "21.5 ℃" || body - room != 15.5_q * si::kelvin)
    return 1;
  return 0;
}
