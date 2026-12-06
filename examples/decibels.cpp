// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Decibels ↔ linear with the catalog's levels (<q/units/levels.hpp>).
// An amplitude gain is a field level in dB: levels add, but a level is no plain number;
// to_linear gives 10^(L / 20 dB) and to_level 20·lg back, each rounded once.

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/io.hpp>
#include <q/units/levels.hpp>

#include <print>
using std::println;

using namespace q;

inline constexpr auto dB = isq::field_level[decibel]; // an amplitude's level

using decibels    = id<"[-60..60] 1/2 [dB]{field_level} round_half_away">;                   // a fader: 0.5 dB steps
//using linear_gain = id<"[0x1p-16..0x1p16] 1/65536 round_half_away">;                  // 10^(dB/20) ≈ [0.063, 3.98]
using linear_gain = id<"(0..0x1p16] 1/100000 round_half_away">;                  // 10^(dB/20): [0.001, 1000]

// dB → linear: 10^(L / 20 dB); the ratio is exact, and pow_base rounds once.
static constexpr linear_gain db_to_linear(decibels db)
{
  return to_linear<linear_gain>(db);
}

// linear → dB: log10 rounds once onto 1/40, the same as 20·lg onto 0.5 dB; the × 20 dB is exact.
// A gain's level may lie past decibels' range: clamp states that it lands there.
static constexpr decibels linear_to_db(linear_gain amp)
{
  return to_level<decibels, clamp>(amp);
}

int main()
{
  // std::println works on nums: io.hpp has their std::formatter, which writes what << writes.
  println("dB → linear → dB round-trip:");
  println("    dB       linear         round-trip dB");

  for (cursor<decibels, 1_q> n; n != end(n); ++n) // 1 dB steps over the whole range
  {
    const decibels    db          {*n};
    const linear_gain lin         {db_to_linear(db)};
    const decibels    db_recovered{linear_to_db(lin)};
    println("    {}       {}         {}", db, lin, db_recovered);
    if (db_recovered != db)
      return 1;
  }

  // The landmarks: 6 dB doubles, 12 dB quadruples.
  println("\nLandmark conversions (within decibels' [-60, 60] range):");
  for (const decibels db : {decibels{-24, dB}, decibels{-12, dB}, decibels{-6, dB},
                            decibels{0  , dB}, decibels{6  , dB}, decibels{12, dB}})
  {
    linear_gain lin{db_to_linear(db)};
    println("    {}  =  {}", db, lin);
  }

  // A reference level is a point: dBm counts from 1 mW, so 20 dBm is −10 dBW and 100 mW.
  using dbm        = id<"[-30..30] 1/10 [dBm] @one_milliwatt round_half_away">;
  using dbw        = id<"[-130..0] 1/10 [dBW] @one_watt round_half_away">;
  using milliwatts = id<"(0..1000] 1/1000 [mW] round_half_away">;
  const dbm p{20, dBm};
  println("\n{} = {} = {}", p, dbw{p.point_for(one_watt)}, to_linear<milliwatts>(p));

  // Two incoherent sources add their powers: 20 dBm and 17 dBm make 21.8 dBm, rounded once.
  using dbm_sum = id<"[-30..34] 1/10 [dBm] @one_milliwatt round_half_away">;
  const dbm_sum both{power_sum<dbm_sum>(p, dbm{17, dBm})};
  println("{} ⊕ {} = {}", p, dbm{17, dBm}, both);

  // Levels add; −6 dB is close to half the amplitude.
  if (decibels{-6, dB} + 3_q * dB != decibels{-3, dB}
      || db_to_linear(decibels{-6, dB}) != "50119/100000"_q
      || to_linear<milliwatts>(p) != 100_q * si::milli(si::watt) || both != dbm_sum{"21.8"_q, dBm})
    return 1;
  return 0;
}
