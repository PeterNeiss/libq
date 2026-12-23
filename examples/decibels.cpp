// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Decibels ↔ linear: to_linear gives the ratio of a level, 10^(L / 20 dB) for an amplitude, and to_level goes back,
// each rounded once. A level adds to a level, but it is no plain number.

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/io.hpp>
#include <q/units/levels.hpp>

#include <print>
using std::println;

using namespace q;

inline constexpr auto dB = isq::field_level[decibel]; // an amplitude's level

using decibels    = id<"[-60..60] 1/2 [dB]{field_level} round_half_away">; // a fader in 0.5 dB steps
using linear_gain = id<"(0..0x1p16] 1/100000 round_half_away">;            // its ratios are 0.001 to 1000

static constexpr linear_gain db_to_linear(decibels db)
{
  return to_linear<linear_gain>(db);
}

// The level of a gain may lie past decibels' range: clamp puts it on the nearer limit.
static constexpr decibels linear_to_db(linear_gain amp)
{
  return to_level<decibels>(amp, clamp);
}

int main()
{
  // Every whole dB survives the round trip.
  println("dB → linear → dB round-trip:");
  println("    dB       linear         round-trip dB");

  for (cursor<decibels, 1_q> n; n != end(n); ++n)
  {
    const decibels    db          {*n};
    const linear_gain lin         {db_to_linear(db)};
    const decibels    db_recovered{linear_to_db(lin)};
    println("    {}       {}         {}", db, lin, db_recovered);
    if (db_recovered != db)
      return 1;
  }

  println("\nLandmarks: 6 dB is about a factor of 2, 12 dB of 4:");
  for (const decibels db : {decibels{-24, dB}, decibels{-12, dB}, decibels{-6, dB},
                            decibels{0  , dB}, decibels{6  , dB}, decibels{12, dB}})
  {
    linear_gain lin{db_to_linear(db)};
    println("    {}  =  {}", db, lin);
  }

  // A reference level is a point: dBm counts from 1 mW, dBW from 1 W.
  using dbm        = id<"[-30..30] 1/10 [dBm] @one_milliwatt round_half_away">;
  using dbw        = id<"[-130..0] 1/10 [dBW] @one_watt round_half_away">;
  using milliwatts = id<"(0..1000] 1/1000 [mW] round_half_away">;
  const dbm p{20, dBm};
  println("\n{} = {} = {}", p, dbw{p.point_for(one_watt)}, to_linear<milliwatts>(p));

  // Two incoherent sources add their powers, not their levels.
  using dbm_sum = id<"[-30..34] 1/10 [dBm] @one_milliwatt round_half_away">;
  const dbm_sum both{power_sum<dbm_sum>(p, dbm{17, dBm})};
  println("{} ⊕ {} = {}", p, dbm{17, dBm}, both);

  if (decibels{-6, dB} + 3_q * dB != decibels{-3, dB}
      || db_to_linear(decibels{-6, dB}) != "50119/100000"_q
      || to_linear<milliwatts>(p) != 100_q * si::milli(si::watt) || both != dbm_sum{"21.8"_q, dBm})
    return 1;
  return 0;
}
