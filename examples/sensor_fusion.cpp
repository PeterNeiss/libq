// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A weighted mean of three temperature sensors with different ranges and notches. try_make rejects an outlier, and
// the weighted sum stays exact until its one rounding. The readings are ℃ points, which do not add, so the mean is
// ref + Σ w·(p − ref) / Σ w.

#include <iostream>
#include <type_traits>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;

constexpr auto deg_C = si::degree_Celsius;

int main()
{
  // Each sensor has the range and the precision of its hardware.
  using outdoor = id<"[-40..60] 1/2 [deg_C] @ice_point round_half_away">;
  using indoor  = id<"[0..50] 1/10 [deg_C] @ice_point round_half_away">;
  using ground  = id<"[-10..30] 1/4 [deg_C] @ice_point round_half_away">;

  double raw[] = {22.5, 21.7, -50.0, 22.0, 23.25}; // -50 is below the outdoor range

  using weight = id<"[0..1] 1/8 round_half_away">; // tuned by confidence
  weight w_outdoor{0.5};
  weight w_indoor {0.375};
  weight w_ground {0.125};

  std::cout << "raw   accepted?   notes\n";

  // The accumulators. The 1/160 notch holds every product of a reading and a weight, so the sum is exact.
  const auto ref{point<deg_C>(0_q)};
  using weighted_celsius = id<"[-200..200] 1/160 [deg_C] round_half_away">;
  using weight_total     = id<"[0..8] 1/8 round_half_away">;
  weighted_celsius weighted_sum{0, deg_C};
  weight_total     weight_sum  {0};

  // Five readings fit, but the types cannot show that: each += reports into one error, read at the end.
  error accumulated{};
  auto accept = [&]<typename Sensor>(std::type_identity<Sensor>, double r, weight w, const char* tag)
  {
    const auto reading{Sensor::try_make(r, deg_C)}; // out of range, or a NaN
    std::cout << r << "  " << (reading ? "yes" : "no ") << "  " << tag << "\n";
    if (!reading)
      return;
    weighted_sum.on_error(accumulated) += (*reading - ref) * w;
    weight_sum.on_error(accumulated)   += w;
  };

  accept(std::type_identity<outdoor>{}, raw[0], w_outdoor, "outdoor");
  accept(std::type_identity<indoor>{} , raw[1], w_indoor , "indoor ");
  accept(std::type_identity<outdoor>{}, raw[2], w_outdoor, "outdoor");
  accept(std::type_identity<ground>{} , raw[3], w_ground , "ground ");
  accept(std::type_identity<indoor>{} , raw[4], w_indoor , "indoor ");
  if (accumulated != error{})
    return 1;

  // The fused value, in whole ℃. The weights could sum to 0, so div is an expected.
  using fused_celsius = id<"[-40..60] [deg_C] clamp|round_half_away">;
  const auto fused{ref + div<fused_celsius>(weighted_sum, weight_sum).value_or(fused_celsius{0, deg_C})};

  std::cout << "\nweighted sum: " << weighted_sum << ",  total weight: " << weight_sum << "\n";
  std::cout << "fused (clamp+round into fused_celsius): " << fused << "\n";

  if (to_string(fused) != "22 ℃" || to_string(weighted_sum) != "30.87500 ℃")
    return 1;
  return 0;
}
