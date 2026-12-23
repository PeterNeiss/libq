// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A latency histogram with 0.1 ms resolution: conversion_overflows finds outliers before they are stored,
// conversion_loses samples off the notch, and div<bin> gives the bin's index.

#include <iostream>
#include <limits>
#include <vector>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/formats.hpp>
#include <q/id/predicates.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;
using namespace q::formats;

namespace q::units
{
  inline constexpr auto sps = base_unit<"sps", "latency_samples">; // one latency sample
} // namespace q::units

constexpr auto ms = si::milli(si::second);

int main()
{
  // Ten bins of 10 ms; a count saturates at a bar height of 9.
  using bar_height = id<quantity_key<sps, clamp_counter<9>>>;
  std::vector<bar_height> bins(10, bar_height{0, sps});

  // In-range samples, outliers, and values off the 0.1 ms notch.
  double samples[] = {
    2.5, 7.0, 12.3, 18.7, 25.0, 33.4, 47.8, 51.5, 62.1, 71.9, 88.0, 95.5, 150.0,
    -5.0, // out of range: rejected
    3.05, // off the notch: lossy, as is 12.3, since no double is exactly that
  };

  using milliseconds = id<"[0..100] 1/10 [ms] round_half_away">;
  using bin          = id<"[0..9] clamp|round_floor">;
  using tally        = id<quantity_key<sps, clamp_counter<1'000'000>>>;
  tally rejected{0, sps};
  tally lossy   {0, sps};

  for (double s : samples)
  {
    if (conversion_overflows<milliseconds>(s, ms))
    {
      ++rejected;
      continue;
    }
    if (conversion_loses<milliseconds>(s, ms))
      ++lossy; // accepted, but flagged

    const auto stored{milliseconds::try_make(s, ms)}; // a NaN would be its error
    if (!stored)
    {
      ++rejected;
      continue;
    }
    const milliseconds lat{*stored};
    // lat / 10 ms, rounded down by bin's policy; clamp puts 100 ms into bin 9.
    const auto b{div<bin>(lat, 10_q * ms)};
    ++bins[b];
  }

  using bin_label = id<"[0..99] [ms]">;
  std::cout << "bin          count\n";
  for (bin b : values<bin>)
  {
    const auto lo{b * (10_q * ms)};
    bin_label  hi{lo + 9_q * ms}; // at most 99 ms, so this store cannot fail
    std::cout << " " << lo << " - " << hi << "  " << bins[b] << "\n";
  }

  std::cout << "\nrejected outliers: " << rejected << "\n";
  std::cout << "lossy (off-notch): " << lossy << "\n";
  std::cout << "bin capacity (numeric_limits<bar_height>::max()): " << std::numeric_limits<bar_height>::max()
            << "\n";
  if (rejected != 2_q * sps || lossy != 7_q * sps || bins[9] != sps)
    return 1;
  return 0;
}
