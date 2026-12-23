// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// One length type from the Planck length to the observable universe: a 10^-41 m grid of about 2^226 points.

#include <format>
#include <iostream>

#include <q/math.hpp>
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

using namespace q;

using length_number = id<"[1e-41..1e27] 1e-41 round_half_away">; // positive: log10 needs it
using metres        = id<"[1e-41..1e27] 1e-41 [m] round_half_away">;

int main()
{
  const metres planck   = 1.616255e-35_q * si::metre;
  const metres universe = 8.8e26_q * si::metre;

  // 1. The universe in Planck lengths: an exact ratio, and one rounding for its log10.
  const auto ratio{universe / planck};
  std::cout << "universe / planck = " << ratio << "\n";
  const auto d{math::log10<per<(1 << 20)>>(ratio)};
  std::cout << std::format("log10              = {:.6f}\n", d);
  if (to_string(ratio) != "17600000000000000000000000000000000000000000000000000000000000000000/323251"
      || d != "64734859/1048576"_q)
    return 1;

  // 2. Their geometric mean, halfway on a log scale, correctly rounded to 41 decimals.
  const metres mean = math::sqrt<length_number>(planck * universe);
  std::cout << "sqrt(planck * universe) = " << mean << "\n";
  if (mean != *parse<metres>("0.00011926040415829555623064347860850441433 m"))
    return 1;
  return 0;
}
