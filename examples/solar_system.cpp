// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Positions across the solar system to the nanometre: ±10^13 m, past Neptune, is a grid of 2·10^22 points.
// It is exact where a double resolves about 2 mm.

#include <cstdio>
#include <iostream>

#include <q/math.hpp>
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

using namespace q;

using position_metres = id<"[-1e13..1e13] 1e-9 [m]">;
using leg_metres      = id<"[-1e7..1e7] 1e-9 [m]">;

int main()
{
  // 1. From Saturn's distance, a million legs of 1000 km + 1 nm. The same sum in double loses the nanometres.
  const position_metres start{1'433'000'000'000, si::metre};
  const leg_metres      step = 1000_q * si::kilo(si::metre) + si::nano(si::metre);
  position_metres       x{start};
  double                xd{1.433e12};
  error                 ec{}; // the types cannot show that a million legs fit
  for (int i = 0; i < 1'000'000; ++i)
  {
    x.on_error(ec) += step;
    xd             += 1e6 + 1e-9;
  }
  std::cout << "exact   " << x << "\n";
  std::printf("double  %.9f m\n", xd);
  if (ec != error{} || to_string(x) != "2433000000000.001000000 m")
    return 1;

  // 2. 3·10^12 m east and 4·10^12 m north are exactly 5·10^12 m away.
  const position_metres east{3'000'000'000'000, si::metre}, north{4'000'000'000'000, si::metre};
  const auto            d{math::hypot<per<1000>>(east, north)};
  std::cout << "hypot   " << d << "\n";
  if (d != 5'000'000'000'000_q * si::metre)
    return 1;
  return 0;
}
