// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Polar coordinates, range and bearing with hypot, atan2, asin and acos. atan2 of two lengths is an angle in rad, or,
// where the output is named in degrees, in degrees, rounded once.

#include <iostream>

#include <q/math.hpp>
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

using namespace q;

int main()
{
  // 1. A polar round trip on a 2 m square, with theta onto 2^-14 rad.
  constexpr auto m = si::metre;
  using coordinate = id<"[-1..1] 1/16384 [m] round_half_away">;
  std::cout << "(x, y) -> (r, theta) -> (x, y)\n";
  for (auto [x, y] : {std::pair{coordinate{1, m}    , coordinate{0, m}    },
                      {coordinate{-1, m}   , coordinate{1, m}    },
                      {coordinate{0.6_q, m}, coordinate{0.8_q, m}},
                      {coordinate{0.5, m}  , coordinate{-0.5, m} }})
  {
    const auto r    {math::hypot(x, y)};
    const auto theta{math::atan2<per<(1 << 14)>>(y, x)};
    // r and cos θ are rounded, so their product can land a notch past the range: clamp.
    const coordinate rx{mul<coordinate>(r, math::cos(theta), clamp)};
    const coordinate ry{mul<coordinate>(r, math::sin(theta), clamp)};
    std::cout << "  (" << x << ", " << y << ") -> (" << r << ", " << theta << ") -> (" << rx << ", " << ry
              << ")\n";
    if (math::abs(rx - x) > "2/16384"_q * m || math::abs(ry - y) > "2/16384"_q * m)
      return 1;
  }

  // 2. Range and compass bearing, clockwise from north, on a local east/north plane.
  using metres  = id<"[-1024..1024] 1/256 [m] round_half_away">;
  using bearing = id<"[-180..180] 1/10 [deg] round_half_away">;
  std::cout << "\ntarget (east, north)   range       bearing\n";
  for (auto [e, n] : {std::pair{metres{30 , si::metre}, metres{40 , si::metre}},
                      {metres{0  , si::metre}, metres{50 , si::metre}},
                      {metres{-30, si::metre}, metres{-40, si::metre}}})
  {
    const auto range{math::hypot(e, n)};
    const auto to   {math::atan2<bearing>(e, n)};
    std::cout << "  (" << e << ", " << n << ")" << "\t" << range << "\t" << to << "\n";
    if (range != 50_q * si::metre) // 3-4-5 triangles: exact
      return 1;
  }
  const auto south_west{math::atan2<bearing>(metres{-30, si::metre}, metres{-40, si::metre})};
  if (to_string(south_west) != "-143.1°")
    return 1;

  // 3. asin and acos of a dimensionless quantity give an angle in rad.
  using ratio = id<"[-1..1] 1/4096 [1] round_half_away">;
  std::cout << "\nr      asin(r)    acos(r)\n";
  for (const ratio r : {ratio{-1, one}, ratio{-0.5, one}, ratio{0, one}, ratio{0.5, one}, ratio{1, one}})
    std::cout << "  " << r << "\t" << math::asin(r) << "\t" << math::acos(r) << "\n";
  if (math::asin(ratio{0, one}) != 0_q * si::radian || math::acos(ratio{1, one}) != 0_q * si::radian)
    return 1;
  return 0;
}
