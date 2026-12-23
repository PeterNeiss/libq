// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A playfield on a torus: a sprite's sub-pixel position wraps at the edges, and on_wrap counts the crossings.

#include <iostream>
#include <ranges>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/formats.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;
using namespace q::formats;

namespace q::units
{
  inline constexpr auto px       = base_unit<"px", "screen">;
  inline constexpr auto crossing = base_unit<"crossing", "edge_crossings">;
} // namespace q::units

// The period of wrap is 64 px.
using pixels = id<"[0..64) 1/16 [px] wrap|round_half_away">;
using pixel_delta = id<"[-64..64] 1/16 [px] round_half_away">;

struct sprite
{
  using crossings = id<quantity_key<crossing, clamp_counter<1'000'000>>>;

  pixels    x{0, px}, y{0, px};
  crossings edge_x_crossings{0, crossing};
  crossings edge_y_crossings{0, crossing};

  void step(pixel_delta dx, pixel_delta dy)
  {
    x.on_wrap([&](auto&, auto) { ++edge_x_crossings; }) += dx;
    y.on_wrap([&](auto&, auto) { ++edge_y_crossings; }) += dy;
  }
};

int main()
{
  sprite s{};
  s.x = pixels{60.5, px};
  s.y = pixels{2.0 , px};

  // Five moves: enough to wrap once in x and three times in y.
  double moves[][2] = {
    {1.5 , 5.0  },
    {4.0 , 30.0 },
    {1.5 , 40.0 },
    {8.25, -20.0},
    {-3.0, 12.0 },
  };

  std::cout << "step   x        y      crossings (x, y)\n";
  for (auto& m : moves)
  {
    const auto dx{pixel_delta::try_make(m[0], px)}, dy{pixel_delta::try_make(m[1], px)}; // NaN: its error
    if (!dx || !dy)
      return 1;
    s.step(*dx, *dy);
    std::cout << " " << s.x << "    " << s.y << "     (" << s.edge_x_crossings << ", " << s.edge_y_crossings
              << ")\n";
  }

  // The columns of the viewport, as for a pass over its tiles.
  using cell = id<"[0..63]">;
  std::cout << "\nviewport columns (values<cell>) — first 8:\n  ";
  for (cell c : values<cell> | std::views::take(8))
    std::cout << c << " ";
  std::cout << "...\n";

  if (to_string(s.x) != "8.75 px" || to_string(s.y) != "5 px" || s.edge_x_crossings != crossing
      || s.edge_y_crossings != 3_q * crossing)
    return 1;
  return 0;
}
