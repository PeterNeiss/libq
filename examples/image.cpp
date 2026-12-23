// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Images with std::mdspan: index types prove every access within the extents, a clamp index pads the edges of a blur,
// and a sensor's raw codes are read as kelvin without copying.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <ranges>
#include <string>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/mdspan.hpp>
#include <q/math.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>
#include <q/units/mdspan.hpp>

using namespace q;

namespace q::units
{
  inline constexpr auto DN = base_unit<"DN", "pixel_value">; // a digital number: a raw pixel value
} // namespace q::units

using pixel  = id<"[0..255] [DN]">;
using smooth = id<"[0..255] [DN] round_half_away">; // a blurred pixel
using row    = id<"[0..7] clamp">;                  // past an edge: the edge
using col    = id<"[0..7] clamp">;
using offset = id<"[-1..1] clamp">;

using image        = std::mdspan<pixel , extents_of<row, col>>;
using smooth_image = std::mdspan<smooth, extents_of<row, col>>;
// The sum of 9 pixels. sum does not know the count from the type, so the target says what would happen: clamp.
using window = id<"[0..2295] [DN] clamp">;

// out = the 3×3 mean of in, each rounded once.
void blur(const image& in, const smooth_image& out)
{
  for (auto [i, j] : indices(in))
  {
    const auto around{std::views::cartesian_product(values<offset>, values<offset>)
                      | std::views::transform(
                          [&](auto d)
                          {
                            const auto [dr, dc] = d;
                            return in[row{i + dr}, col{j + dc}];
                          })};
    out[i, j] = sum<window>(around) / 9_q;
  }
}

int main()
{
  // 1. A dark 8×8 image with a bright 4×4 square and one bright corner pixel, and its box blur.
  std::array<pixel, 64> px{};
  std::ranges::fill(px, pixel{10, DN});
  const image img{px.data()};
  for (auto [r, c] : indices(img))
    if (r >= 2 && r <= 5 && c >= 2 && c <= 5)
      img[r, c] = pixel{200, DN};
  img[row{0}, col{0}] = pixel{255, DN};

  std::array<smooth, 64> bl{};
  const smooth_image     blurred{bl.data()};
  blur(img, blurred);
  std::cout << "blurred (DN):\n";
  for (auto [r, c] : indices(blurred))
  {
    const auto v{to_string(blurred[r, c].numerical_value_in(DN))};
    std::cout << (c == 0 ? "  " : " ") << std::string(3 - v.size(), ' ') << v << (c == 7 ? "\n" : "");
  }

  // The corner counts itself 4 times, its neighbours twice, the diagonal once: 1070/9, rounded to 119.
  const auto corner{blurred[row{0}, col{0}]};
  const auto total {sum(img)}; // exact, on [0, 64·255]
  static_assert(upper_of<decltype(total)::rep> == 64 * 255);
  const auto mean{total / 64_q};
  std::cout << "corner " << corner << ", centre " << blurred[row{3}, col{3}] << ", mean " << mean << "\n";
  if (corner != 119_q * DN || blurred[row{3}, col{3}] != 200_q * DN || to_string(mean) != "61.328125 DN")
    return 1;

  // 2. Interior pixels need no clamp: 1 … 6 plus or minus 1 is on 0 … 7, proven by the grids.
  // The largest step between a pixel's left and right neighbours:
  using inner_index = id<"[1..6]">;
  using image_index = id<"[0..7]">;
  pixel edge{0, DN};
  for (auto [r, c] : std::views::cartesian_product(values<inner_index>, values<inner_index>))
  {
    const auto step{math::abs(img[r, image_index{c + 1_q}] - img[r, image_index{c - 1_q}])};
    if (step > edge)
      edge = step;
  }
  std::cout << "largest step " << edge << "\n";
  if (edge != 190_q * DN)
    return 1;

  // 3. A heat map: 4×6 raw codes in 0.1 K steps from 200 K, as a sensor sends them, read as kelvin.
  using cell_kelvins = id<"[200..400] 1/10 [K]">;
  using kelvin_view  = std::mdspan<cell_kelvins, std::extents<std::size_t, 4, 6>, std::layout_right,
                                   raw_accessor<cell_kelvins, const std::uint16_t>>;
  const std::array<std::uint16_t, 24> codes{
    731, 733, 735, 738, 741, 744,
    732, 736, 742, 751, 760, 766,
    733, 739, 749, 765, 781, 790,
    733, 740, 752, 771, 789, 801,
  };
  const kelvin_view heat{codes.data()};
  const auto        heat_total{sum(heat)};
  std::cout << "heat: " << heat[0, 0] << " to " << heat[3, 5] << ", mean " << (heat_total / 24_q) << "\n";

  // The hottest cell. The index types of the extents 4 × 6 are id<"[0..3]"> and id<"[0..5]">.
  extent_index_t<kelvin_view::extents_type, 0> hot_r;
  extent_index_t<kelvin_view::extents_type, 1> hot_c;
  for (auto [r, c] : indices(heat))
    if (heat[r, c] > heat[hot_r, hot_c])
      hot_r = r, hot_c = c;
  std::cout << "hottest cell (" << hot_r << ", " << hot_c << ") at " << heat[hot_r, hot_c] << "\n";

  // The rise from each cell to its right neighbour: two shifted views of one buffer, subtracted.
  // transform_into would report a rise past 20 K.
  using rise_kelvins = id<"[-20..20] 1/10 [K]">;
  std::array<rise_kelvins, 20> g{};
  const std::mdspan gradient{g.data(), std::extents<std::size_t, 4, 5>{}};
  if (!transform_into(std::submdspan(heat, std::full_extent, std::pair{0, 5}),
                      std::submdspan(heat, std::full_extent, std::pair{1, 6}), gradient,
                      [](cell_kelvins left, cell_kelvins right) { return right - left; }))
    return 1;
  const auto steepest{*std::ranges::max_element(g)};
  std::cout << "steepest rise " << steepest << "\n";
  if (to_string(heat[0, 0]) != "273.1 K" || to_string(heat_total) != "6605.2 K" || hot_r != 3 || hot_c != 5
      || to_string(steepest) != "1.9 K")
    return 1;
  return 0;
}
