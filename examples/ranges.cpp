// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Grids as ranges: the values of a type are a sequence to pipe, index and search, with no table in memory.

#include <algorithm>
#include <array>
#include <iostream>
#include <ranges>
#include <vector>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/international.hpp>
#include <q/units/io.hpp>

namespace rng   = std::ranges;
namespace views = std::views;
using namespace q;

template <rng::input_range R>
void show(std::string_view label, R&& r)
{
  std::cout << label;
  for (const auto& x : r)
    std::cout << ' ' << x;
  std::cout << '\n';
}

int main()
{
  // 1. values<T>: every value of T, as a random-access sized view.
  using digit = id<"[0..9]">;
  static_assert(rng::random_access_range<decltype(values<digit>)>);
  static_assert(rng::sized_range<decltype(values<digit>)>);

  show("digits:      ", values<digit>);
  show("odd squares: ", values<digit>
                          | views::filter([](digit d) { return d % 2_q == 1; })
                          | views::transform([](digit d) { return d * d; })); // id<"[0..81]">: cannot overflow
  show("last three:  ", values<digit> | views::reverse | views::take(3));
  std::cout << "size:         " << values<digit>.size() << ", [7] = " << values<digit>[7]
            << ", back() = " << values<digit>.back() << '\n';

  using eighth = id<"[0..1] 1/8">; // a fractional notch walks the same way, exactly
  show("eighths:     ", values<eighth> | views::drop(5));

  // Every digit indexes this array, by its type.
  constexpr std::array<char, values<digit>.size()> names{'z', 'o', 't', 't', 'f', 'f', 's', 's', 'e', 'n'};
  show("initials:    ", values<digit> | views::transform([&](digit d) { return names[d]; }));

  // 2. partition_point bisects the grid itself: the first tenth of a ℃ past 212 ℉, in 11 exact comparisons.
  using celsius = id<"[-50..150] 1/10 [deg_C] @ice_point">;
  const auto boiling{point<international::degree_Fahrenheit>(212_q)};
  const celsius boil{*rng::partition_point(values<celsius>, [&](celsius c) { return c <= boiling; })};
  const auto    in_f{boil.point_in(international::degree_Fahrenheit)};
  std::cout << "above 212 ℉: " << boil << " = " << in_f << "\n";
  if (boil != celsius{100.1_q, si::degree_Celsius} || to_string(in_f) != "212.18 ℉")
    return 1;

  // The first thousandth whose square exceeds 2: sqrt(2), rounded up.
  using thousandths = id<"[0..2] 1/1000">;
  const auto root2{rng::partition_point(values<thousandths>, [](thousandths x) { return x * x <= 2; })};
  std::cout << "sqrt(2) <=    " << *root2 << '\n';
  if (*root2 != 1.415_q)
    return 1;

  // 3. A ring buffer read oldest first: num_range<slot>{head} starts at the next slot to overwrite and wraps once.
  using slot = id<"[0..7]">;
  const std::array<char, values<slot>.size()> ring{'i', 'j', 'c', 'd', 'e', 'f', 'g', 'h'};
  const slot                                  head{2};
  show("oldest first:", num_range<slot>{head} | views::transform([&](slot s) { return ring[s]; }));

  // 4. A cursor and its end make a range that pipes too: the quarter hours of a day, and those in office hours.
  cursor<id<"[0..1440] [min]">, 15> c;
  const rng::subrange quarters{c, end(c)};
  const auto opens   {9_q * si::hour};
  const auto closes  {17_q * si::hour};
  auto       office  {quarters | views::filter([&](const auto& t) { return t >= opens && t < closes; })};
  std::cout << "quarters:     " << rng::distance(quarters) << ", in office hours: " << rng::distance(office)
            << " (" << rng::min(office) << " … " << rng::max(office) << ")\n";
  if (rng::distance(quarters) != 97 || rng::distance(office) != 32)
    return 1;
  return 0;
}
