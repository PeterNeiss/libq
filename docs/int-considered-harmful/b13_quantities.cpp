// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The unit layer: quantities whose number is a num. A conversion
// rescales the grid and keeps the raw; a temperature point changes origin
// exactly; quantity kinds keep apart what one dimension cannot; a ratio of
// two lengths is a plain number.

#include <iostream>

#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;

template <class A, class B>
concept addable = requires(A a, B b) { a + b; };

int main()
{
  // A conversion multiplies the grid, not the number: same raw, exact.
  id<"[0..500] 1/1000 [km]"> trip{12.5, si::kilo(si::metre)};
  auto metres = trip.in(si::metre);
  std::cout << "12.5 km in m       = " << metres << "   (raw "
            << trip.numerical_value_in(si::kilo(si::metre)).raw() << " -> "
            << metres.numerical_value_in(si::metre).raw() << ")\n";

  // A temperature is a point; its origin moves by an exact offset.
  auto room = point<si::degree_Celsius>(id<"[-50..50] 1/10">{20});
  std::cout << "20 C in K          = " << room.point_in(si::kelvin) << "\n";

  // One dimension, two kinds: hertz and becquerel are both 1/s.
  id<"[0..1000] [Hz]"> f{50, si::hertz};
  id<"[0..1000] [Bq]"> a{50, si::becquerel};
  static_assert(!addable<decltype(f), decltype(a)>);
  std::cout << "50 Hz + 50 Bq      : does not compile\n";

  // A width times a height is an area.
  id<"[0..10] [m]{width}">     w{3, si::metre};
  id<"[0..10] [m]{height}">    h{4, si::metre};
  id<"[0..100] [m^2]{area}">   floor_area = w * h;
  std::cout << "3 m x 4 m          = " << floor_area << "\n";

  // A ratio of two lengths is dimensionless: it converts to a plain num.
  id<"[1..10] [km]">                 run{3, si::kilo(si::metre)};
  id<"[1..10] [m]">                  step{2, si::metre};
  id<"[0..10000] round_half_away">   ratio = run / step;
  std::cout << "3 km / 2 m         = " << ratio << "\n";
  return 0;
}
