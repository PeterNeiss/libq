#include <https://raw.githubusercontent.com/PeterNeiss/libq/compiler-explorer/mp-units-libq-b4b0cd920.hpp>
#include <iostream>

using namespace mp_units;
using namespace mp_units::si::unit_symbols;
using namespace q::literals;

int main()
{
  // mp-units' quantity, with a number that knows its range and its step
  quantity trip = q::id<"[0..500] 1/1000">{12.5} * km;
  quantity walk = q::id<"[0..1000]">{800} * m;

  std::cout << trip << " = " << trip.in(m) << "\n";    // an integer in [0, 500000]
  std::cout << "together " << trip + walk << "\n";     // an integer in [0, 501000]

  // 5 m in nanometres is past int, and still fits in one byte here
  quantity cable = q::id<"[0..100]">{5} * m;
  std::cout << cable.in(nm) << " in " << sizeof(cable.in(nm)) << " byte\n";

  // a point takes its range along: [30, 45] in degrees Celsius is [303.15, 318.15] in kelvins
  auto body = point<deg_C>(q::id<"[30..45] 1/10">{36.6_q});
  std::cout << body << " = " << body.in(K) << "\n";

  // quantity<m, q::id<"[0..1000]">> small = trip;   // does not compile: it might not fit
}
