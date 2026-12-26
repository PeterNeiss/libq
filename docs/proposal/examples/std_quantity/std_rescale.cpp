// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The quantity paper's tour: conversions, a sum in two units, a quotient.
#include "qty.hpp"

#include <type_traits>

int main()
{
  // [listing]
  quantity trip = qty<"[0..500] 1/1000">{12.5} * km;  // 12.5 km, to the metre
  quantity walk = qty<"[0..1000]">{800} * m;

  auto metres = trip.in(m);   // 12500 m, on [0, 500000]: the same stored count
  auto total  = trip + walk;  // 13300 m, on [0, 501000]
  auto speed  = total / (qty<"[1..600]">{20} * si::minute);
  auto kmh    = speed.in(km / h);  // 39.9 km/h, exactly
  bool longer = trip > walk;       // compared exactly
  // [/listing]
  static_assert(std::is_same_v<decltype(metres)::rep, qty<"[0..500000]">>);
  static_assert(std::is_same_v<decltype(total)::rep, qty<"[0..501000]">>);
  const bool ok = metres.numerical_value_in(m) == 12500 && total.numerical_value_in(m) == 13300
               && kmh.numerical_value_in(km / h) == 39.9_q && longer;
  return ok ? 0 : 1;
}
