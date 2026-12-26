// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The quantity paper: which conversions into a named type exist.
#include "qty.hpp"

#include <concepts>

int main()
{
  quantity trip = qty<"[0..500] 1/1000">{12.5} * km;
  // [listing]
  quantity<m, qty<"[0..500000]">>     all  = trip;  // implicit: every trip fits
  quantity<m, qty<"[0..1000] clamp">> near = trip;  // 1000 m: the number's type says what happens
  // quantity<m, qty<"[0..1000]">> small = trip;    // ill-formed: 12500 m would not fit
  // [/listing]
  static_assert(!std::constructible_from<quantity<m, qty<"[0..1000]">>, decltype(trip)>);
  return all.numerical_value_in(m) == 12500 && near.numerical_value_in(m) == 1000 ? 0 : 1;
}
