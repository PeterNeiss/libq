// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The quantity paper: a point takes its range along to another origin.
#include "qty.hpp"

#include <type_traits>

int main()
{
  // [listing]
  auto body   = point<deg_C>(qty<"[30..45] 1/10">{36.6_q});  // a clinical thermometer
  auto kelvin = body.in(K);                                  // 309.75 K, on [303.15, 318.15]
  auto fever  = body + delta<K>(qty<"[0..2] 1/10">{1.5});    // 38.1 °C, on [30, 47]
  // [/listing]
  static_assert(std::is_same_v<decltype(kelvin)::rep, qty<"[303.15..318.15] 1/10">>);
  static_assert(std::is_same_v<decltype(fever)::rep, qty<"[30..47] 1/10">>);
  return kelvin.numerical_value_in(K) == 309.75_q && fever.numerical_value_in(deg_C) == 38.1_q ? 0 : 1;
}
