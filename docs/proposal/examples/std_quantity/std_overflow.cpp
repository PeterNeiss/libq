// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The quantity paper's first comparison: metres in nanometres.
#include "qty.hpp"

#include <type_traits>

int main()
{
  // [listing]
  quantity cable = qty<"[0..100]">{5} * m;
  auto     fine  = cable.in(nm);  // 5'000'000'000 nm, still in one byte
  // [/listing]
  static_assert(sizeof(fine) == 1 && std::is_same_v<decltype(fine)::rep, qty<"[0..100000000000] 1000000000">>);
  return fine.numerical_value_in(nm) == 5'000'000'000 ? 0 : 1;
}
