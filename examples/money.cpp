// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Money to the cent in a currency of your own: an amount never adds to a plain number, totals do not drift,
// and a tax rounds once onto the cent.

#include <algorithm>
#include <iostream>
#include <vector>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;

namespace q::units
{
  inline constexpr auto USD  = base_unit<"USD", "dollar">;
  inline constexpr auto cent = unit<"¢", 0.01_q * USD, {.ascii = "c"}>;
} // namespace q::units

int main()
{
  using dollars = id<"[0..1'000'000] 1/100 [USD] round_half_away">;
  static_assert(sizeof(dollars) == 4);

  // sum<dollars> adds exactly and checks the total once: an expected, since the count is known at run time.
  const std::vector<dollars> items = {
    dollars{19.99, USD}, dollars{4.50, USD}, dollars{12.34, USD}, dollars{0.99, USD}, dollars{7.25, USD}};
  const auto checked_subtotal{sum<dollars>(items)};
  if (!checked_subtotal)
    return 1;
  const dollars subtotal{*checked_subtotal};
  std::cout << "subtotal: " << subtotal << "\n";

  // 8 % sales tax: the exact product, rounded once to the cent.
  const auto    rate{8_q * percent};
  const dollars tax {mul<dollars>(subtotal, rate)};
  std::cout << "tax (" << rate << "): " << tax << "\n";

  const auto checked_total{value_cast<dollars>(subtotal + tax)}; // may pass 1,000,000 USD
  if (!checked_total)
    return 1;
  const dollars total{*checked_total};
  std::cout << "total:    " << total << " = " << total.in(cent) << "\n";

  // A refund capped at the total.
  const dollars requested_refund{100.00, USD};
  const dollars refund          {std::min(requested_refund, total)};
  std::cout << "refund (req " << requested_refund << ", cap " << total << "): " << refund << "\n";

  const auto with_tip{total + 50_q * cent}; // the sum runs in cents
  std::cout << "with tip: " << with_tip << "\n";

  if (to_string(subtotal) != "45.07 USD" || to_string(tax) != "3.61 USD" || to_string(total.in(cent)) != "4868 ¢"
      || refund != total || to_string(with_tip) != "4918 ¢")
    return 1;
  return 0;
}
