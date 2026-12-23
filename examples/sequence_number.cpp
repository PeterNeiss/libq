// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Packet sequence numbers modulo 2^16, as in TCP and QUIC: wrap folds them, and on_wrap counts the epochs.

#include <iostream>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/formats.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;
using namespace q::formats;

namespace q::units
{
  inline constexpr auto pkt   = base_unit<"pkt", "packets">;
  inline constexpr auto epoch = base_unit<"epoch", "sequence_wraps">;
} // namespace q::units

int main()
{
  using sequence_number = id<"[0..65535] [pkt] wrap">;
  using epoch_counter   = id<quantity_key<epoch, clamp_counter<1000>>>;
  sequence_number seq   {65500, pkt};
  epoch_counter   epochs{0, epoch};

  // A sum widens instead of wrapping; only the store into seq wraps.
  constexpr auto window {100_q * pkt};
  auto           preview{window + seq};
  std::cout << "preview after +100 pkt: " << preview << "\n";

  std::cout << "step  seq    epoch\n";
  for (int i = 0; i < 8; ++i)
  {
    seq.on_wrap([&](auto&, auto) { ++epochs; }) += window;
    std::cout << "  " << i << "    " << seq << "    " << epochs << "\n";
  }
  std::cout << "\nepoch count after burst: " << epochs << "\n";

  // A 256-slot ring: one division gives the lap, a number, and the slot, in packets.
  std::cout << "\nslot assignment (seq / 256, seq % 256):\n";
  sequence_number s{65500, pkt};
  for (int i = 0; i < 6; ++i)
  {
    s += window;
    const auto [lap, slot] = divmod(s, 256_q * pkt);
    std::cout << "  seq=" << s << "  ->  lap " << lap << ", slot " << slot << "\n";
    if (i == 5 && (lap != 2 || slot != 52_q * pkt))
      return 1;
  }

  if (epochs != epoch || to_string(seq) != "764 pkt")
    return 1;
  return 0;
}
