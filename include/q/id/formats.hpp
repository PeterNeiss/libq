// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_FORMATS_HPP
#define LIBQ_ID_FORMATS_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>

// Nums that fill a hardware width, in a namespace of their own (`using namespace q::formats;`).
// `uint8` … `uint64` and `int8` … `int64` have the full range of the std type they are stored in, and are checked.
// The UNORM and Q formats round to nearest.
namespace q::formats
{
  // The native integers: Raw == value.
  using uint8  = id<"[0..255]">;
  using uint16 = id<"[0..65535]">;
  using uint32 = id<"[0..4294967295]">;
  // A difference of two uint64s spans 2^65 values and gets a wide index.
  using uint64 = id<"[0..18446744073709551615]">;

  using int8  = id<"[-128..127]">;
  using int16 = id<"[-32768..32767]">;
  using int32 = id<"[-2147483648..2147483647]">;
  // The negation of an int64 reaches 2^63, past int64, and gets a wider raw.
  using int64 = id<"[-9223372036854775808..9223372036854775807]">;

  // Unsigned normalized: [0, 1] in steps of 1/max, so the index fills the native width and both 0 and 1 are exact.
  using unorm8  = id<"[0..1] 1/255 round_half_away">;        // uint8
  using unorm16 = id<"[0..1] 1/65535 round_half_away">;      // uint16
  using unorm32 = id<"[0..1] 1/4294967295 round_half_away">; // uint32

  // Unsigned Q formats: a power-of-two notch over the full range.
  using uq4_4   = id<"[0..255/16] 1/16 round_half_away">;              // uint8: [0, 15.9375]
  using uq8_8   = id<"[0..65535/256] 1/256 round_half_away">;          // uint16
  using uq16_16 = id<"[0..4294967295/65536] 1/65536 round_half_away">; // uint32

  // Counters on [0, Max]. Saturating: `++` stops at Max, and `--` at 0.
  template <auto Max> // a builtin or a grid number of any size
  using clamp_counter = id<key{grid{0, Max}, clamp}>;
  // Wrapping: `++` goes from Max to 0 (sequence numbers, epochs).
  template <auto Max>
  using wrap_counter = id<key{grid{0, Max}, wrap}>;

} // namespace q::formats

#endif // LIBQ_ID_FORMATS_HPP
