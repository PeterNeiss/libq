# Levels

`<q/units/levels.hpp>` adds levels (ISO 80000-3): the logarithm of a ratio, as a
quantity in dB or in octaves. A level is no plain number, and a power level is
no field level, so the 10·lg and the 20·lg cannot be mixed up. Converting between
a level and what it stands for rounds once.

```cpp
#include <q/units/levels.hpp>
using namespace q;

using gain  = id<"[-60..60] 1/2 [dB]{field_level} round_half_away">;   // an amplitude's level
using ratio = id<"(0..1024] 1/65536 round_half_away">;
const gain g{-6, isq::field_level[decibel]};
to_linear<ratio>(g);                    // 0.501190185546875
to_level<gain>(ratio{"1/2"_q});         // -6 dB, an expected: the range of a ratio's level may pass the gain's
to_level<gain>(ratio{"1/2"_q}, clamp);  // -6 dB
```

## Converting

| Call | Gives |
|---|---|
| `to_linear<Out>(level)` | the ratio of a level: 10^(L / 10 dB) for a power level, 10^(L / 20 dB) for a field level. Of a level from a reference, the quantity: a power for dBm |
| `to_level<Out>(x)` | the level of a ratio, or of a quantity |
| `power_sum<Out>(a, b)` | the level of two incoherent sources together: 10·lg(10^(a / 10 dB) + 10^(b / 10 dB)) |

Each takes flags for its store after the arguments. The result is a
`std::expected` where `Out` may not hold it. `+` adds levels, as gains in a chain
do: 20 dBm and a gain of 3 dB are 23 dBm, but two sources of 20 dBm and 17 dBm
are `power_sum` = 21.8 dBm.

## Reference levels

A level from a reference is a [point](../guide/units.md#temperatures-and-other-points),
as a temperature is. It converts to its quantity, and to another reference of the
same one:

```cpp
using dbm        = id<"[-30..30] 1/10 [dBm] @one_milliwatt round_half_away">;
using dbw        = id<"[-60..0] 1/10 [dBW] @one_watt round_half_away">;
using milliwatts = id<"(0..1000] 1/1000 [mW] round_half_away">;
const dbm p{20, dBm};
to_linear<milliwatts>(p);               // 100.000 mW
dbw{p.point_for(one_watt)};             // -10.0 dBW
(p - dbm{14, dBm}).in(decibel);         // 6.0 dB, a difference of levels
```

## The units

| Unit | Symbol | Is |
|---|---|---|
| `decibel`, `bel` | dB, B | 1 B = 10 dB; `isq::power_level[decibel]` and `isq::field_level[decibel]` name the kind |
| `dBW`, `dBm` | dBW, dBm | a power level from `one_watt`, `one_milliwatt` |
| `dBV`, `dBmV`, `dBuV` | dBV, dBmV, dBµV | a field level from `one_volt`, `one_millivolt`, `one_microvolt` |
| `dBSPL` | dBSPL | a sound pressure level from `twenty_micropascal` |
| `octave`, `semitone`, `cent` | oct, st, cent | a logarithmic frequency range: 1 oct = 12 st = 1200 cent |

The neper, the decade and dBu are left out: their ratios to these units are
irrational, and a unit conversion in libq is exact.

## A reference of your own

It is an origin, a unit with that origin, and a `level_reference` that names the
quantity. [`audio_mixer.cpp`](../../examples/audio_mixer.cpp) declares dBFS, the
level from full scale:

```cpp
namespace q::units
{
  inline constexpr auto       FS = base_unit<"FS", "amplitude">;
  inline constexpr origin_def full_scale_def{"full_scale", isq::field_level};
  inline constexpr auto       full_scale = defined_by<full_scale_def>;
  inline constexpr unit_def   dBFS_def{"dBFS", isq::field_level, {.origin = full_scale}};
  inline constexpr auto       dBFS = defined_by<dBFS_def>;
  template <>
  struct level_reference<&full_scale_def>
  {
    static constexpr auto        quantity = 1_q * FS;
    static constexpr grid_number coherent{1};
  };
}
```

[`decibels.cpp`](../../examples/decibels.cpp) converts a whole fader range to
ratios and back.
