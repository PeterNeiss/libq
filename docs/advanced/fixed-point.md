# For fixed-point users

If you think in Qm.n, libq will feel familiar: it is fixed point, with the scale
and the range in the type, so that the compiler tracks them.
[Converting older software](porting.md) says how to move a program over.

| In Q formats | In libq |
|---|---|
| the value of one LSB, 2⁻ⁿ | the grid's **notch**: `1/256` is 8 fractional bits |
| the range you keep in mind | the grid's limits |
| the register | the raw, the smallest integer for the grid: the same bit pattern, unsigned and two's complement |
| a signed Q15 sample, every bit pattern | `id<"[-1..1) 1/32768 round_half_away">`, an `int16_t` |
| a signed Q1.14 sample | `id<"[-1..1] 1/16384 round_half_away">` |
| an unsigned Q8.8, every bit pattern | `id<"[0..256) 1/256 round_half_away">`, `q::formats::uq8_8` |
| shift with rounding, saturation | the type's [policy](../guide/policies.md) |

The [predefined formats](../guide/grids.md#predefined-formats) have `uq4_4` to
`uq16_16`, `unorm8` to `unorm32` and the native integers.

## What the types do for you

- **No radix point to track.** `uq8_8{1.5}` stores 384.
- **No headroom analysis.** `a * b` has a grid that holds every product: Q8.8 ×
  Q8.8 is a Q16.16.
- **One rounding.** `mul<Out>(a, b)` is "multiply, then shift with rounding" in one
  step, without the wide type in between.
- **Any step, not only powers of two.** A 0.5 ℃ or a 1/1000 step works the same
  way, though [a power of two is faster](../guide/fast-code.md#a-power-of-two-notch).

## Buffers you already have

The raw of a Q format is the register, so a buffer of Q15 samples is read in place, by
a [view](mdspan.md#views-of-existing-buffers), or one word at a time:

```cpp
#include <q/id/mdspan.hpp>
using namespace q;

using q15 = id<"[-1..1) 1/32768 round_half_away|clamp">;
std::array<std::int16_t, 4> dma{16384, -32768, 1, -1};
std::mdspan<q15, std::extents<std::size_t, 4>, std::layout_right,
            raw_accessor<q15, const std::int16_t>> samples{dma.data()};
q15          first = samples[0];                             // 0.5
q15          word  = q15::from_raw(dma[1], unsafe);          // -1
std::int16_t back  = q15{0.25}.raw();                        // 8192
```

Only a range that reaches much further up than down, such as `[-10..100] 0.5`, keeps an
unsigned index where that is narrower ([Storage](storage.md#which-raw-a-grid-gets)).

## With units

A unit gives the same raw a meaning, at no cost:

```cpp
#include <q/units.hpp>
using namespace q;

using celsius = id<"[-40..60] 0.5 [deg_C] @ice_point round_half_away">;   // a 0.5 ℃ step, an int8_t
celsius room{21.4, si::degree_Celsius};                      // 21.5 ℃: rounded onto the step
celsius body{37, si::degree_Celsius};
auto    diff = body - room;                                  // 15.5 ℃, a temperature difference

constexpr auto km = si::kilo(si::metre);
id<"[0..10] [km]"> d{7, km};
auto mm = d.in(si::milli(si::metre));                        // 7000000 mm: the same uint8_t raw
```

An ADC reading can have a unit of its own, so that it never adds to a voltage, and
a gain in counts per volt converts it
([`adc_calibration.cpp`](../../examples/adc_calibration.cpp)).

[`fixed_point.cpp`](../../examples/fixed_point.cpp) shows the formats, exact
products and `mul<uq8_8>`. [Storage](storage.md) has the rules for the raw, and
access to it.
