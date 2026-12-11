# libq for fixed-point users

If you think in Qm.n, libq will feel familiar: it *is* fixed point, with the
scale and the range moved into the type so that the compiler tracks them. This
page maps the Qm.n habits onto grids and shows the same formats with physical
units.

## A grid is a fixed-point format

A num's type is a **grid** `{interval, notch}`:

- the **notch** is the resolution, the value of one LSB: `per<(1 << 8)>` is 2⁻⁸,
  that is **8 fractional bits**;
- the **interval** `[Lower, Upper]` is the range;
- a value is Lower + index · notch. On a whole-number grid the raw *is* the
  value wherever that costs no width, like a plain integer register.

An unsigned Q8.8 register (8 integer bits, 8 fractional bits, every one of the
65536 bit patterns) is:

```cpp
using uq8_8 = id<"[0..65535/256] 1/256 round_half_away">;   // == q::formats::uq8_8
```

`<q/id/formats.hpp>` has the common ones, in `q::formats` ([Grids](../guide/grids.md#predefined-formats)):

| Alias | Format | Raw |
|---|---|---|
| `uq4_4`, `uq8_8`, `uq16_16` | unsigned Q4.4, Q8.8, Q16.16, `round_half_away` | `uint8_t`, `uint16_t`, `uint32_t` |
| `unorm8`, `unorm16`, `unorm32` | [0, 1] in steps of 1/(2ᴺ − 1), so 1.0 is exact, `round_half_away` | `uint8_t`, `uint16_t`, `uint32_t` |
| `uint8` … `uint64`, `int8` … `int64` | the full integer ranges | the same width |

Any other format is one line: a signed Q1.14 sample is
`id<"[-1..1] 1/16384 round_half_away">`, a 0.5 °C step
`id<"[-40..60] 0.5 round_half_away">`.

## What libq adds over a raw Qm.n integer

- **The scale is in the type.** `uq8_8{1.5}` stores 384; you never track the
  radix point or the shifts.
- **Result grids widen by themselves.** `a * b` has a new grid, computed at
  compile time: Q8.8 × Q8.8 is Q16.16-shaped, exactly, with no headroom
  analysis. Scaling by a constant point (`x * std::cw<c>`) keeps integer storage
  on a scaled lattice.
- **Storing back is a policy.** Onto a coarser grid a store truncates
  (`round_toward_zero`), rounds (`round_half_away`, …), saturates (`clamp`), wraps, or
  reports (checked), chosen per type or per store.
- **Round once.** `mul<Out>(a, b)` rounds the exact product straight onto
  `Out`, the fixed-point "multiply, then shift with rounding" in one step,
  without a wide intermediate type.
- **Exact by default.** A notched grid holds exact integer indices; only a
  continuous grid (an exact quotient) needs a fraction.

## Q formats with units

A unit puts a meaning on the same raw at no cost (see [Units](../guide/units.md)):

```cpp
#include <q/units.hpp>
using namespace q;

using celsius = id<"[-40..60] 0.5 [deg_C] @ice_point round_half_away">;   // a 0.5 ℃ step, a uint8_t
celsius room{21.4, si::degree_Celsius};                      // 21.5 ℃: rounded onto the step
celsius body{37, si::degree_Celsius};
auto    diff = body - room;                                  // 15.5 ℃, a temperature difference

constexpr auto km = si::kilo(si::metre);
id<"[0..10] [km]"> d{7, km};
auto mm = d.in(si::milli(si::metre));                        // 7000000 mm: the same uint8_t raw
```

- A unit conversion rescales the grid and keeps the raw: km → mm compiles to
  one `mov`.
- `mul<Out>` on quantities folds the unit factor into the same single
  rounding: `mul<usd>(subtotal, 8_q * percent)`.
- A sensor count can be a dimension of its own: an ADC reading in `cts`
  never adds to a voltage, and a calibrated gain in cts/V turns it into volts
  with one exact division ([`adc_calibration.cpp`](../../examples/adc_calibration.cpp)).

[`fixed_point.cpp`](../../examples/fixed_point.cpp) shows the formats table, exact
products, `mul<uq8_8>` onto Q8.8, and the 0.5 °C grid as ℃ points.

## Where to go next

| You want | Read |
|---|---|
| which formats are fast | [Writing fast code](../guide/fast-code.md) |
| the full storage rules | [Storage](storage.md) |
| the result grid of each operation | [Exact arithmetic](exact-arithmetic.md) |
| policies and errors | [Policies](../guide/policies.md) |
| reproducibility | [Determinism](determinism.md) |
| sin, cos, sqrt, … | [Math](../guide/math.md) |
| units on your formats | [Units](../guide/units.md) |
