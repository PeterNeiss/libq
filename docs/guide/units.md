# Units

`<q/units.hpp>` adds physical quantities: a number (a num)
with a unit. Units, dimensions and quantity kinds are checked at compile time,
and you can add your own. The design follows
[mp-units](https://github.com/mpusz/mp-units), without depending on it.

```cpp
#include <q/units.hpp>
#include <q/units/io.hpp>   // printing
using namespace q;

constexpr auto km = si::kilo(si::metre);
id<"[0..500] 1/1000 [km]"> leg{12.5, km};                    // 12.5 km, to the metre
auto total = leg + 800_q * si::metre;                        // 13300 m, exact
auto speed = total / id<"[1..600] [min]">{20, si::minute};
std::cout << speed.in(km / si::hour);                        // 39.9 km/h
```

## Making a quantity

A quantity is `id<quantity_key<Unit, Number>>`, and the number is always a num.
A number goes in with its unit named, where the value is written:

```cpp
id<"[0..100] [m]"> d{42, si::metre};                      // a number and its unit
auto c = 800_q * si::metre;                               // a constant: a one-point num times a unit
```

`d{42}` names no unit and does not compile. Neither does `42 * si::metre`,
since a plain number has no grid, nor does `d * 2`. The error messages say
what to write: `d{42, si::metre}`, `42_q` and `2_q`. A num in
another unit of the same quantity converts exactly first. A number comes out
with its unit named too: `d.numerical_value_in(si::metre)`.

Units combine with `*` and `/` (`km / si::hour`), take prefixes
(`si::milli(si::second)`) and powers (`square(si::metre)`). The catalog has
the SI units and the ISQ quantity kinds, `si::` and `isq::`, and `percent`.
The international units, `international::` (foot, pound, ℉, …), are in
`<q/units/international.hpp>`, and the physical constants with their units
(`si2019::`, `codata2022::`) in `<q/units/constants.hpp>`.

## Conversions

`q.in(u)` gives the same quantity in another unit. The grid is rescaled and
the stored integer stays, so the conversion is **exact and free**: km → mm on
`id<"[0..10]">` is the same byte, read on a grid 10⁶ times larger.

| Write | Gives |
|---|---|
| `q.in(u)` | the same quantity in unit `u`, exactly |
| `q.numerical_value_in(u)` | the number in unit `u`, a num |
| `value_cast<Number>(q)` | the quantity on another number type, rounded by it |
| `Q{q, clamp}`, `Q{v, u, clamp}`, `Q::try_make(v, u)`, `exact_cast<Q>(q)` | the stores of [Policies](policies.md), on quantities |

A conversion that would not be exact does not compile: degrees to radians
multiply by π, which no grid holds. Round it once with
`value_cast<si::radian, Out>(q)` from `<q/units/math.hpp>`.

## Sums in the common unit

`+`, `-` and comparisons convert both sides to their **common unit**, exactly,
and then add: km + m runs in metres, EUR + ct in cents. A valid mixed-unit sum
cannot overflow, and its result is exact. `*` and `/` multiply the units:
metres over minutes is m/min, and `.in(km / si::hour)` turns it into km/h.

A quantity compares only with a quantity it could be added to. A unit is one
of itself, in comparisons and in arithmetic: `len > si::metre` is
`len > 1 m`, `jar += international::pound` adds a pound, `divmod(t, si::hour)`
counts hours, and `-si::metre` is −1 m. Two units compare as one of each:
`si::metre < km`, while units of other kinds or dimensions do not compare
(`si::hertz == si::becquerel` does not compile). Nor do units whose points
count from different zeros: `si::degree_Celsius == si::kelvin` does not
compile; compare one step of each (`1_q * si::degree_Celsius == 1_q *
si::kelvin`) or points on one scale (`p.point_in(si::kelvin) == q`). Equal
units keep their own types and symbols: `std::same_as` tells the same unit.

A dimensionless quantity that is a plain number (a percentage, a quantity of
unit `one`, `i * i` in an algebra; not an angle) also meets numbers. It
compares with any number by its value in unit one: `p == 0.05_q`, `p < 1`.
In arithmetic the number needs a grid (`1_q`, `std::cw<n>` or a num) and
counts in unit one: `p + 1_q` with `p` = 5 % is 105 %, and so are `-`, `%`,
`min`, `max`, `midpoint`, `+=` and `-=`. `p + 1` does not compile.

Quantities of different dimensions never mix:

```cpp
// total + si::second;             // does not compile: a length and a duration
// total > 1000;                   // does not compile: a length is no number
```

## Kinds

Quantities of one dimension can still be different *kinds*: a height is a
length, but a frequency (Hz) and an activity (Bq) are both 1/s and never add.
A height converts to a length on its own; going the other way is explicit:
`kind_cast<isq::height>(length)`. Most programs only need the units; the
[units model](../advanced/units-model.md#quantity-kinds) has the rules.

## Temperatures and other points

A temperature is a **point** on a scale, counted from an origin, not an
amount. 20 ℃ + 5 ℃ is a point plus a difference:

```cpp
auto room   = point<si::degree_Celsius>(id<"[-50..50] 1/10">{20});
room.point_in(international::degree_Fahrenheit);                 // 68.00 ℉ (units/international.hpp)
room.point_in(si::kelvin);                                       // 293.15 K
auto warmer = room + delta<si::degree_Celsius>(id<"[0..10]">{5});   // 25 ℃
auto rise   = warmer - room;                                     // 5 ℃, a difference
```

`point<U>(v)` makes a point, `delta<U>(v)` a difference. Two points subtract
to a difference, a point and a difference add to a point, and two points do
not add. A point type takes a number in its own unit, as a quantity does:

```cpp
using celsius = id<"[-40..60] 0.5 [deg_C] @ice_point">;
std::vector<celsius> temps = {{21.5, si::degree_Celsius}, {-5, si::degree_Celsius}};
```

A point stores as a quantity does, with the same channels: a reading from a
sensor goes through `try_make`, and `p.with(clamp) = p2`, `p.on_error(ec) = p2`
and the hooks take a point in any unit and from any origin that converts
exactly:

```cpp
double reading = 21.5;                                               // read at run time
auto   t = celsius::try_make(reading, si::degree_Celsius);           // a std::expected point
auto   u = celsius::try_make(reading, si::degree_Celsius, clamp | round_floor);
celsius c{0, si::degree_Celsius};
c.with(clamp | round_floor) = point<si::kelvin>(id<"[0..500]">{400});   // 60 ℃
```

`min`, `max`, `midpoint`, `lerp`, `exact_cast`, `values`, `cursor` and `uniform`
take points too. Of two points with different origins, the result counts from
the first one's.

## Levels

`<q/units/levels.hpp>` adds levels, the logarithm of a ratio as a quantity
(ISO 80000-3). A power level and a field level are in dB or B (1 B = 10 dB): a
level is no plain number, and a power level is no field level. `to_linear`
gives the ratio a level stands for, 10^(L / 10 dB) of a power level and
10^(L / 20 dB) of a field level, and `to_level` the level of a ratio, each
rounded once:

```cpp
using gain  = id<"[-60..60] 1/2 [dB]{field_level} round_half_away">;   // an amplitude's level
using ratio = id<"(0..1024] 1/65536 round_half_away">;
const gain g{-6, isq::field_level[decibel]};
to_linear<ratio>(g);                    // 0.501190185546875
to_level<gain>(ratio{"1/2"_q});         // −6 dB, an expected: a ratio's level may lie past the gain's range
to_level<gain>(ratio{"1/2"_q}, clamp);  // −6 dB
```

Reference levels are points, as temperatures are: dBW and dBm (from 1 W and
1 mW), dBV, dBmV and dBµV (from 1 V, 1 mV and 1 µV), dBSPL (from 20 µPa). A
level of a reference converts to its quantity, and to another reference of
the same one:

```cpp
using dbm        = id<"[-30..30] 1/10 [dBm] @one_milliwatt round_half_away">;
using dbw        = id<"[-60..0] 1/10 [dBW] @one_watt round_half_away">;
using milliwatts = id<"(0..1000] 1/1000 [mW] round_half_away">;
const dbm p{20, dBm};
to_linear<milliwatts>(p);               // 100.000 mW
dbw{p.point_for(one_watt)};             // −10.0 dBW
(p - dbm{14, dBm}).in(decibel);         // 6.0 dB, a difference of levels
```

Two incoherent sources add their powers, not their levels:
`power_sum<Out>(a, b)` is 10·lg(10^(a / 10 dB) + 10^(b / 10 dB)), rounded once
(20 dBm and 17 dBm make 21.8 dBm); `+` adds levels, as gains in a chain do.

A logarithmic frequency range is in octaves, semitones (1/12 oct) and cents
(1/1200 oct). The neper, the decade and dBu are left out: their ratios to
these units are irrational, and libq converts exactly. A reference of your
own is an origin and a `level_reference` of its quantity
(`examples/audio_mixer.cpp` adds dBFS).

## Units of your own

A unit of your own is one declaration: its symbol, and the quantity it
equals. Then it works like the catalog's. It goes in `namespace q::units`
(or a namespace in it), where the catalog is too: a quantity's type names
its unit by text (`id<"[0..100] [ftm]">`), and the text is read there only.
`q` sees everything in it, so `fathom` reads like `si::metre`:

```cpp
namespace q::units
{
  inline constexpr auto fathom = unit<"ftm", 1.8288_q * si::metre>;   // a fathom is 1.8288 m
}

auto depth = 3_q * fathom;
depth.in(si::metre);                                       // 5.4864 m
```

(The definition is a template argument: a one-point num such as
`1.8288_q` or `5_q`, a quantity of one and a point of one are
structural types, so your own templates can take them too.)

For something that is not a physical quantity at all, such as money, hit
points, pixels or ADC counts, declare a **base unit** with a dimension of its
own. It then never mixes with anything else:

```cpp
namespace q::units
{
  inline constexpr auto EUR = base_unit<"EUR", "currency">;   // a new dimension, and its unit
  inline constexpr auto ct  = unit<"ct", 0.01_q * EUR>;
}

auto price = 5_q * EUR + 20_q * ct;                // 520 ct
```

A kind of your own is `kind<"depth", isq::length>`, an origin
`origin<"ice_point", si::absolute_zero + 273.15_q * si::kelvin>`, both in
`q::units` too.

A quantity's type prints as its text either way (`id<"[0..100] [ftm]">`),
and so does a unit's (`unit_t<unit_key{"ftm"}>`, `unit_t<unit_key{"km/h"}>`;
`i * i` is `unit_t<unit_key{"[-1]"}>`). Where a reference shows as a value (a
diagnostic that spells one), a one-line unit is spelled by its whole
definition; name the definition and take its unit with `defined_by`, as the
catalog does, and it shows by name ([named definitions](../advanced/units-model.md#named-definitions-short-symbols)):

```cpp
namespace q::units
{
  inline constexpr unit_def fathom_def{"ftm", 1.8288_q * si::metre};
  inline constexpr auto     fathom = defined_by<fathom_def>;   // printed as (& fathom_def)
}
```
[`own_units.cpp`](../../examples/own_units.cpp) adds a depth kind, °R with an
origin, and bytes; [`money.cpp`](../../examples/money.cpp) a currency with a
tax.

## Geometric algebra

A **basis vector** is a unit of your own whose square you state:
`geometric<+1>`, `geometric<-1>` or `geometric<0>`.
Two different ones anticommute (e₂ e₁ = −e₁ e₂), and the units track the
sign. With `<q/units/geoalg.hpp>`, a sum of different blades is a
multivector, and complex numbers, quaternions and vectors follow:

```cpp
namespace q::units
{
  inline constexpr auto e1 = basis_vector<"e₁", geometric<+1>>;
  inline constexpr auto e2 = basis_vector<"e₂", geometric<+1>>;
  inline constexpr auto i  = unit<"i", e1 * e2>;                 // i·i = -1 follows
}

auto z = (3_q + 4_q * i) * (1_q - 2_q * i);                // 11 - 2 i
auto v = (2_q * si::metre * e1 + si::metre * e2) * i;      // -1 m·e₁ + 2 m·e₂
```

Two other rules share the machinery: `basis_vector<"R", inner>` is a vector
of Rⁿ whose products are dot products, and `basis_vector<"x", polynomial>` a
polynomial's variable ([polynomials](../advanced/polynomials.md)).

[Geometric algebra](../advanced/geometric-algebra.md) has the model, the
operations and the limits; [`complex.cpp`](../../examples/complex.cpp),
[`quaternions.cpp`](../../examples/quaternions.cpp) and
[`geometric_algebra.cpp`](../../examples/geometric_algebra.cpp) use them.

## Policies and hooks on quantities

Everything a num does, a quantity does with its number: the policy is the
number's, and the stores, hooks, `mul<C>`, `sum`, `parse` and the math take
quantities in any unit of the right kind, converted exactly first:

```cpp
id<"[0..60) [s] wrap"> s{50, si::second};
id<"[0..60) [min] wrap"> m{0, si::minute};
s.on_wrap([&](auto&, auto carry) { m += carry * si::minute; }) += 2_q * si::minute;
// s == 50 s (170 s folds to 50 s), m == 2 min
```

## Dimensionless results

A quantity of dimension one is a number: (3 km) / (2 m) converts to a
num holding 1500, and 8 % is 2/25. An angle is the exception: radians are
a kind of their own, so read an angle's number with `numerical_value_in(si::radian)`.

## Text

With `<q/units/io.hpp>`, `to_string(q)`, `<<` and `std::format`
print the number and the unit's symbol: `5 km`, `39.9 km/h`, `20 ℃`, `12 m²`.
A format spec applies to the number (`{:.2f}`), and
`unit_symbol(u, text_encoding::ascii)` gives an ASCII spelling (`um`, `ohm`).
`q::parse<Q>(text)` reads it back, with its unit: `"1.5 h"` into minutes
is 90 min, in any unit that converts exactly; a bare number is
`error::missing_unit` ([reading quantities](../advanced/text.md#reading-a-quantity-with-its-unit)).

## Details

- [The units model](../advanced/units-model.md): dimensions, magnitudes and
  π, kinds, origins, unit options, the catalog, every algorithm on
  quantities, compile time, the differences from mp-units.
- [Math](math.md#quantities): roots of units, trigonometry in degrees.
- [Constants](../advanced/constants.md): c, h, k and the other physical
  constants as quantities.
- [Geometric algebra](../advanced/geometric-algebra.md): basis vectors,
  multivectors and their products.
- The examples by theme are in the [map](../README.md#examples).
