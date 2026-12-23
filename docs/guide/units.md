# Units

`<q/units.hpp>` adds physical quantities: a num with a unit. Units, dimensions
and kinds of quantity are checked at compile time, and you can add your own. The
design follows [mp-units](https://github.com/mpusz/mp-units), without depending
on it.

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

A number goes in with its unit named, and comes out with its unit named:

```cpp
id<"[0..100] [m]"> d{42, si::metre};                      // a number and its unit
auto c = 800_q * si::metre;                               // a constant: a point times a unit
auto n = d.numerical_value_in(si::metre);                 // 42, a num
```

`d{42}`, `42 * si::metre` and `d * 2` do not compile, and the messages say what
to write: `d{42, si::metre}`, `42_q`, `2_q`.

Units combine with `*` and `/` (`km / si::hour`), take prefixes
(`si::milli(si::second)`) and powers (`square(si::metre)`).

| Names | Header |
|---|---|
| `si::`: the SI units and prefixes; `isq::`: the kinds of quantity; `percent` | `<q/units.hpp>` |
| `international::`: foot, pound, ℉, … | `<q/units/international.hpp>` |
| `si2019::`, `codata2022::`: c, h, e, … ([constants](../advanced/constants.md)) | `<q/units/constants.hpp>` |
| `decibel`, `dBm`, `octave`, … ([levels](../advanced/levels.md)) | `<q/units/levels.hpp>` |

## Conversions

A unit conversion rescales the grid and keeps the stored integer, so it is
**exact and free**: km → mm on `id<"[0..10] [km]">` is the same byte, read on a
grid 10⁶ times larger.

| Write | Gives |
|---|---|
| `q.in(u)` | the same quantity in unit `u` |
| `q.numerical_value_in(u)` | the number in unit `u`, a num |
| `value_cast<Number>(q)`, `value_cast<Q>(q)` | the quantity on another number type or quantity type, stored under its policy |
| `Q{q, clamp}`, `Q{v, u, clamp}`, `Q::try_make(v, u)`, `exact_cast<Q>(q)` | the stores of [Policies](policies.md) |

Degrees to radians multiplies by π, which no grid holds, so `.in()` refuses it.
Round it once: `value_cast<si::radian, Out>(q)`, from `<q/units/math.hpp>`.

## Sums and comparisons

`+`, `-` and comparisons convert both sides to their **common unit**, exactly:
km + m runs in metres, EUR + ct in cents. `*` and `/` multiply the units: metres
over minutes is m/min, and `.in(km / si::hour)` turns it into km/h.

```cpp
total > 10_q * km;                 // true: 13300 m is more than 10000 m
total > si::metre;                 // true: in a sum or a comparison, a unit is one of itself
divmod(total, km);                 // 13 and 300 m
// total + si::second;             // does not compile: a length and a duration
// total > 1000;                   // does not compile: a length is no number
```

**Dimensionless quantities are numbers.** (3 km) / (2 m) converts to a num
holding 1500, and 8 % to 2/25. A percentage compares with any number, `p < 1`,
and adds to a num: 5 % + `1_q` is 105 %. An angle is the exception: it
is no plain number, so read it with `numerical_value_in(si::radian)`.

## Kinds

Quantities of one dimension can be of different *kinds*. A frequency (Hz) and an
activity (Bq) are both 1/s and never add. A height is a length and converts to
one on its own; the other way is explicit, `kind_cast<isq::height>(length)`.
Most programs only need the units;
[the units model](../advanced/units-model.md#quantity-kinds) has the rules.

## Temperatures and other points

A temperature is a **point** on a scale, counted from an origin, not an
amount. The difference of two points is a quantity, a point and a difference add
to a point, and two points do not add:

```cpp
auto room   = point<si::degree_Celsius>(id<"[-50..50] 1/10">{20});
room.point_in(international::degree_Fahrenheit);                 // 68.00 ℉
room.point_in(si::kelvin);                                       // 293.15 K
auto warmer = room + delta<si::degree_Celsius>(id<"[0..10]">{5});   // 25.0 ℃
auto rise   = warmer - room;                                     // 5.0 ℃, a difference
```

`point<U>(v)` makes a point, `delta<U>(v)` a difference, and `p.point_in(u)`
converts a point. A named point type stores under its policy, as a quantity
does, from any unit and origin that converts exactly:

```cpp
using celsius = id<"[-40..60] 0.5 [deg_C] @ice_point">;
double  reading = 21.5;                                              // read at run time
auto    t = celsius::try_make(reading, si::degree_Celsius);          // a std::expected point
celsius outside{0, si::degree_Celsius};
outside.with(clamp | round_floor) = point<si::kelvin>(id<"[0..500]">{400});   // 60 ℃
```

`min`, `max`, `midpoint`, `lerp`, `values`, `cursor` and `uniform` take points
too. A mean of points needs differences, as in
[`sensor_fusion.cpp`](../../examples/sensor_fusion.cpp). A level such as dBm is
also a point, counted from its reference ([Levels](../advanced/levels.md)).

## Units of your own

A unit of your own is one declaration in `namespace q::units`: its symbol, and
the quantity it equals. A symbol the catalog does not have yet makes the unit
readable in a type's text too:

```cpp
namespace q::units
{
  inline constexpr auto fathom = unit<"ftm", 1.8288_q * si::metre>;   // a fathom is 1.8288 m
}

id<"[0..100] [ftm]"> depth{3, fathom};
depth.in(si::metre);                                       // 5.4864 m
```

Something that is no physical quantity at all, such as money, hit points, pixels
or ADC counts, is a **base unit** with a dimension of its own. It never mixes
with anything else:

```cpp
namespace q::units
{
  inline constexpr auto EUR = base_unit<"EUR", "currency">;   // a new dimension, and its unit
  inline constexpr auto ct  = unit<"ct", 0.01_q * EUR>;
}

auto price = 5_q * EUR + 20_q * ct;                // 520 ct
```

Kinds and origins of your own, and the options of a unit, are in
[the units model](../advanced/units-model.md#units-of-your-own).
[`own_units.cpp`](../../examples/own_units.cpp) adds a depth kind, °R and bytes;
[`money.cpp`](../../examples/money.cpp) a currency with a tax.

## Policies and hooks

The policy of a quantity is its number's. The stores, the hooks, `mul<Out>`,
`div<Out>` and `sum` take quantities in any unit that converts, and round once:

```cpp
id<"[0..60) [s] wrap"> s{50, si::second};
id<"[0..60) [min] wrap"> m{0, si::minute};
s.on_wrap([&](auto&, auto carry) { m += carry * si::minute; }) += 2_q * si::minute;
// s == 50 s (170 s folds to 50 s), m == 2 min
```

## Text

With `<q/units/io.hpp>`, `to_string(q)`, `<<` and `std::format` print the number
and the unit's symbol: `5 km`, `39.9 km/h`, `20 ℃`, `12 m²`. A format spec
applies to the number (`{:.2f}`).

`parse<Q>(text)` reads a number with its unit, any unit that converts exactly:
`"1.5 h"` into minutes is 90 min. A bare number is `error::missing_unit`
([Text in detail](../advanced/text.md#reading-a-quantity-with-its-unit)).

## Geometric algebra

A **basis vector** is a unit of your own whose square you state. Different ones
anticommute, and a sum of different blades is a multivector, so complex numbers,
quaternions and vectors follow:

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

[Geometric algebra](../advanced/geometric-algebra.md) has the operations;
[polynomials](../advanced/polynomials.md) use the same machinery.

## Details

- [The units model](../advanced/units-model.md): kinds, origins, the catalog,
  every algorithm on quantities, the differences from mp-units.
- [Math](math.md#quantities): roots of units, trigonometry in degrees.
- The [examples](../README.md#examples) by theme.
