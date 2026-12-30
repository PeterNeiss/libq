# The units model

How `<q/units.hpp>` represents units, kinds and origins, how to declare your own,
every operation on quantities, and the catalog. [Units](../guide/units.md) has
the everyday view.

## The model

| Concept | What it is | Spelled |
|---|---|---|
| dimension | base dimensions to integer powers: length, time, … or your own | `base_dimension<"name">` |
| magnitude | an exact rational × π^k, relative to the coherent unit (m, kg, s, …) | `1000_q * si::metre`, `pi` |
| unit | named units to integer powers, with prefixes and a magnitude | `si::kilo(si::metre) / si::hour` |
| kind | a kind of quantity in the ISQ tree: `height` → `altitude` → `length` | `isq::height` |
| reference | a unit and a kind | `isq::height[si::metre]`, or a bare unit |
| quantity | a num with a reference | `id<"[0..10] [m]">` |
| point | a quantity counted from an origin | `point<si::degree_Celsius>(t)` |

Units, kinds and references are **values**, combined by `consteval` functions. The
names you write, such as `si::metre`, are empty tags that carry them.
`si::metre * si::second / si::second` is `si::metre`, and m·s is the same unit as
s·m.

**A number always names its unit.** `Q{42, si::metre}` puts one in, and
`q.numerical_value_in(si::metre)` reads it. The number may be in another unit:
`minutes{120, si::second}` is 2 min, and `minutes{90, si::second, round_floor}`
is 1 min, rounded once.

**Mistakes are named.** An operation that cannot be done is a deleted overload
with a message ([Reading compiler
errors](diagnostics.md#named-reasons-for-a-unit-mismatch)), so a `requires` probe
answers false.

## Conversions

`q.in(u)` multiplies the grid by the factor between the two units and keeps the
raw. km → m on `id<"[0..10] [km]">` gives `id<"[0..10000] 1000 [m]">` with the
same raw, inch → mm is ×25.4, and all of it is exact.

| Function | Gives |
|---|---|
| `q.in(u)` | the same quantity in unit `u` |
| `q.numerical_value_in(u)` | the number in unit `u` |
| `value_cast<Rep2>(q)` | another number type, stored by its policy |
| `value_cast<u, Rep2>(q)` | in unit `u`, on Rep2 |
| `value_cast<Q>(q)` | the quantity type Q, whose kind must take q's |
| `value_cast<M>(x)` | the multivector type M, part by part ([Geometric algebra](geometric-algebra.md#multivectors)) |
| `kind_cast<isq::height>(q)` | another kind: down the tree, or to a sibling |
| `q.kind` | the kind as a value: `q.kind == isq::length` |

`value_cast` takes flags too: `value_cast<Q>(q, clamp)`. A quantity converts
implicitly where the kind does and the number does, so an N·m quantity goes into
one in J.

### Factors of π round once

A degree is π/180 rad, so no grid holds that conversion and `.in()` refuses it.
`value_cast<si::radian, Out>(q)`, from `<q/units/math.hpp>`, computes π to as many
bits as `Out` needs and rounds once. `value_cast<Q>(q)` does the same into a quantity
type Q. The trigonometric functions take degrees directly
([Math](../guide/math.md#quantities)).

π can also stay in the **unit**: `pi * 2_q * si::second` is the number 2 in the
unit [π·s], and a later `value_cast<si::hour, Out>` rounds once, with the true π.
Write formulas such as π·a·√(a/μ) or 1/(2πRC) that way.

### Dimensionless quantities

A quantity of dimension one converts to a num, its value in unit one: implicitly
when the number does, explicitly when it must round. `q.to<T>()` reads it as a
built-in. Some dimensionless kinds are no plain numbers: angles, solid angles and
[levels](levels.md), and kinds of your own declared `.distinct`. Read their number
with `numerical_value_in(u)`.

## Sums run in the common unit

`+`, `-`, `%` and the comparisons convert both sides to the **common unit**, whose
magnitude is the gcd of the two. km + m runs in m; ft + m runs in 1/1250 m,
printed `[1/381·ft]`. Of two units of one size (J and N·m), the shorter one is
taken. Then num's operator runs, so the result is exact and cannot overflow.

`*` and `/` multiply the units and the kinds. A divisor whose grid holds 0 gives a
`std::expected`, which chains through the operators as a num's does. `pow<N>(q)` is
a repeated exact product; `square(u)` and `cubic(u)` are powers of a unit.

A bare unit is one of itself: `len > si::metre`, `jar += international::pound`,
`-si::metre`. Two units compare as one of each, `si::metre < si::kilo(si::metre)`,
unless their kinds differ or their points count from different zeros (℃ and K):
then compare quantities or points. `std::same_as` tells whether two units are the
same one.

## Quantity kinds

The ISQ tree follows mp-units: length → width → radius, length → altitude →
height, energy → mechanical work, and so on.

- **Up the tree is implicit**: a height is a length.
- **A matching recipe is implicit**: width · height is an area, m/s is a speed,
  force · length is an energy. A named child with another recipe is not:
  force · length is no torque.
- **Down or sideways is explicit**: `kind_cast<isq::height>(length)`.
- **A distinct kind never mixes**: Hz (frequency) and Bq (activity), Gy and Sv, an
  angle and a ratio.

A unit names the kind it measures: `si::hertz` a frequency, `si::metre` any length.
`isq::activity[si::hertz]` is an error. The sum of two kinds has their nearest
common ancestor: width + height is a length.

## Points and origins

A point counts from an origin, which is absolute (`si::absolute_zero`) or at an
exact offset from another: `si::ice_point` is absolute zero + 273.15 K.

```cpp
auto room = point<si::degree_Celsius>(id<"[-50..50] 1/10">{20});
auto k    = room.point_in(si::kelvin);                          // 293.15 K
room.point_in(international::degree_Fahrenheit);                // 68.00 ℉
bool same = k == room;                                          // true: one absolute origin
```

| Spelling | Gives |
|---|---|
| `point<U>(v)` | a point from U's origin (K, ℃ and ℉ have one), else from the dimension's zero |
| `delta<U>(v)` | a difference in U |
| `P{v, u}`, `P::try_make(v, u)` | a point of type P from a number in its own unit |
| `P{p2}`, `P{p2, clamp}`, `exact_cast<P>(p2)`, `value_cast<P>(p2)` | the point p2 as type P: converted to P's unit and origin exactly, then stored |
| `p.point_in(u)` | the same point in `u`, counted from `u`'s origin: 350 ℉ → 530/3 ℃ |
| `p.point_for(o)` | the same point, counted from the origin `o` |
| `p.quantity_from(o)`, `p.quantity_from_zero()` | the quantity from `o`, or from the absolute zero: 20 ℃ → 293.15 ℃ |
| `point ± quantity`, `point − point` | a point; a quantity |
| `min(a, b)`, `max`, `midpoint`, `lerp(a, b, t)` | a point, counted from `a`'s origin |

Points of unrelated absolute origins do not compare. Two points do not add, so a
mean is ref + Σ w·(p − ref) / Σ w
([`sensor_fusion.cpp`](../../examples/sensor_fusion.cpp)).

## Units of your own

Units, kinds, origins and basis vectors of your own are declared in
`namespace q::units`, or a namespace in it. A type's text finds them only there
([which unit a symbol names](../guide/id.md#which-unit-a-symbol-names)).

| Declaration | Defined by |
|---|---|
| `unit<"sym", q, options>` | the quantity it equals (`1.8288_q * si::metre`), another unit (`si::joule / si::second`), or a kind, whose base unit it then is |
| `kind<"name", parent, options>` | a parent kind, a product of kinds (`isq::length / isq::duration`), or a dimension |
| `base_dimension<"name">` | a dimension of your own |
| `base_unit<"sym", "dimension", options>` | a new dimension, its kind and this unit in one |
| `origin<"name", where>` | a kind or a dimension (an absolute origin), or a point (`si::absolute_zero + 273.15_q * si::kelvin`) |
| `basis_vector<"sym", rule, options>` | a basis vector ([geometric algebra](geometric-algebra.md)) |

The options are designated initializers, in this order:

| Option | Of | Means | Default |
|---|---|---|---|
| `.ascii` | a unit | the ASCII symbol | the symbol itself |
| `.kind` | a unit | the kind it measures | its definition's |
| `.origin` | a unit | the origin of its points | none |
| `.space_before = false` | a unit | no space before the symbol (`90°`) | a space |
| `.distinct = true` | a kind | never mixes with its siblings, and is no plain number | false |
| `.recipe` | a kind | the child's own recipe (velocity: displacement / duration) | its parent's |

```cpp
namespace q::units
{
  inline constexpr auto depth     = kind<"depth", isq::length>;
  inline constexpr auto sea_level = origin<"sea_level", isq::length>;
  inline constexpr auto rankine   = unit<"°R", "5/9"_q * si::kelvin, {.ascii = "deg_R", .origin = si::absolute_zero}>;
  inline constexpr auto rpm       = unit<"rpm", one / si::minute, {.kind = isq::frequency}>;
  inline constexpr auto turn      = unit<"tr", 2_q * pi * si::radian, {.space_before = false}>;
  inline constexpr auto stock     = kind<"stock", isq::dimensionless, {.distinct = true}>;   // no plain number
  inline constexpr auto item      = unit<"item", one, {.kind = stock}>;
}
```

**Two currencies** whose rate changes are two base dimensions, and the rate is a
quantity of USD/ETH ([`wei.cpp`](../../examples/wei.cpp)). In the same way a gain in
cts/V turns ADC counts into volts
([`adc_calibration.cpp`](../../examples/adc_calibration.cpp)).

### Named definitions

Where a unit's *value* is a template argument, a compiler message spells it by its
whole definition. Declare the definition as an object of its own, as the catalog
does, and the message shows its name:

```cpp
namespace q::units
{
  inline constexpr unit_def fathom_def{"ftm", 1.8288_q * si::metre};
  inline constexpr auto     fathom = defined_by<fathom_def>;   // shown as (& q::units::fathom_def)
}
```

`kind_def`, `origin_def` and `basis_vector_def` work the same way. In a header the
definition must be `inline constexpr`.

### Identity and limits

- A unit, a kind, an origin or a base dimension is known by its content, so the
  same declaration in two places is the same thing. `base_dimension<"length">` is
  the SI one.
- A unit's symbol is part of its identity: J and N·m are different units of one
  magnitude, and convert implicitly.
- A unit has at most 6 named units, each with an exponent up to ±9, and 12 in all.

## num's algorithms on quantities

Each converts its operands exactly into the target's unit and then runs on the
numbers, so it rounds once and checks once.

| Spelling | Does |
|---|---|
| `Q{q, clamp}`, `Q{v, u, clamp}`, `Q::try_make(v, u, clamp)`, `exact_cast<Q>(q)` | the one-time stores |
| `q.with(F) = d`, `q.on_error(ec) += d`, `q.on_wrap(f) += d` | stores with flags, a channel or a [hook](hooks-and-errors.md#hooks): `=`, `+=` and `-=` take quantities, `*=` and `/=` numbers |
| `mul<C>(a, b)`, `div<C>(a, b)` | a·b or a/b rounded once into `C`, a quantity type or its number type |
| `sum<Q>(range)` | the total, checked once, of quantities in any unit that converts |
| `div(a, b, …)`, `mod(a, b, …)`, `divmod(a, b, …)`, `a %= b` | the quotient of `div` has the units divided; a remainder is in the common unit, and `divmod`'s quotient a number |
| `min`, `max`, `midpoint`, `lerp(a, b, t)` | in the common unit; `t` is a number |
| `++q`, `q--` | one notch |
| `lower_of<Q>`, `upper_of<Q>`, `notch_of<Q>` | with the unit. Of a point type the limits are points and the notch a difference. `grid_of<Q::rep>` is the grid without the unit |
| `q.step()`, `Q::from_step(i)`, `step_count_of<Q>`, `step_t<Q>` | as on a num |
| `values<Q>`, `cursor<Q, Step>`, `uniform<Q>(rng)` | the grid's quantities; `Step` is a number in Q's unit |
| `conversion_overflows<Q>(v, u)`, `conversion_rounds<Q>`, `conversion_loses<Q>` | whether a number fits: a plain one in Q's unit, a num in any unit `u` |
| `parse<Q>(text)`, `parse_exact<Q>(text)` | [text](text.md#reading-a-quantity-with-its-unit) with its unit |
| `std::hash<Q>`, `std::numeric_limits<Q>` | the number's, with the limits as quantities |

```cpp
id<"[0..86399] [s]"> t{3725, si::second};
auto [h, rest] = divmod(t, si::hour);             // 1 and 125 s
```

## The catalog

| Namespace | Holds |
|---|---|
| `isq` | about 85 kinds: space and time, mechanics, thermodynamics, electromagnetism, light and radiation |
| `si` | the base units, the 22 named derived units, the prefixes quecto … quetta, the units accepted with the SI (min, h, d, au, °, ′, ″, a, ha, L, t, eV, Da), and the origins `absolute_zero` and `ice_point` |
| `q::units` | `one`, `percent` (%), `per_mille` (‰) |
| `international` | yd, ft, in, mi, nmi, lb, oz, lbf, kn, ℉, in `<q/units/international.hpp>` |
| `si2019`, `codata2022` | the units of the [physical constants](constants.md), in `<q/units/constants.hpp>` |

[The map](../README.md#headers) has all headers. `<q/units/core.hpp>` is the
machinery without the catalog, enough for units of your own. The opt-in headers
`units/io.hpp`, `units/random.hpp`, `units/mdspan.hpp` and `units/geoalg.hpp` bring
only that machinery, so include `units.hpp` as well to name `si::metre`.

**Compile time.** On the maintainer's machine `units.hpp` adds about 0.5 s to
`id.hpp`, `units/io.hpp` another 0.5 s, and each expression on a new grid about
20 ms more than on nums. `tools/units_compile_time.sh` measures it.

## Differences from mp-units

- The number is always a num, so conversions and mixed-unit sums are exact and
  cannot overflow. There are no `double` or `int` representations.
- There are no vector or tensor characters. Vectors are multivectors over basis
  vectors ([geometric algebra](geometric-algebra.md)).
- A factor of π rounds once through `value_cast`, never implicitly, and the
  trigonometry of degrees reduces exactly.
- Levels in dB and octaves are kinds ([levels](levels.md)). There is no neper and
  no decade, whose ratios are irrational.
- The kind rules are simpler: a recipe matches factor by factor, and other recipes
  need `kind_cast`.
- num's policies, hooks and algorithms work on quantities.
