# The units model

How `<q/units.hpp>` represents units, dimensions, kinds and
origins, the full list of operations on quantities, the catalog, and what the
header costs to compile. [Units](../guide/units.md) has the everyday view.

## The model

| Concept | What it is | Spelled |
|---|---|---|
| dimension | base dimensions to integer powers: length, mass, time… or your own | `dimension_of(si::newton.value)` |
| magnitude | an exact rational × π^k, relative to the coherent unit (m, kg, s, EUR…) | `1000_q * si::metre`, `pi` |
| unit | named units to integer powers, with prefixes and a magnitude | `si::kilo(si::metre) / si::hour` |
| kind | a kind of quantity in the ISQ tree: `height` → `altitude` → `length` | `isq::height` |
| reference | a unit and a kind | `isq::height[si::metre]`, or a bare unit |
| quantity | a number (a num) of a reference | `id<"[0..10] [m]">` |
| quantity point | a quantity counted from an origin | `point<si::degree_Celsius>(t)` |

Units, kinds and references are **values**, combined by `consteval`
functions, not type lists that the compiler has to sort and simplify. The
names you write (`si::metre`, `isq::height`) are empty tags whose type carries
the value. `si::metre * si::second / si::second` is `si::metre`, and m·s is
the same unit as s·m.

The number is always a num, and it goes in and out with its unit named:
`Q{42, si::metre}` and `q.numerical_value_in(si::metre)`, so the unit is
visible wherever a number becomes a quantity or a quantity a number. A
number in another unit of the quantity is scaled: `minutes{120, si::second}`
is 2 min. A num converts exactly first; a plain number is stored once,
onto Q's grid in the unit named, so `minutes{90, si::second, round_floor}` is
1 min and a run-time number takes a channel as any store does
(`minutes::try_make(n, si::second)`). `Q{42}` and `q.numerical_value()` name no unit and do not compile. A
raw scalar has no grid either, so `42 * si::metre` and `q * 2` do not compile,
and the message says to write `42_q`.

An operation that cannot happen is a constraint failure: `requires { a + b; }`
is false for a length and a duration, for Hz and Bq, for `q * 2`, for
`q.in(si::second)` on a length, and for any number operation libq rejects. A
call says why: each reason is a deleted overload with a message
([diagnostics](diagnostics.md#named-reasons-for-a-unit-mismatch)).

## Conversions are grid rescales

`q.in(u)` multiplies the grid's interval and notch by the factor between the
two units and keeps the raw. km → m on `id<"[0..10]">` gives
`id<"[0..10000]">` with notch 1000 and the same raw; km → mm compiles to a
single `mov` (pinned by a codegen test). m → km gives notch 1/1000, and
inch → mm is ×25.4. All exact. The rescaled number keeps its policy.

| Function | Gives |
|---|---|
| `q.in(u)`, `q.in<u>()` | the same quantity in unit `u`, exact |
| `q.numerical_value_in(u)` | the num, in unit `u` (the stored one in q's own unit) |
| `value_cast<Rep2>(q)`, `value_cast<Rep2>(q, clamp)` | another number type, stored by its policy, or the call's flags over it |
| `value_cast<u, Rep2>(q)`, `value_cast<u, Rep2>(q, clamp)` | in unit `u`, into Rep2 |
| `value_cast<Q>(q)`, `value_cast<Q>(q, clamp)` | into the quantity type Q, whose kind must take q's |
| `kind_cast<isq::height>(q)` | another kind: down the tree, or across to a sibling |
| `q.kind` | the kind as a value: `q.kind == isq::length` |

A conversion is implicit when the
kind converts implicitly and the rescaled number converts implicitly into the
target's number: `id<quantity_key<si::joule, R>>` takes an N·m quantity.

### Factors of π round once

A degree is π/180 rad, so no grid can represent that conversion, and `.in()`
refuses it with a message. `value_cast<si::radian, Out>(q)` (units/math.hpp)
computes the exact x·π/180 with π to as many bits as `Out` needs, and rounds
once onto `Out`, which needs a rounding mode. Only factors of π and 1/π are
supported. The trigonometric functions round once across π too: `sin`,
`cos` and `tan` take an angle in degrees, and `asin`, `acos`, `atan` and
`atan2` give one when the named result is in degrees
([Math](../guide/math.md#quantities)).

π can scale a quantity too: `pi * q` multiplies the **unit**, not the
number. `pi * 2_q * si::second` is the number 2 in the unit [π·s], so
π is never approximated, and a later `value_cast<si::hour, Out>(…)` rounds
once, with the true π. That is how to write π·a·√(a/μ) or 1/(2πRC):
`x * math::pi` approximates π to `x`'s resolution, and the grid numbers would
grow with every product.

### Dimensionless quantities are numbers

A quantity of dimension one converts to a num: implicitly when its number
does, explicitly when the target must round. The number is its value in unit
one: (21 kg) / (6 kg) is 3.5, (3 km) / (2 m) is 1500, and 8 % is 2/25;
`q.to<T>()` reads it as a built-in, as on a num. An angle
stays a quantity: radians and steradians are distinct kinds, and so is
a π-scaled ratio; read their number with `numerical_value_in(u)`. A dimensionless
kind of your own works the same way, as the catalog's levels do
(`<q/units/levels.hpp>`): a level in dB is no plain number, but L / (20 dB) is
one.

## Sums run in the common unit

`+`, `-`, `%` and the comparisons convert both sides to the **common unit**,
whose magnitude is the gcd of the two. km + m runs in m; ft + m runs in
1/1250 m, printed `[1/381·ft]`, and m + ft is the same type. Two spellings of
one size (J and N·m) add in the shorter one. Both conversions are exact
rescales, then num's `+` runs, so the result is exact and its grid is the
tight hull of the operands. (mp-units forms the sum from the unscaled
numbers; here a valid mixed-unit sum cannot overflow.)

`*` and `/` multiply the units and kinds, and num's `*` and `/` the
numbers. A divisor whose grid holds 0 gives `std::expected<quantity, error>`.
`pow<N>(q)` is a repeated exact product.

## Quantity kinds

The ISQ tree follows mp-units: length → width → radius, length → altitude →
height, energy → mechanical work → kinetic energy, and so on.

- **Implicit up the tree**: a height is a length.
- **Implicit from a matching recipe**: width·height → area, mass·speed² →
  kinetic energy, m/s (no kind) → speed. A recipe that reaches a named root by
  dimension converts too (force·length → energy); a named child with another
  recipe does not (force·length ↛ torque).
- **Explicit down or sideways** within one kind:
  `kind_cast<isq::height>(length)`.
- **Never across a distinct kind's boundary.** Angular measure is dimensionless but
  no plain ratio; phase angle and solid angle are kinds of their own. Separate
  roots of one dimension never mix: Hz (frequency) + Bq (activity), and Gy +
  Sv, do not compile.

A unit names the kind it measures: `si::hertz` a frequency, `si::metre` any
length. A quantity of a bare unit takes every kind under that kind, and
`isq::activity[si::hertz]` is an error. Adding two kinds gives their nearest
common ancestor: width + height is a length.

## Points and origins

`id<point_key<R, O, Rep>>` counts a quantity from an origin. An origin is
absolute (`si::absolute_zero`) or at an exact offset from one: `si::ice_point`
is absolute zero + 273.15 K, `international::zeroth_degree_Fahrenheit`
(`<q/units/international.hpp>`) is 45967/180 K. Changing the origin shifts
the grid by the offset in the point's unit, and num's offset grids keep that
exact:

```cpp
auto room = point<si::degree_Celsius>(id<"[-50..50] 1/10">{20});
auto k    = room.point_for(si::absolute_zero).in(si::kelvin);   // 293.15 K
room.point_in(international::degree_Fahrenheit);                // 68.00 ℉
bool same = k == room;                                          // true: one absolute origin
```

| Spelling | Gives |
|---|---|
| `point<U>(v)` | a point counted from U's origin (K, ℃ and ℉ have one), else the dimension's zero |
| `P{v, u}`, `P{v, u, clamp}` | a point of type P = `id<point_key<R, O, Rep>>` from a number in its own unit, counted from O |
| `P::try_make(v, u)`, `P::try_make(v, u, clamp)` | the same for a run-time number, a `std::expected` point |
| `P{p2, clamp}`, `exact_cast<P>(p2)`, `value_cast<P>(p2)` | another point, counted from P's origin in P's unit exactly first, then stored |
| `p.with(clamp) = p2`, `p.on_error(ec) += q`, `p.on_wrap(f) += q` | one store under other flags, into a channel or with a hook, which gets the point |
| `min(a, b)`, `max`, `midpoint`, `lerp(a, b, t)` | a point from `a`'s origin |
| `values<P>`, `cursor<P, Step>`, `uniform<P>(rng)` | the grid's points; `Step` is a number in P's unit |
| `delta<U>(v)` | a difference in U, to add to a point |
| `p.point_in(u)` | the same point in `u`, counted from `u`'s origin: 350 ℉ → 530/3 ℃ |
| `p.in(u)` | the same point in `u`, keeping the origin |
| `p.point_for(o)` | the same point, counted from origin `o` |
| `p.quantity_from(o)`, `p.quantity_from_zero()` | the quantity from origin `o`, or from the absolute zero: 20 ℃ → 293.15 ℃ |
| `value_cast<Rep2>(p)`, `value_cast<u, Rep2>(p)` | the point with its quantity cast, keeping the origin: an oven onto whole degrees |
| point ± quantity, point − point | a point; a quantity |
| `si::absolute_zero + q` | a point |

Points of two unrelated absolute origins have no difference and do not
compare. A point has no `+` with another point, so a mean of points is the
affine one: ref + Σ w·(p − ref) / Σ w
([`sensor_fusion.cpp`](../../examples/sensor_fusion.cpp)).

## Units of your own

Each is one declaration, used like the catalog's. The name is a template
argument, so a declaration is its own identity: the same declaration in two
places is the same unit.

Units, kinds, origins and basis vectors of your own are declared in
`namespace q::units` or a namespace in it, as the catalog is
(`q::units::si`, `q::units::isq`, …). A quantity's type names its unit,
kind and origin by text, and a text is read there and nowhere else: the
catalog first, then the rest of `q::units` (each name once, where it is
first read). `q` sees all of it (`using namespace units;`), so
`si::metre` and `q::si::metre` still name the metre, and your `fathom`
reads like it after `using namespace q;`.

```cpp
namespace q::units
{
  inline constexpr auto fathom    = unit<"ftm", 1.8288_q * si::metre>;
  inline constexpr auto depth     = kind<"depth", isq::length>;
  inline constexpr auto sea_level = origin<"sea_level", isq::length>;
}
```

| Declaration | Defined by |
|---|---|
| `unit<"sym", q, options>` | the quantity it equals (`1.8288_q * si::metre`), another unit (`si::joule / si::second`), or a kind, whose base unit it then is (`unit<"EUR", money>`) |
| `kind<"name", parent, options>` | a kind (a child of it), a product of kinds (`isq::length / isq::duration`), or a dimension (a base quantity) |
| `base_dimension<"name">` | a dimension of your own |
| `base_unit<"sym", "dimension", options>` | a new dimension, its kind and this unit in one |
| `origin<"name", where>` | a kind or a dimension (an absolute origin), or a point of another origin (`si::absolute_zero + 273.15_q * si::kelvin`) |
| `basis_vector<"sym", square, options>` | a basis vector of a geometric algebra |

A unit's options, each optional, as designated initializers in this order:

| Option | Means | Default |
|---|---|---|
| `.ascii` | the ASCII symbol | the symbol itself |
| `.kind` | the kind it measures | its definition's |
| `.origin` | the default origin of its points | none |
| `.space_before = false` | no space before the symbol (`90°`) | a space |

A kind's options: `.distinct = true` for a kind that never mixes with its
siblings (activity and frequency are both 1/s), and `.recipe` for a child with
a recipe of its own (velocity: displacement / duration, under speed).

```cpp
namespace q::units
{
  inline constexpr auto rankine = unit<"°R", "5/9"_q * si::kelvin, {.ascii = "deg_R", .origin = si::absolute_zero}>;
  inline constexpr auto rpm     = unit<"rpm", one / si::minute, {.kind = isq::frequency}>;
  inline constexpr auto turn    = unit<"tr", 2_q * pi * si::radian, {.space_before = false}>;
  inline constexpr auto stock   = kind<"stock", isq::dimensionless, {.distinct = true}>;   // no plain number
  inline constexpr auto item    = unit<"item", one, {.kind = stock}>;
}
```

`pi` is the number π as a unit, exactly: a unit that is a multiple of π says
so (`"1/180"_q * pi * si::radian` is the degree), and `pi * q` is the
quantity `q` in a unit scaled by π.

### Named definitions: short symbols

A quantity's type prints as its text however its unit is declared
(`id<"[0..100] [ftm]">`), and a unit's and a reference tag's type too
(`unit_t<unit_key{"ftm"}>`, `isq::height[si::metre]` is
`reference_t<reference_key{"[m]{height}"}>`).
A unit's value, though, is spelled by its content where it is a template
argument: diagnostics that show a reference, and the symbols of functions
that take one. The catalog declares each entry as a named definition object
and its name, so these spell `si::volt` as `(& q::units::si::volt_def)`. Yours can be declared the
same way; `unit_def`, `kind_def`, `origin_def` and `basis_vector_def` take the
arguments of `unit<…>`, `kind<…>`, `origin<…>` and `basis_vector<…>`:

```cpp
namespace q::units
{
  inline constexpr unit_def fathom_def{"ftm", 1.8288_q * si::metre};
  inline constexpr auto     fathom = defined_by<fathom_def>;
}
```

In a header, declare the definition `inline constexpr`, so that every
translation unit has the same one.

### Base dimensions of your own

Every base dimension is a `base_dimension<"name">`, and a dimension holds
any number of them. The catalog declares the seven SI ones that way
(`isq::length` is `kind<"length", base_dimension<"length">>`), and one of
yours is declared the same way. Its base quantity and units follow as usual.
A base dimension is its name, so `base_dimension<"length">` is the SI one, and
`base_unit<"m", "length">` equals `si::metre`: it converts, but is another
type, since the catalog's metre is a named definition (below).
Money then never adds to a length or a plain number, EUR/kg is a dimension of
its own, and EUR + ct runs in ct. The same shape gives hit points, pixels,
packets, gas, or ADC counts. Two currencies whose rate changes are two base
dimensions, and the rate is a quantity of USD/ETH
([`wei.cpp`](../../examples/wei.cpp)).

For ADC counts, a gain in cts/V is not a 1/V. With a gain type whose range
excludes 0, (raw − offset) / gain is a plain voltage; checking a two-point
calibration's gain into that type once with `value_cast` means no later
division can fail ([`adc_calibration.cpp`](../../examples/adc_calibration.cpp)).

### Basis vectors

`basis_vector<"e₁", geometric<+1>>` is a base dimension of your own together with its unit;
`geometric<S>` states its square S, +1, −1 or 0. Its exponent is 0 or 1, and two different
basis vectors anticommute, so a unit's magnitude carries a sign
(`e2 * e1` is −1 times e₁ e₂), and a product of quantities moves that sign to
the number. Sums of different blades are multivectors, in
`<q/units/geoalg.hpp>`;
[geometric algebra](geometric-algebra.md) has the model and the operations.

```cpp
namespace q::units { inline constexpr auto e1 = basis_vector<"e₁", geometric<+1>, {.ascii = "e1"}>; }
```

### Identity and limits

Entries compare by content: a base dimension by its name, a kind by its name,
dimension, recipe, kind boundary and parent chain; a unit by its symbols,
dimension, magnitude, kind and origin; a basis vector also by its rule (`geometric<S>`).
A unit's type is its text (`unit_t<unit_key{"ftm"}>`), so two units with one
text are one type, and a unit of your own needs a symbol of its own: one the
catalog reads is an error where the unit is declared, and two of your own
with one symbol and different definitions leave the symbol unread. A kind and
an origin are one type per content when declared in one line; as a named
definition, the catalog's or one of yours with `defined_by` (below), one type
per object: two with equal content compare equal and convert, but are
different types. A unit holds at most 6 named units, a recipe at most 6
kinds; a unit's text, and so a unit type, holds an exponent up to ±9 per
symbol and 12 in all; past that is a compile error.

## num's algorithms on quantities

The rest of num's vocabulary works on quantities. Each one converts its
operands exactly into the target's unit, then calls the num function on
the numbers, so it still rounds once and checks once.

| Spelling | Does |
|---|---|
| `q.on_wrap(f) += d`, `on_clamp`, `on_error` | a store with a hook: `d` is a quantity, converted as `+=` does; `f` gets the quantity, then the carry (a count of periods), the overshoot (a quantity in Q's unit) or the error |
| `q.with(F) = d`, `q.on_error(ec) += d` | a store under the flags `F` over the number's own, or setting `ec` instead of raising; `=`, `+=` and `-=` take quantities, `*=` and `/=` numbers (`*=` a builtin integer too: `q *= 2`) |
| `Q{q, clamp \| Round}`, `Q{q, wrap}` | a quantity, converted to Q's unit exactly first |
| `Q{v, u, clamp}` | a number `v` in unit `u`, as `Q{v, u}` takes it |
| `exact_cast<Q>(q)` | a quantity, stored exactly or reported |
| `Q::try_make(v, u, F)` | the number's `try_make` of `v` in unit `u` |
| `min(a, b)`, `max(a, b)`, `midpoint(a, b)` | in the common unit, as `+`; `midpoint` is exact |
| `q.to<T>()` | a dimensionless quantity's number as a built-in |
| `++q`, `q--` | one notch of the number up or down, under its policy |
| `mul<C>(a, b)`, `div<C>(a, b)` (a flag may follow: `mul<C>(a, b, round_floor)`) | a·b or a/b rounded once into `C`: a quantity type, or its number (the unit is the product's; a plain num for a dimensionless result); the factor between units folds into the exact product |
| `add_all(…)`, `mul_all(…)`, `sum<Q>(range)` | the folds; `sum<Q>` takes quantities in any unit that converts to Q's |
| `add(a, b, args…)`, `sub`, `mod`, `mul`, `div` | num's free arithmetic with a per-call flag or `error&`: sums in the common unit, products and quotients with the units multiplied |
| `a %= b` | the remainder in Q's unit; `t %= si::hour` too. A divisor whose grid holds 0 names a channel |
| `lower_of<Q>`, `upper_of<Q>`, `notch_of<Q>` | the limits and the notch as quantities (of a point type: the limits as points, the notch as a difference); `grid_of<Q::rep>` is the grid without the unit |
| `q.step()`, `Q::from_step(i)`, `step_count_of<Q>`, `step_t<Q>` | the number's count of notches, as on a num |
| `divmod(a, b, args…)` | in the common unit: the quotient a number, the remainder a quantity |
| `lerp` | on quantities in their common unit; `lerp`'s t is a number |
| `q::parse<Q>(text, F)`, `parse<Q>(number, unit, F)`, `parse<Q>(number, u, F)`, `q::parse_exact<Q>(…)`, `>>` into `std::expected<Q, error>` | the number with its unit, in any unit in `q::units` that converts exactly ([text](text.md#reading-a-quantity-with-its-unit)) |
| `conversion_overflows<Q>(v, u)`, `conversion_rounds<Q>`, `conversion_loses<Q>` | a number `v` in unit `u` against Q's grid |
| `values<Q>`, `cursor<Q, Step>` | the number's grid, as quantities; `Step` is a number in Q's unit |
| `q::uniform<Q>(rng)` | units/random.hpp: a number drawn from Q's grid, in Q's unit |
| `std::hash<Q>`, `std::numeric_limits<Q>` | the number's, with the limits as quantities |

```cpp
id<"[0..86399] [s]"> t{3725, si::second};
auto [h, rest] = divmod(t, si::hour);             // 1, 125 s: the remainder keeps its unit
```

An `expected` quantity, from a division by a grid that holds 0, chains
through `+ - * / %` as an `expected` num does; the first error wins.

## The catalog

| Namespace | Holds |
|---|---|
| `isq` | about 85 kinds: base quantities, space and time, mechanics, thermodynamics, electromagnetism, light and radiation; `time` and `work` are aliases |
| `si` | the base units, the 22 named derived units, the prefixes quecto … quetta, the accepted non-SI units min, h, d, au, °, ′, ″, a, ha, L, t; the eV and the Da; the origins `absolute_zero` and `ice_point` |
| `si2019` | in `<q/units/constants.hpp>`: the defining constants as units (Δν_Cs, c, K_cd, h, e, k, N_A) and g₀: `1_q * si2019::speed_of_light_in_vacuum` is c exactly |
| `international` | in `<q/units/international.hpp>`: yd, ft, in, mi, nmi, lb, oz, lbf, kn, ℉ |
| `q::units` | `percent` (%) and `per_mille` (‰): dimensionless; `one`, the unit of a number |

[Constants](constants.md) adds the constants that follow from the SI ones
(ħ, R, F, K_J, R_K, G₀, Φ₀, σ, c₁, c₂), the standard atmosphere and the
CODATA 2022 measured values, as quantities of their kind. Grid numbers have
any size, so the prefixes past 10^±18, the eV, the Da and the SI constants h,
e, k and N_A are exact; E = h·ν comes out exact.

The catalog gives each unit by its magnitude and its kind, or its dimension
where it has no kind of its own (`unit_def{"N", isq::force}`,
`unit_def{"W", detail::mag<1>, detail::si_dimension({.L = 2, .M = 1, .T = -3})}`),
and a derived constant by its formula on the defining constants' magnitudes and
dimensions. That forms no unit to define one, where the forms of your own units
(`si::kilogram * si::metre / square(si::second)`) form a unit type and read its
text back for each step. `tests/units_catalog.test.cpp` defines every entry the
second way and checks that the two are the same.

## Headers

`units.hpp` is `units/core.hpp` (the machinery) plus `units/systems.hpp` (the
catalog); units of your own need only `units/core.hpp`. The international units
(`units/international.hpp`) and the physical constants with their units
(`units/constants.hpp`) are headers of their own. `units/math.hpp` adds
the functions that need the math engine, `units/io.hpp` the text,
`units/random.hpp` `uniform<Q>(rng)`, and `units/geoalg.hpp` multivectors and
the products of geometric algebra. They are separate headers so that
`units.hpp` alone compiles fast. `units/io.hpp`, `units/mdspan.hpp`,
`units/random.hpp` and `units/geoalg.hpp` bring the machinery
(`units/core.hpp`), not the catalog: a translation unit that names `si::metre`
includes `units.hpp`.

`units.hpp` needs no text support; `units/io.hpp` includes `id/io.hpp`,
`<ostream>` and `<string>`, so printing needs a hosted standard library
([freestanding](freestanding.md)). `units/random.hpp` needs a hosted build
without `LIBQ_MATH_NO_FP`, as `id/random.hpp` does. Under
`LIBQ_MATH_NO_FP` on a hosted build everything else works: no units
header uses floating point.

## Compile time

`tools/units_compile_time.sh <cxx> include [<std>]` times four
translation units (best of three). On the maintainer's machine:

| Compiler | id.hpp | units.hpp | 200 num expressions | as quantities |
|---|---:|---:|---:|---:|
| GCC 16, C++26 | 0.60 s | 1.11 s | 5.32 s | 9.60 s |

The header adds about 0.5 s; printing (`units/io.hpp`, through
`id/io.hpp`) adds another 0.5 s. Units of your own need only
`units/core.hpp`, without the catalog, which saves about 0.3 s of it: the
catalog defines and indexes each of its kinds and units, so a text can read
them. Each of the 200 expressions uses its own grid, so half of the time is
num's arithmetic on those grids; units add about 20 ms per expression.

## Differences from mp-units

- The number is always a num: no `double` or `int` representations, and
  no vector or tensor characters. Vectors are multivectors over basis vectors
  of your own instead ([geometric algebra](geometric-algebra.md)): 2 m·e₁ +
  1 m·e₂ is a sum of two quantities, each with its own grid.
- Levels (`<q/units/levels.hpp>`) are dimensionless kinds in dB, B and
  octaves, whose conversions to and from a ratio (`to_linear`, `to_level`)
  round once. Only units with exact ratios are there: no neper, no decade.
- Conversions and mixed-unit sums are exact, and the result grids are
  inferred.
- A unit's symbol is part of its identity: J and N·m are different units of
  one magnitude, and they convert implicitly and for free.
- A factor of π rounds once through `value_cast`, never implicitly; trig of a
  π-scaled angle reduces it exactly.
- The kind rules are a simplified form of mp-units': a recipe matches factor
  by factor, and other recipes need `kind_cast`.
- num's policies, hooks and algorithms (`on_wrap`, `sum`, `mul<C>`,
  `parse`) work on quantities.
- A number names its unit going in and coming out, as in mp-units
  (`Q{42, si::metre}`, `q.numerical_value_in(si::metre)`), and for unit one
  too: `id<quantity_key<one, …>>{42, one}`.
