---
title: "Quantities on qty: a unit in the type of a number that knows its range"
document: DxxxxR0
date: today
audience:
  - SG6 (Numerics)
  - LEWG Incubator
author:
  - name: Peter Neiss
    email: <https://github.com/PeterNeiss>
toc: true
toc-depth: 2
---

<!-- Draft. The text was written with the help of a generative AI tool. Before it is submitted, the author rewrites it
     in his own words and checks every claim (N5049, item 2; P3702). It contains no proposed wording. -->

# Abstract

[*qty: a number whose range and step are part of its
type*](https://github.com/PeterNeiss/libq/blob/v0.16.0/docs/proposal/num.md) (*the
number paper*) proposes `std::qty`. This paper adds a unit to the same template:

```cpp
std::qty<"[0..300] [km/h] clamp"> speed;             // a quantity
std::qty<"[30..45] 1/10 [deg_C] @ice_point"> body;   // a point on a scale
```

The model of dimensions, units, quantity kinds and points is that of mp-units and
[@P3045R10]. New is that the number has a range and a step. A conversion to another
unit then scales the range together with the unit. It is exact, cannot overflow, and
needs no multiplication at run time. A sum of metres and kilometres cannot overflow
either.

The paper has two purposes. It shows what quantities look like if the number knows its
range. And it asks what `std::quantity` of [@P3045R10] would need to give such a number
as a representation the same properties. We tried that with mp-units. Four rules stood in
the way, and with those changed it works ([below](#as-a-representation-of-stdquantity)).

The [implementation](https://github.com/PeterNeiss/libq/tree/v0.16.0) is libq.

# Revision history {- .unlisted}

R0: first revision.

# Motivation

A units library that stores an `int` has to multiply it to convert kilometres to
millimetres, and the product may overflow. No library can rule that out for a type
whose range it does not know. The overflow chapter of [@P3045R10] collects the partial
answers: a limit on the conversion factor, functions that test a value first, or a
checked representation such as `safe_int`, which detects the overflow at run time.

The missing fact is the range. If the type says that a trip has at most 500 km, to the
metre, then the same trip in metres has at most 500 000, and the compiler knows that.
It can do better still. 12.5 km to the metre and 12 500 m to the metre are *the same
count of metres*. Only the scale differs, and the scale is in the type. So a number that
knows its grid needs no multiplication, and what does not run cannot overflow.

# A tour

The listings are regions of programs that the implementation compiles and runs as
tests. There, `qty` is an alias of the library's own name, `q::id`.

**A conversion scales the grid. A sum of two units is exact.**

<!-- listing: rescale -->
```cpp
constexpr auto km = si::kilo(si::metre);
qty<"[0..500] 1/1000 [km]"> trip{12.5, km};  // 12.5 km, to the metre
auto m = trip.in(si::metre);                 // 12500 m: the same raw, grid × 1000
static_assert(grid_of<decltype(m)::rep> == grid{0, 500'000});

auto total = trip + 800_q * si::metre;  // 13300 m: the sum runs in metres
auto speed = total / qty<"[1..600] [min]">{20, si::minute};
auto kmh   = speed.in(km / si::hour);                                      // 39.9 km/h, exactly
qty<"[0..1000] round_half_away|clamp"> laps = trip / (400_q * si::metre);  // 31: km / m is a number
static_assert(!addable<decltype(trip), decltype(1_q * si::second)>);       // another dimension
```

**A range follows its unit and its origin.**

<!-- listing: bounds -->
```cpp
using body = qty<"[30..45] 1/10 [deg_C] @ice_point">;  // a clinical thermometer
body t{36.6_q, si::degree_Celsius};

auto k = t.point_in(si::kelvin);                        // 309.75 K: the range moved with the origin
static_assert(lower_of<decltype(k)>.quantity_from_zero() == 303.15_q * si::kelvin);
auto f = t.point_in(international::degree_Fahrenheit);  // 97.88 ℉, on [86, 113]

using bearing = qty<"[0..360) [deg] wrap">;
bearing b{350, si::degree};
b += 20_q * si::degree;                                                      // 10°
auto rad = value_cast<si::radian, qty<"[0..7] 1/1000 round_half_away">>(b);  // 0.175 rad
```

**Points and differences are different types.**

<!-- listing: points -->
```cpp
auto room = point<si::degree_Celsius>(qty<"[-50..50] 1/10">{20});
auto k    = room.point_in(si::kelvin);                        // 293.15 K, exactly
auto f    = room.point_in(international::degree_Fahrenheit);  // 68 ℉, exactly
auto warm = room + 5_q * si::kelvin;                          // 25 ℃: a point plus a difference
auto rise = warm - room;                                      // 5 ℃, a quantity: a difference
static_assert(!addable<decltype(room), decltype(room)>);      // points do not add
```

**Two quantities of one dimension can be of different kinds.**

<!-- listing: kinds -->
```cpp
qty<"[0..1000] [Hz]">     f{50, si::hertz};
qty<"[0..1000] [Bq]"> a{50, si::becquerel};
static_assert(!addable<decltype(f), decltype(a)>);  // both 1/s, but not one kind

qty<"[1..10] [m]{width}">  w{3, isq::width[si::metre]};
qty<"[1..10] [m]{height}"> h{4, isq::height[si::metre]};
qty<"[1..100] [m^2]{area}"> area = w * h;  // width · height
auto around = w + h;                       // 7 m, a length: the common kind
auto tall   = kind_cast<isq::height>(w);   // a width read as a height, explicitly
```

**A unit, a kind or a dimension of your own is one declaration.**

<!-- listing: own -->
```cpp
namespace q::units  // units of your own live here, where a quantity's text reads them
{
  inline constexpr auto euro = base_unit<"EUR", "currency">;
  inline constexpr auto cent = unit<"ct", 0.01_q * euro>;
}

using price = qty<"[0..100] 1/100 [EUR/kg]">;
using mass  = qty<"[0..10] 1/1000 [kg]">;

constexpr auto cost  = price{3.49_q, euro / si::kilogram} * mass{1.25_q, si::kilogram};
constexpr auto cents = cost.in(cent);
static_assert(cost == 4.3625_q * euro && cents.numerical_value_in(cent) == 436.25_q);  // exactly
static_assert(!addable<decltype(cost), mass>);  // money never adds to a mass
```

# Design

## The key names the unit

A key has three more parts, after the step:

| Text | Means |
|---|---|
| `[km/h]`, `[kg*m^2/s^2]` | the unit, by symbols and powers |
| `{height}` | the quantity kind, if it is not the unit's own |
| `@ice_point` | the origin: the type is a point; without it, a quantity |

The canonical text is ASCII. Generic code uses values instead:
`qty<quantity_key<si::metre, Rep>>` is a quantity with the number type `Rep`, and
`point_key<R, O, Rep>` a point.

One template for numbers, quantities and points means one set of rules. The policy,
the stores, `try_make`, the hooks, `mul<Out>`, `numeric_limits` and `hash` of the
number paper work on quantities as they are. The limits of a quantity type are
quantities.

## A conversion is a change of type

`q.in(u)` multiplies the interval and the notch by the conversion factor, an exact
rational. The count of notches stays the same. So a conversion

- is exact, also between feet and metres (× 0.3048);
- has no failure to report;
- multiplies nothing at run time. In the usual case it is a copy.

A conversion into a named type is that, followed by a store under the type's policy.
If the types prove the store, the conversion is implicit.

## The unit belongs to the range

[@P4412R0] argues against ranges in the representation of a quantity point. The
representation does not see the unit, so a bound of 360 means something else in radians.
It can be taught to scale its bounds, but it never sees a change of origin.

That is right for a number that is wrapped by a quantity. It does not hold where one type
has all of it. The key above says 30 to 45 *in degrees Celsius from the ice point*. In
kelvin the type says 303.15 to 318.15, computed by the same rule that converts the value:
the exact distance of the two origins is added to both ends.

The two designs still answer different questions. In [@P4412R0] a range belongs to an
origin, once for all points that count from it, whatever their representation. Here it
belongs to a type, and each result has a range of its own. A latitude's ±90° is a fact
about latitudes; that *this* sensor reads 0 to 60 is a fact about a variable.

## As a representation of `std::quantity`

The design above is one class. The other way is `std::quantity<si::metre, qty<"[0..500]">>`.
[@P3045R10] is prepared for it: a representation may provide `operator*(T, unit_magnitude)`
and return *another type*, with scaled bounds, and the paper shows a bounded number that
does so.

We tried it with mp-units (commit b29bfd5 of December 2026, GCC 16) and the
implementation's number, with the scaling operator written as the paper describes. The
operator gives the exact type: `[1..500] 1/1000` in kilometres becomes `[1000..500000]` in
metres. But four rules of the library assume that the type of the number stays as it was:

1. **A scalar divides by itself.** The concept asks that `v * s / s` has a common type with
   `T`. Here a division by a number that may be 0 gives a `std::expected`, so a range that
   holds 0 is no representation.
2. **The factor has to fit the type.** A conversion whose factor is past the
   representation's limits is rejected. For a number up to 500, km → m has the factor 1000. But
   the limits asked are those of the unscaled type, and the operator returns another one.
3. **A sum has the type of the unscaled numbers.** The number type of `a + b` is computed from
   the two representations before their units are made equal. For 1 to 500 km plus 1 to 1000 m
   it finds 1 + 1 to 500 + 1000, and calls that metres.
4. **The offset of an origin is an `int`.** From °C to kelvins, 273.15 K is added as a value
   that could be any `int`. The library knows it at compile time, but the number is not told.

None of this follows from the model. A
[fork of mp-units](https://github.com/PeterNeiss/mp-units/blob/b4b0cd920446b41933081b9852da6ff915a847cc/LIBQ.md)
changes the four rules, for a representation that opts in with a trait. The trait has one
member, which gives an integer constant as a number of the same family. For such a type the
concept asks for a product only, the overflow guard is left to the type, each operand is
scaled in a type of its own before the operator runs, and the offset arrives as a constant.
With `quantity` of the fork:

```cpp
quantity trip = qty<"[0..500] 1/1000">{12.5} * km;
quantity walk = qty<"[0..1000]">{800} * m;

trip.in(m)    // 12500 m, in [0..500000]
trip + walk   // 13300 m, in [0..501000]
quantity<m, qty<"[0..1000]">> q = trip;   // does not compile: it might not fit
```

A point takes its range along: a body temperature of 30 to 45 °C is 303.15 to 318.15 K. The
results are exact, compared with integer arithmetic for each of the 500 001 lengths and for
143 000 pairs of a length in kilometres and one in metres. The conversion from kilometres to
metres compiles to one `mov`, as in the design above. All tests of mp-units still pass.

So most of this paper's motivation can be met without a second class. What remains different:

- A value that might not fit is refused by the number's rules, and a unit that does not match
  by the library's. A reader has to know both.
- The library's own `floor`, `round` and `abs` return the type they were given. In the fork
  they do not take such a number.
- A factor of π has no exact result. [Here](#sums-run-in-the-common-unit) `value_cast` rounds
  into a type that the caller names. The fork does not have that conversion.
- The limits of an origin and the range of the number exist side by side.

## Sums run in the common unit

`a + b`, `a - b`, `a % b` and the comparisons convert both sides to the unit whose
magnitude is the gcd of the two, which is exact, and then compute as numbers. 12.5 km +
800 m is 13 300 m. `*` and `/` multiply units, kinds and numbers. A quotient of
dimension one, km over m, converts to a number.

A conversion with a factor of π has no exact result, so `in` does not offer it.
`value_cast<si::radian, Out>(q)` rounds once into a type that the caller names. The
trigonometric functions of the math paper take degrees and turns directly.

## Kinds, points and origins

These follow [@P3045R10]. A height is a length; a length becomes a height only through
`kind_cast`. A frequency and an activity are both 1/s and never add. A point counts from
an origin, a difference of two points is a quantity, and two points do not add. An
origin lies at an exact distance from another, or is absolute.

The rules for kinds are simpler here than in [@P3045R10]. A product of kinds converts to
a named kind if its recipe matches factor by factor; anything else needs `kind_cast`.

[@P4185R3] adds a third abstraction, the absolute quantity, for amounts such as a mass
that count from a natural zero. The implementation has no such thing: a mass on
`[0..100]` cannot be negative, and that has been enough. [@P4411R1] marks
quantities that cannot be negative; here the lower limit says it. Whether a range
replaces these two ideas or only overlaps with them is worth discussing.

## No bare numbers

`42 * si::metre` is ill-formed because `42` has no range, and `42_q * si::metre` is a
quantity. A plain number enters with its unit, `T{42, si::metre}`, and leaves with it,
`q.numerical_value_in(si::metre)`. A number without a unit does not become a quantity,
and a quantity does not become a number, except in dimension one.

## Units are values

A dimension, a unit, a kind and an origin are structural values, combined by
`consteval` functions. A name such as `si::metre` is an empty object whose type holds
the value. m·s and s·m are the same unit, and no list of types has to be sorted. A
definition is known by its content, so the same declaration in two places is one unit.

## How a text finds a unit

The text `[EUR/kg]` has to find `euro`. The implementation reads the members of one
namespace, where the catalog and the units of a program live, with static reflection
[@P2996R13]. This has three consequences:

- A program declares its units in that namespace. For the standard library this needs
  a permission, as a program may not add declarations to `namespace std`, or a
  namespace of another name.
- A unit has to be declared before the first text that names it.
- Two units with one symbol leave it unread within a translation unit. In two
  translation units they make the program ill-formed, no diagnostic required.

`quantity_key<R, Rep>` names the unit as a value and needs no lookup, so a design
without it would still be complete.

# Proposed interface

This is the shape, not wording. `qty`, `key`, `num_like` and the flags are the number
paper's.

```cpp
namespace std::units {
  // values
  struct dimension;                                    // base dimensions to integer powers
  struct unit_value;                                   // named units to integer powers, prefixes, and an exact
                                                       // magnitude: a rational times a power of π
  struct reference;                                    // a unit and a kind
  template<$unit$ U>   struct unit_t;                  // the types of si::metre,
  template<$kind$ K>   struct kind_t;                  // isq::height
  template<$origin$ O> struct origin_t;                // and si::absolute_zero

  // definitions
  template<$symbol$ Text, auto Definition, unit_options = {}>
    constexpr auto unit;                               // by the quantity it equals, a unit, or a kind
  template<$symbol$ Text, $symbol$ Dimension, unit_options = {}>
    constexpr auto base_unit;                          // a new dimension, its kind and its unit
  template<$symbol$ Name, auto Parent, kind_options = {}> constexpr auto kind;
  template<$symbol$ Name> constexpr dimension base_dimension;
  template<$symbol$ Name, auto Where> constexpr auto origin;
  constexpr auto pi;                                   // the number π as a unit
  constexpr auto one;
  // u * v, u / v; square(u), cubic(u); prefixes: si::kilo(u); a kind and a unit: isq::height[si::metre]

  // keys from values
  template<reference R, num_like Rep> constexpr key quantity_key;
  template<reference R, $origin$ O, num_like Rep> constexpr key point_key;
}

namespace std {
  template<key K> requires $has-unit$<K>
  class qty<K> {                                       // a quantity
  public:
    using rep = $see below$;                           // the number, a qty without a unit
    static constexpr units::reference reference;
    static constexpr auto kind;

    template<class V, class U, class... Flags> constexpr qty(V v, U unit, Flags...);  // v in that unit
    template<quantity_like Q> constexpr explicit($see below$) qty(const Q& q);        // converted exactly, stored
    template<quantity_like Q, class Flags> constexpr qty(const Q& q, Flags);
    template<class V, class U, class... Flags>
      static constexpr expected<qty, qty_error> try_make(const V& v, U unit, Flags...);

    template<class U> constexpr auto in(U unit) const;                  // the same value, on a scaled grid
    template<class U> constexpr auto numerical_value_in(U unit) const;  // a qty without a unit
    // with, on_error, on_clamp, on_wrap, ++, --, +=, -=, *=, /=, %=, step, from_step: as in the number paper
  };

  template<key K> requires $has-origin$<K>
  class qty<K> {                                       // a point
  public:
    using quantity_type = $see below$;
    static constexpr auto origin;

    template<class V, class U, class... Flags> constexpr qty(V v, U unit, Flags...);
    template<point_like P, class... Flags> constexpr explicit($see below$) qty(const P& p, Flags...);
    template<class U> constexpr auto point_in(U unit) const;            // from that unit's own origin
    template<class O> constexpr auto point_for(O origin) const;         // the same point, another origin
    template<class O> constexpr auto quantity_from(O origin) const;
    constexpr auto quantity_from_origin() const;
    constexpr auto quantity_from_zero() const;                          // from the absolute origin
  };

  template<class T> concept quantity_like = $see below$;
  template<class T> concept point_like = $see below$;

  // quantity ± quantity, %, ==, <=>: in the common unit; quantity * and / quantity or number; number * unit
  // point ± quantity: a point; point − point: a quantity
  template<auto Unit, num_like V> constexpr auto point(const V&);       // from the unit's origin
  template<auto Unit, num_like V> constexpr auto delta(const V&);       // a difference
  template<auto Kind, quantity_like Q> constexpr auto kind_cast(const Q&);
  template<class T, class X, class... Flags> constexpr auto value_cast(const X&, Flags...);
  template<auto Unit, num_like Rep, class X, class... Flags> constexpr auto value_cast(const X&, Flags...);
  // div, mod, divmod, mul<Out>, div<Out>, exact_cast, conversion_overflows, conversion_rounds: as for numbers
}
```

| Expression | Result | Notes |
|---|---|---|
| `q.in(u)` | interval and notch times the factor from `q`'s unit to `u` | ill-formed for another dimension, or a factor with π |
| `T{q}` | `q` in `T`'s unit, stored under `T`'s policy | `q`'s kind converts to `T`'s; implicit if the number is |
| `a + b`, `a <=> b` | in the common unit; the kind is the nearest common ancestor | ill-formed for unrelated kinds |
| `a * b`, `a / b` | units, kinds and numbers | `expected` iff `b`'s grid holds 0; dimension one converts to a number |
| `p.point_in(u)`, `p.point_for(o)` | grid scaled, then shifted by the exact distance of the origins | ill-formed for unrelated origins |
| `value_cast<U, Out>(q)` | `q` in unit `U`, stored into `Out` | the only conversion with a factor of π; rounds once |

# Implementation experience

libq implements all of this, with about 85 kinds of the ISQ, the SI with its prefixes,
international units, and the physical constants (the SI's of 2019, and CODATA 2022). 43 of its 46
example programs use quantities, from a kitchen scale and a PID controller to a flight
to the Moon, and money in currencies of one's own.

- **Speed.** A unit conversion compiles to one `mov`, and a sum in one unit to the
  integer sum.
- **Compile time.** The catalog adds about 0.5 s to a translation unit, and each
  expression on a new grid about 20 ms more than one of numbers.
- **Diagnostics.** An operation that makes no sense is a deleted overload with a
  message, so a `requires` expression answers false and a call names the reason.

The implementation also has levels (dB, dBm, octaves), geometric algebra on quantities
in place of vector and tensor characters, and text input and output. None of it is
proposed here.

In the implementation the names of `std::units` above are members of namespace `q`, a
program's units go into `q::units`, and the class is `q::id`.

# Impact on the standard

An addition on top of the number paper: a second header, whose size is mostly the
catalog. Wording will follow if there is interest in the direction, and not before the
relation to [@P3045R10] is clear.

# Relation to other work

| Paper | Relation |
|---|---|
| [@P3045R10] quantities and units | The model of this paper. A representation of any type there, a number with a range here. |
| [@P4213R1] minimal SI | The units, prefixes and kinds of the SI for [@P3045R10]. A catalog here should have the same names. |
| [@P4412R0] range-validated points | Ranges on origins, checked at run time ([above](#the-unit-belongs-to-the-range)). |
| [@P4411R1] non-negative quantities | A property of the kind there; a lower limit here. |
| [@P4185R3] absolute quantities | An abstraction between point and difference, which this design does not have. |
| [@P4408R1] implicit conversions | Decides by the widths of integer types whether a conversion is implicit. Here the ranges decide. |

**mp-units** (Mateusz Pusz) is the source of the model. **Au** (Aurora Innovation)
rejects an integer conversion that would overflow for small values: without a range, that
is the best a library can do. **Boost.Units** and **nholthaus/units** are earlier
libraries over a generic representation.

# Open questions

1. **One quantities library or two?** Either `std::quantity` takes a number with a range as
   a representation, with the [four changes](#as-a-representation-of-stdquantity), or a
   number with a range has units of its own, as here. The first keeps one library for all
   numbers, and the fork shows that it works. The second has one set of rules and one readable
   type. We would like the first to be examined seriously before the second is pursued.
2. **Ranges.** Do ranges belong to the type of a value, to an origin as in
   [@P4412R0], or to both?
3. **Lookup.** Is it acceptable that a type's text reads the members of a namespace? If
   it is not, `quantity_key<si::metre, Rep>` remains.
4. **Factors of π.** Should the conversion from degrees to radians be here or in the
   math paper, whose machinery it needs?

# Proposed polls

1. A quantities library should be able to use a number whose range is part of its type,
   so that a unit conversion scales the range and cannot overflow.
2. `std::quantity` should not reject such a number as a representation (open question 1).
3. SG6 encourages more work on this paper.

# Acknowledgements

The design is built on mp-units and on [@P3045R10] by Mateusz Pusz, Dominik Berner, Johel
Ernesto Guerrero Peña, Chip Hogg, Nicolas Holthaus, Roth Michaels and Vincent Reverdy.
The library and the drafts of these papers were developed with the help of Claude Code.
