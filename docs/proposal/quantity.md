---
title: "A number that knows its range, in std::quantity"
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
type*](https://github.com/PeterNeiss/libq/blob/v0.19.0/docs/proposal/num.md) (*the
number paper*) proposes `std::qty`. This paper asks that `std::quantity` of
[@P3045R10] can hold such a number:

```cpp
std::quantity<si::metre, std::qty<"[0..500]">> length;
```

A unit conversion then scales the range together with the value. It is exact, it
cannot overflow, and it usually costs no instruction but a copy. The library needs no
overflow check for it, at compile time or at run time.

[@P3045R10] is almost there: a representation may already scale itself and return
another type. Four rules around that call still assume that the type of the number
stays the same. We propose to change them for representations that opt in. A [fork of
mp-units](https://github.com/PeterNeiss/mp-units/blob/2aa1aeda3d90f00780775bd1661dfbd01be7457a/LIBQ.md)
has the change, and it works.

This paper proposes no units, no quantity class and no change for any other
representation.

# Revision history {- .unlisted}

R0: first revision.

# Motivation

A unit conversion multiplies by a factor that the source does not show. For an integer
that is a risk, and [@P3045R10] lists an example of its own:

```cpp
quantity cable = 5 * m;
quantity<nm, int> fine = cable;  // compiles, and overflows: 5'000'000'000 is past INT_MAX
```

With `qty`:

<!-- listing: std_overflow -->
```cpp
quantity cable = qty<"[0..100]">{5} * m;
auto     fine  = cable.in(nm);  // 5'000'000'000 nm, still in one byte
```

The units library cannot know better. It sees an `int` and a factor of 10⁹. So it
rejects a conversion only if *every* value but 0 would overflow ([@P3045R10], 19.4.2).

[@P3045R10] discusses the ways out (19.8.2). To delegate the problem to the representation it
calls "perhaps the most appealing approach" (19.8.2.5), with two downsides. There is little experience, so the pitfalls are unknown. And most users will
have plain integers and are not helped.

This paper answers the first. We tried it, and report the pitfalls. The second remains
true: what we propose does not replace the check for plain integers.

**Why the range has to be in the type.** A checked integer such as mp-units' `safe_int` finds the
overflow when it happens. A number that knows its range excludes it. If a trip has at most
500 km, to the metre, then the same trip in metres has at most 500 000, and the compiler can
say so. It can do better still. 12.5 km to the metre and 12 500 m to the metre are *the same
count of metres*. Only the scale differs, and the scale is in the type.

# A tour

The listings are regions of programs that run on the fork. There, `quantity` is that of
mp-units and `qty` an alias of the number type of
[libq](https://github.com/PeterNeiss/libq/tree/v0.19.0).

**A conversion scales the range. A sum of two units is exact.**

<!-- listing: std_rescale -->
```cpp
quantity trip = qty<"[0..500] 1/1000">{12.5} * km;  // 12.5 km, to the metre
quantity walk = qty<"[0..1000]">{800} * m;

auto metres = trip.in(m);   // 12500 m, on [0, 500000]: the same stored count
auto total  = trip + walk;  // 13300 m, on [0, 501000]
auto speed  = total / (qty<"[1..600]">{20} * si::minute);
auto kmh    = speed.in(km / h);  // 39.9 km/h, exactly
bool longer = trip > walk;       // compared exactly
```

**A conversion into a named type exists if every value fits**, or if the type of the number
says what happens to one that does not.

<!-- listing: std_store -->
```cpp
quantity<m, qty<"[0..500000]">>     all  = trip;  // implicit: every trip fits
quantity<m, qty<"[0..1000] clamp">> near = trip;  // 1000 m: the number's type says what happens
// quantity<m, qty<"[0..1000]">> small = trip;    // ill-formed: 12500 m would not fit
```

**A point takes its range along** to another origin.

<!-- listing: std_points -->
```cpp
auto body   = point<deg_C>(qty<"[30..45] 1/10">{36.6_q});  // a clinical thermometer
auto kelvin = body.in(K);                                  // 309.75 K, on [303.15, 318.15]
auto fever  = body + delta<K>(qty<"[0..2] 1/10">{1.5});    // 38.1 °C, on [30, 47]
```

Units, quantity kinds, points and text output are those of [@P3045R10], unchanged.

# What stands in the way

A representation may provide `operator*(T, unit_magnitude)` and return another type
([@P3045R10], 12.4.2). The paper shows a bounded number that does so. With that operator
alone, the tour above does not compile. Four rules assume that the type of the number stays
as it was:

1. **A scalar divides by itself** (12.2). `BaseScalar` asks that `v * s / s` has a common type
   with `T`. A division by a number that may be 0 has no plain result, so a range that holds 0
   is no representation. Most ranges hold 0.
2. **The factor has to fit the type** (19.4.2). A conversion is rejected if its factor is past
   the largest value of the representation. For a number up to 500, km → m has the factor 1000.
   But the limit asked is that of the unscaled type, and the operator returns another one.
3. **A sum has the type of the unscaled numbers** (22.12). The number type of `a + b` and the
   `common_type` of two quantities come from the two representations, before their units are made
   equal. For 0 to 500 km plus 0 to 1000 m that is 0 to 1500, in metres.
4. **The offset of an origin is a value.** From °C to kelvins, 273.15 K is added as an `int`. The
   library knows it at compile time, but the number is not told, and an `int` could be anything.

None of this follows from the model of [@P3045R10].

# Proposal

A representation whose type states its range opts in with a trait. It has one member, an
integer constant as a number of the same family:

```cpp
template<key K>
struct representation_range_traits<qty<K>> {
  template<intmax_t Value>
  static constexpr auto constant = $a qty that is Value, and has no other value$;
};
```

For such a representation, and for no other, the four rules change:

| Rule | Now | For a representation that opts in |
|---|---|---|
| Scalar | `T * T / T` has a common type with `T` | `T * T` is enough |
| Overflow | the factor fits `T` | no check: the scaled type holds every scaled value |
| `+`, `-`, `%`, `<=>`, `common_type` | operands converted to the type of the result | each operand scaled to the common unit, in a type of its own; the number's operator gives the type of the result |
| Origins | the offset is a value of the type it was declared with | the offset is `constant<Value>` |

Two rules follow from that:

- **Conversions.** `quantity<U2, Rep2>` is constructible from `quantity<U1, Rep1>` if `Rep2` is
  constructible from the *scaled* `Rep1`, and implicitly if that conversion is implicit. So the
  number decides what fits, and `implicitly_scalable` needs no specialization.
- **No detour through `int`.** A quantity of `int` converts to one with a range in the same unit
  only. In another unit, nothing says which values the scaled `int` can have.

What an expression gives, for 0 to 500 km to the metre and 0 to 1000 m:

| Expression | Number type |
|---|---|
| `trip.in(m)` | `[0..500000]` |
| `trip.in(m).in(km)` | `[0..500] 1/1000`, as at the start |
| `trip + walk` | `[0..501000]` |
| `trip - walk` | `[-1000..500000]` |
| `trip < walk` | compared exactly |
| `trip / walk` | ill-formed: `walk` may be 0 |

# Design

## Why a trait, and not a deduction

The library could ask whether `v * mag<2>` has another type than `v`. That fails for the type
whose only value is 0, and a type such as mp-units' `uncertain` scales itself without a range.
The trait says what is meant. It is needed anyway, since only the number's author can say how to
make a constant.

## Division

A quotient whose divisor may be 0 is a `std::expected` in the number paper. That is no
representation, so `/` of two quantities is ill-formed there. The user excludes 0 from the range of
the divisor, or divides the numbers. We think that is right. A quantity that may hold an error
instead of a value is another proposal.

## Factors of π

Degrees to radians has an irrational factor, so an exact number has no result. `in(rad)` is
ill-formed. Rounding needs a target, and the library has a place for it, `value_cast` with a
representation. The fork has it: `value_cast<rad, qty<"[0..7] 1/1000 round_half_away">>(angle)`
rounds once, from the exact degrees.

## The library's own functions

`floor<U>`, `ceil<U>` and `round<U>` count in steps of 1 and return the representation they were
given. Neither fits a number whose step is part of its type, and `sin` of a quantity returns the
representation too. So the fork has versions of its own for these numbers: `floor`, `ceil`, `round`
and `abs`, whose result has the range that it needs, and `sin`, `cos`, `tan` and their inverses, which
take the type of the result. 30° gives a sine of exactly 1/2, as the angle is reduced in degrees.

## Ranges on origins

[@P4412R0] puts ranges on the origin of a point. It argues against ranges in the representation: that
sees no unit, so a bound of 360 means something else in radians, and it never sees a change of
origin. With the four changes it sees both. The two still answer different questions. A
latitude's ±90° is a fact about latitudes, whatever the representation. That *this* sensor reads 0 to
60 is a fact about a variable. They work together: in the fork, a point on an origin with a range is
checked exactly, in the unit of that range.

## Alternatives considered

- **A quantity class of our own**, with the unit in the text of the type, `qty<"[0..300] [km/h]">`. We
  built it first, and libq has it. It has one set of rules and one readable type. But the standard
  would have two quantity classes, two catalogs of units, and two answers to every question that
  [@P3045R10] has settled. The fork shows that the first class can do what the second was built for.
- **No change, and a checked integer.** It finds an overflow at run time and does not exclude it.
- **The four changes for every representation that scales itself.** That would change results for types
  such as `uncertain<int>`, which are converted before they are scaled.

# Implementation experience

**The fork** starts from mp-units at commit b29bfd5 of December 2026. The change adds about 340 lines
to nine headers, and the adapter for libq is 100 lines, with 200 more for the functions.

- **Exact.** Each of the 500 001 lengths of `[0..500] 1/1000` km converts to metres and back, and
  143 000 pairs in km and m are added, subtracted, multiplied, divided and compared. All results
  agree with integer arithmetic. So do temperatures in °C, K and °F.
- **No regression.** The tests of mp-units pass, and its documentation samples compile.
- **Not tied to libq.** A second test uses a bounded number of 100 lines, written for it.
- **No cost at run time.** On x86-64 with GCC 16, km to m and °C to K are one `mov`. A sum of km and m
  takes three instructions, as with `int`.
- **Compile time.** Four of the larger tests of mp-units take 0 to 3 % more compiler instructions.

**libq** has quantities of its own, with the unit in the type's text. 44 of its 47 example programs use
them, from a kitchen scale and a PID controller to a flight to the Moon. They are the experience that ranges
on quantities are practical, and that people can write them down.

# Impact on the standard

One trait, and changes to the constraints of [@P3045R10] that only affect a type which specializes it.
Nothing changes for `int` or `double`. The change does not depend on `std::qty`; any number with a range
in its type can opt in.

Wording would be a change to that of [@P3045R10], and will follow if there is interest.

# Relation to other work

| Paper | Relation |
|---|---|
| [@P3045R10] quantities and units | This paper is a request for a change to it. |
| [@P4213R1] minimal SI | The units and kinds of the examples. Nothing changes there. |
| [@P4412R0] range-validated points | Ranges on origins, checked at run time ([above](#ranges-on-origins)). |
| [@P4411R1] non-negative quantities | A property of the kind there. A lower limit of 0 says it for one variable. |
| [@P4185R3] absolute quantities | Not affected. |
| [@P4408R1] implicit conversions | Decides by the widths of integer types whether a conversion is implicit. Here the ranges decide. |

# Open questions

1. **Opt-in or deduction.** Is a trait right, or should any representation whose scaling changes its type
   get these rules?
2. **The name and place of the trait.** It could be part of `representation_values`.
3. **The library's functions.** The fork overloads `floor<U>`, `sin` and their relatives for its number. Should
   the library's own ask the representation instead, so that one version serves all?
4. **Factors of π.** Should `value_cast` with a representation round once into it, as the fork does?

# Proposed polls

1. `std::quantity` should be able to hold a number whose range is part of its type, so that a unit
   conversion scales the range and cannot overflow.
2. The rules of [@P3045R10] should follow the type of the scaled number for a representation that opts in.
3. SG6 encourages more work on this paper, together with the authors of [@P3045R10].

# Acknowledgements

This work stands on mp-units and on [@P3045R10] by Mateusz Pusz, Dominik Berner, Johel Ernesto Guerrero
Peña, Chip Hogg, Nicolas Holthaus, Roth Michaels and Vincent Reverdy. The fork, the library and the drafts
of these papers were developed with the help of Claude Code.
