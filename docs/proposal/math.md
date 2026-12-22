---
title: "Correctly rounded math for nums and quantities"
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

# Abstract

We propose the functions of `<cmath>` for `num`, the bounded number with an
exact rational step proposed in [*Nums: numbers whose range and step size
are part of the
type*](https://github.com/PeterNeiss/libq/blob/v0.10.0/docs/proposal/inside.md)
(*the number paper* below), and for the quantities of [*Quantities on
nums*](https://github.com/PeterNeiss/libq/blob/v0.10.0/docs/proposal/quantity.md)
(*the quantity paper*).

Each function returns the *correctly rounded* point of its output grid: the
point that the output's rounding mode selects from the true value. The output
grid is part of the type, so the precision is too, with no ceiling. The result
does not depend on how it was computed, so it is the same at compile time and at
run time, on every platform, with or without an FPU. `sin(x)` deduces its
output grid from the input; `sin<Out>(x)` names it. On a quantity the unit
follows the function: `sqrt` of an area is a length, and an angle in degrees is
reduced exactly, so `cos` of 120° is exactly −1/2.

This paper depends on the number paper; its section on quantities depends on
the quantity paper. The reference implementation is
[libq v0.10.0](https://github.com/PeterNeiss/libq/tree/v0.10.0).

# Revision history {- .unlisted}

R0: first revision.

# Motivation

`std::sin` on a `double` is not required to be correctly rounded. Its result
can differ between library implementations, between library versions, and
between compile time and run time: since C++26 most of `<cmath>` is
`constexpr` ([@P0533R9], [@P1383R2]), and a compiler may fold a constant call
with a different algorithm than the run-time library uses. A program that must
give the same answer everywhere (a lockstep simulation, a replay, a test
expectation, a certification) cannot rely on it.

The precision is the `double`'s, whatever the program needs. A fixed-point
program that wants `sin` on a grid of 1/16384 computes it in `double` and
rounds again: two roundings, and near a midpoint between two grid points the
second one can pick the wrong one. A program without an FPU, or one that needs
more than 53 bits, has no standard function at all.

A `num` carries the precision a program needs in its type: the output's
notch. So the function can round once, directly onto that grid, and the
contract can be the one that leaves no freedom: the correctly rounded point.
C23 reserves the `cr_` names for correctly rounded functions on the binary
formats [@WG14N3220]; this paper asks the same of every grid.

::: cmptable
### Today
```cpp
// a Q1.14 sine table entry: two roundings, and the
// result depends on the C library and on the compiler
std::int16_t wave(std::int16_t a) {
  return static_cast<std::int16_t>(
      std::lround(std::sin(a / 16384.0) * 16384));
}
```

### With `num`
```cpp
using angle = num<{{-2, 2}, per<(1 << 14)>}, round_half_away>;
auto wave(angle a) {
  return math::sin(a);  // the nearest 1/16384 to sin a: one rounding,
}                       // the same at compile time and everywhere
```
:::

# A tour

The listings use the reference implementation's namespace `q`, which
holds the number and the quantities, and `q::math`. Each one is a region
of a program that compiles and checks its own results.

**A function rounds once, onto the grid it returns.**

<!-- listing: math -->
```cpp
using angle = id<"[-8..8] 1/16384 round_half_away">;
auto s = math::sin(angle{1});                    // 0.84149169921875, the nearest 1/16384
static_assert(grid_of<decltype(s)> == grid{{-1, 1}, per<(1 << 14)>});
auto c = math::cos<per<(1 << 8)>>(angle{1});     // 0.5390625: a coarser notch, named

using level = id<"[0..4] 1/256 round_half_away">;
auto r = math::sqrt(level{2.25});                // 1.5, on [0, 2]
// math::sqrt(id<"[-4..4] 1/256 round_half_away">{2.25}) does not compile:
// the grid reaches below 0, so take abs(x) or store x into a non-negative grid first
```

**The output's rounding mode picks the point; exact values are exact; compile
time and run time agree.**

<!-- listing: math_rounding -->
```cpp
using x_t  = id<"[1..16] 1/64 round_half_away">;
using down = id<"[0..16] 1/1024 round_floor">;
using up   = id<"[0..16] 1/1024 round_ceil">;

auto lo = math::sqrt<down>(x_t{2});         // 1.4140625    = 1448/1024 ≤ √2
auto hi = math::sqrt<up>(x_t{2});           // 1.4150390625 = 1449/1024 ≥ √2
static_assert(math::sqrt<down>(x_t{2.25}) == math::sqrt<up>(x_t{2.25})); // 1.5 exactly
static_assert(math::log2<down>(x_t{8}) == 3 && math::log2<up>(x_t{8}) == 3);

using plain = id<"[1..16] 1/64">;                   // no rounding in the type
auto e = math::exp(plain{1.5}, round_floor);        // the mode named on the call
constexpr auto at_compile_time = math::exp(x_t{1.5});
auto           at_run_time     = math::exp(x_t{1.5});
// at_compile_time == at_run_time, on every platform, with or without an FPU
```

**On a quantity the unit follows the function, and π is reduced exactly.**

<!-- listing: math_quantity -->
```cpp
using down = id<"[-1..1] 1/16384 round_floor">;
auto h = math::cos<down>(120_q * si::degree); // exactly -1/2, even rounding down

using area_t = id<"[0..100] 1/1024 [m^2] round_half_away">;
auto side = math::sqrt(area_t{2, square(si::metre)}); // 1.4140625 m: the unit's root
static_assert(std::is_same_v<decltype(side)::rep, id<"[0..10] 1/1024 round_half_away">>);

using rad_t = id<"[0..7] 1/1'000'000 round_half_away">;
auto right = value_cast<si::radian, rad_t>(90_q * si::degree); // 1.570796 rad: π/2, rounded once
```

# Design

## The contract

A function's result is a point of its output grid, and it is the *correctly
rounded* point: the one the output's rounding mode selects from the true
value. `round_half_away` takes the nearest point (a tie away from zero),
`round_floor` the one at or below, and so on, as for any store in the number
paper. Because the output grid is part of the type, so is the precision. A
coarse output is cheap, a fine one costs more, and there is no ceiling: an
output notch of 2⁻¹⁰⁰ gets a correctly rounded result too.

The result does not depend on how it was computed. It is the same at compile
time and at run time, on every platform, and with or without an FPU, so a
constant expression and a run-time call agree by specification.

## One call shape, the output deduced

`fn(x)` deduces the output: the input's notch and policy, and the function's
range over the input's interval, computed at compile time and rounded
outward. A few ranges are fixed instead: `sin` and `cos` give [−1, 1] and
`atan2` [−π, π]; `tan` takes its range over the input's branch. `hypot` takes
the gcd of both notches, `pow` the base's notch, and `floor` & co. notch 1.

The template arguments name only what the caller chooses, and the rest stays
deduced. `fn<per<K>>(x)` computes the same range on the notch 1/K;
`fn<round_floor>(x)` rounds by the mode named on the call, so the input's
type need not carry a rounding policy (which would change every store into
it); a notch and policy flags combine in any order (`fn<per<K>, round_floor,
clamp>(x)`). `fn<Out>(x)` names the output itself, and `fn<Out, In>(x)` the
input type too. On a quantity, `fn<L>(q)` names only the result's number, the
unit following the function.

## Rounding needs permission

A transcendental result is never on a grid by accident, so it rounds once:
by the call's (`fn<round_floor>(x)`); by `Out`'s mode, which a named `Out`
must permit, as a store that rounds must in the number paper; or else by the
input type's mode, else to nearest, which the deduced output carries. A result
past `Out`'s interval goes through `Out`'s policy: `clamp` saturates, `wrap`
folds the true value, and a checked `Out` makes the result an `expected`.

## Errors follow the number paper

A domain limit that the input's *type* violates is ill-formed: `log` of a grid
that reaches 0, `asin` of a grid past ±1, `sqrt` of a grid that reaches below
0, `tan` of an interval that holds a pole, `pow` of a base grid below 0. The
one failure that depends on the *value* is `pow`'s pole, 0 to a negative
power: `pow` returns `std::expected<Out, error>` with `division_by_zero` only
when the base grid holds 0 and the exponent grid a negative, as a division by
a grid that holds 0 does. Every other function returns a plain `num`, and a
result past a named `Out` is a store into `Out`, as the number paper's are.

## The grid operations are exact

`abs`, `sign`, `copysign`, `floor`, `ceil`, `round`, `trunc`, `fmod` and
`pown<E>` need no rounding. Their outputs are deduced exactly (`abs` of
`[−3, 5]` is `[0, 5]`, of `[2, 5]` is `[2, 5]`; an even power is never below 0), they need no rounding mode, and `fmod` is
`std::expected` only when the divisor's grid holds 0, as `%` is.

## Exact cases are exact

`exp(0)`, `log(1)`, `sqrt(9/4)`, `log2(2^k)` and a power with an integer
exponent land on the grid point itself under every rounding mode, as do the
rational values of `sin` and `cos` (0, ±1/2, ±1) of an angle in degrees or
turns.

## On quantities the unit follows the function

- `sqrt` and `cbrt` take the unit's root: of an area, a length.
- `abs`, `floor`, `ceil`, `round` and `trunc` keep the unit.
- `sin`, `cos` and `tan` take an angle in radians and return a number;
  `sin` and `cos` also take an angle in a unit with a factor of π (degrees,
  turns), which they reduce exactly by quarter turns, so only a remainder of
  at most π/4 is approximated. Such an angle's notch says nothing about the
  result's, so the call names one (`sin<per<K>>(q)`) or the output.
- `asin`, `acos` and `atan` of a number, and `atan2` of two quantities of one
  dimension, return radians; `hypot` returns the common unit.
- `exp`, `log`, `pow` and the hyperbolic functions take a dimensionless
  quantity, such as the decibel's 10^(L / 20 dB).
- `value_cast<si::radian, Out>(q)` converts across a factor of π, rounded once
  onto `Out`. The quantity paper leaves such a conversion ill-formed until this
  rounding is named.

## Recommended practice, and termination

How a result is found is recommended practice, not specification. The
reference implementation evaluates in fixed point with an error bound and
doubles the precision while the interval straddles a rounding boundary (Ziv's
strategy). It reads a precomputed table for small inputs and uses
floating-point kernels with proved bounds where an FPU is present, behind an
integer path that always applies and gives the same results.

The requirement is met wherever that loop ends, and it ends for every input:
a rounding boundary is rational, the rational results are exactly the exact
cases above (Lindemann–Weierstrass, Niven's theorem and the rational root
theorem leave no others), and every other result is irrational. How many
doublings an input needs is not known in advance for an arbitrary grid (the
table-maker's dilemma), so the reference implementation stops at four times
its start precision, plus one deeper step for functions that approach a grid
point, such as tanh x → 1. A result still undecided there, within about 2^−4W
of a boundary, is stored as the nearest point: the same in every build, but not
proven correct. A tool certifies a type pair by exhaustion instead, computing
every input and requiring that none is undecided ([Implementation
experience](#implementation-experience)).

## Alternatives considered

- **A faithful result.** Allowing either neighbour of the true value would let
  an implementation stop earlier, but results would again differ between
  platforms and between compile time and run time, which is the problem this
  paper sets out to solve.
- **Compute in `double`, then store.** The result is rounded twice, its
  precision stops at 53 bits, and it needs an FPU and a correctly rounded
  `double` function underneath.
- **Correctly rounded functions on the binary formats only** (the C23 `cr_`
  names, [@P3864R1]). They fix the result for `float` and `double`. A grid
  type would still round a second time onto its notch.
- **Overloads of `std::sin`.** Overloading on `num` works for the deduced
  form, but `sin<Out>(x)` and `sin<per<K>>(x)` need template arguments that
  `std::sin` does not have; a namespace keeps the forms together (open
  question 1).

# Proposed interface

Each declaration `fn(args)` below stands for two templates:

```cpp
template<auto... Spec, class... In> constexpr auto fn(const In&... args);  // the output deduced
template<class Out, class... D> constexpr auto fn(const D&... args);       // onto Out
```

A `Spec` is a notch (`per<K>`, or any rational) or policy flags, in any
order, at most one notch. The second form returns `Out`, or `expected<Out,
error>` where the result can miss `Out`: where the deduced form returns an
`expected`, and where a checked `Out`'s range does not hold the function's
range over the input's grid. Except for the grid operations, `Out` must be a
`num` whose policy permits rounding (a rounding mode, or `unsafe`), or a
continuous grid.
`pow_base` and `pown` take their compile-time argument first:
`pow_base<10, per<(1 << 10)>>(x)`, `pown<3, Out>(x)`.

```cpp
namespace std::math {
  template<auto K>                                            // [-1, 1] at resolution 1/K; K an integer
    using unit_amplitude = num<{{-1, 1}, per<K>}, round_half_away>;

  // grid operations: exact
  template<class In> constexpr auto abs(In x);               // [0, max|x|]
  template<class In> constexpr auto sign(In x);              // -1, 0, 1
  template<class M, class S> constexpr auto copysign(M mag, S sgn);
  template<class In> constexpr auto floor(In x);             // also ceil, round, trunc: notch 1
  template<class X, class Y> constexpr auto fmod(X x, Y y);  // expected iff y's grid holds 0
  template<int64_t E, class In> constexpr auto pown(In x);  // E >= 0: widened at every multiply; even E >= 0

  // counting and number theory: exact, on integer grids
  template<class N> constexpr auto factorial(N n);                       // [lo!, hi!]
  template<class N, class K> constexpr auto binomial(N n, K k);          // 0 for k > n
  template<class N, class K> constexpr auto falling_factorial(N n, K k); // n!/(n-k)!, 0 for k > n
  template<class N, class K> constexpr auto rising_factorial(N n, K k);  // n(n+1)...(n+k-1)
  template<class... Ks> constexpr auto multinomial(Ks... ks);            // (sum k)! / prod k!
  template<class A, class B> constexpr auto gcd(A a, B b);              // as std::gcd
  template<class A, class B> constexpr auto lcm(A a, B b);              // as std::lcm

  // roots
  template<class In> constexpr auto sqrt(In x);              // ill-formed if x's grid holds a negative
  template<class In> constexpr auto cbrt(In x);
  template<class X, class Y> constexpr auto hypot(X x, Y y);

  // trigonometric, in radians
  template<class In> constexpr auto sin(In x);               // also cos: [-1, 1]
  template<class In> constexpr auto tan(In x);               // ill-formed if x's interval holds a pole
  template<class In> constexpr auto asin(In x);              // also acos; x's grid within [-1, 1]
  template<class In> constexpr auto atan(In x);
  template<class Y, class X> constexpr auto atan2(Y y, X x); // [-pi, pi]; atan2(0, 0) == 0

  // hyperbolic
  template<class In> constexpr auto sinh(In x);              // also cosh, tanh, asinh
  template<class In> constexpr auto acosh(In x);             // x's grid within [1, inf)
  template<class In> constexpr auto atanh(In x);             // x's grid within (-1, 1)

  // exponential and logarithmic
  template<class In> constexpr auto exp(In x);               // also exp2
  template<class In> constexpr auto log(In x);               // also log2, log10; x's grid > 0
  template<auto B, class In> constexpr auto pow_base(In x);   // B^x; B an integer >= 2
  template<class B, class E> constexpr auto pow(B base, E e);  // deduced: base's grid > 0
}

// std::math's functions also take quantities, the unit following the function:
//   q's unit:              abs, floor, ceil, round, trunc
//   the unit's root:       sqrt, cbrt (m² → m)
//   an angle in rad:       sin, cos, tan; sin and cos also of a unit with a factor of pi
//   to rad:                asin, acos, atan of a dimensionless quantity; atan2
//   the common unit:       hypot
//   a dimensionless input: exp, exp2, log, log2, log10, the hyperbolic functions, pow_base, pow
namespace std::units {
  template<auto U, num_like Out, reference R, class V>      // across a factor of pi: one rounding
    constexpr quantity<U, Out> value_cast(const quantity<R, V>&);
}
```

## Semantics

| Expression | Result | Errors |
|---|---|---|
| `fn<Out>(x)` | the true value rounded onto `Out`'s grid by `Out`'s mode: `Out` where `Out`'s range holds `fn`'s range over `x`'s grid or `Out` clamps or wraps, else `expected<Out, error>` (`overflow` past `Out`) | ill-formed unless `Out` permits rounding (a rounding mode or `unsafe`) or is continuous, except for a grid operation; ill-formed for a checked `Out` where no range of `fn` is bounded |
| `fn(x)` | `fn<Out>(x)`, `Out` deduced from `x`'s grid and policy, rounding to nearest unless the policy names a mode | none beyond the function's |
| `fn<Spec...>(x)` | as `fn(x)`, the range computed on the notch named, and the policy flags named replacing the deduced ones (a rounding mode its mode) | ill-formed for a `Spec` that is neither a notch nor a flag, or for two notches |
| `abs`, `sign`, `copysign`, `floor`, `ceil`, `round`, `trunc`, `pown<E>` | exact | none; `round` sends a half away from zero |
| `fmod(x, y)` | `x − trunc(x/y)·y`, exact, the sign of `x` | `division_by_zero`, iff `y`'s grid holds 0 |
| `factorial`, `binomial`, `falling_factorial`, `rising_factorial`, `multinomial` | exact; the result grid is the range over the inputs' grids | ill-formed unless the inputs are integer grids from 0, or when the result's limit would pass an implementation limit (the reference implementation: 16384 bits) |
| `gcd`, `lcm` | exact, `>= 0`, as `std::gcd` and `std::lcm`; of fractions `x = a·u`, `y = b·u` (`u` the gcd of the value units) `u·gcd(a, b)` and `u·lcm(a, b)`; the result keeps the operands' common lattice | ill-formed unless both operands have a lattice (a notch or a point) |
| `sqrt(x)` | | ill-formed unless `x`'s grid is non-negative |
| `log`, `log2`, `log10`, `asin`, `acos`, `acosh`, `atanh` | | ill-formed unless `x`'s grid lies in the domain |
| `tan(x)` | | ill-formed unless `x`'s interval lies on one branch; `overflow` past `Out` (saturates under `clamp`) |
| `pow(b, e)` | exact for an integer `e`, and for `p/q` when `b` is a perfect `q`-th power | ill-formed unless `b`'s grid is non-negative; `division_by_zero` for 0 to a negative power (an `expected` iff the grids allow it), `overflow` past `Out` |
| `math::sqrt(q)` | `sqrt` of the number, in the unit's root | ill-formed when the unit has no such root |
| `math::sin<Out>(q)` | `q` reduced exactly by quarter turns when its unit has a factor of π | as `sin<Out>(x)` |
| `math::sqrt<L>(q)` | a quantity in the result's unit on the number `L`; `math::sqrt<Q>(q)` names the whole quantity | ill-formed unless `Q`'s unit is the result's |
| `value_cast<U, Out>(q)` | the exact `x·r·π^±1`, rounded once onto `Out` | ill-formed unless `Out` permits rounding |

# Future work

1. **More functions**: `expm1`, `log1p`, `erf`, `erfc`, `tgamma`, `lgamma` and
   the rest of `<cmath>`, under the same contract.
2. **Mathematical constants** (π, e, √2, ln 2, the golden ratio, …) computed
   at the precision each use needs: correctly rounded onto a grid
   (`Out o = math::pi`), as the simplest point an operand's resolution needs
   (`angle * math::pi`), and compared exactly. The reference implementation
   has them.
3. **Algorithms that round once**: `mul<Out>` and `div<Out>` (in the
   reference implementation, and a candidate for the number paper's future
   work) round a product or quotient onto `Out` without an intermediate grid,
   as these functions do.

# Implementation experience

Every function is checked on dyadic, decimal and 2⁻⁴⁰ grids against a
`long double` reference, and every maximum error is 0.5 notch (the
repository's `docs/accuracy.md`). 58 type pairs are certified by exhaustion:
38 covering every function, and the 20 pairs the repository's examples use
that are small enough to compute (up to about 10⁹ inputs). Every input is
computed both through the floating-point kernels and through the integer path
alone, with no difference and no result left undecided at the precision cap.
A SHA-256 of each pair's results is committed (`docs/certified.md`), CI
reproduces every pair up to 2²⁰ inputs in every configuration and all of them
weekly, and the tool certifies any other pair the same way. A build without
floating point (`LIBQ_MATH_NO_FP`, one of the CI configurations)
computes every result on the integer path, and the results do not change.

Onto the grid deduced from the input, the functions run from about 2× slower to
3× faster than `<cmath>`. Inputs of up to 256 points use a table, one load per
call, at about 0.13 s of compile time per table. Onto grids as fine as a
`double`, correct rounding costs 1.2–7× `<cmath>`: `sin` onto 2⁻⁵² in about
14 ns, `exp` onto 2⁻⁴⁰ in about 6 ns, `log` onto 2⁻⁴⁸ in about 17 ns (x86-64,
`-O3 -mfma`; the repository's `docs/advanced/math-engine.md`, "Speed"). 15 of
the repository's 44 examples call the functions (13 of them the rounding
ones), among them an oscillator, range and bearing from `hypot` and
`atan2`, audio gain in decibels and a rocket equation.

# Impact on the standard

A pure library addition on top of the number paper: the functions above in a
namespace (`std::math` in the reference implementation; open question 1), and
their quantity forms on top of the quantity paper. No existing function
changes.

- **Freestanding.** The integer path computes every result without floating
  point; an implementation may use the FPU where it has one, with the same
  results.
- **Recommended practice.** How a result is found is not specified, so an
  implementation can pick tables, fixed-point series or floating-point
  kernels per grid.
- **Feature-test macro.** `__cpp_lib_num_math`.

# Wording

Wording will follow once SG6 and LEWG have agreed on the design. Until then
the contract and the semantics table above state the intended behaviour.

# Relation to other proposals and prior art

| Paper | Group | Relation |
|---|---|---|
| [@P3864R1], [@P4231R0] | SG6 | Correctly rounded `cr_` functions and a unified rounding-mode interface for the binary formats. This paper asks the same contract of every grid, at the grid's precision. |
| [@P2746R7] | SG6 | Replaces the floating-point environment's rounding modes with explicit ones; here the mode is part of the output type or of the call. |
| [@P3375R3] | SG6 | Reproducible floating-point results. Correct rounding makes them reproducible by specification. |
| [@P4188R1] | SG6, LEWG | Extensible math functions in a namespace `std::math`; the same namespace name as here, so the two should agree on it. |
| [@P3935R3] | LEWG | `<cmath>` rebased on C23. |
| [@P0533R9], [@P1383R2] | C++23, C++26 | `constexpr` `<cmath>`: the functions at compile time, with the run-time library's accuracy, which is unspecified. |
| [@WG14N3220] | WG14 | C23 reserves the `cr_` prefix for correctly rounded functions. |

Libraries: **CRlibm** and **CORE-MATH** [@COREMATH] give correctly rounded
functions for the IEEE binary formats, which IEEE 754-2019 recommends; the
functions here round correctly onto any grid, at the precision the grid
needs. **MPFR** gives correctly rounded functions at any precision on a
dynamic floating-point type. **Ziv's strategy** [@ZIV1991] of raising the
precision until the rounding is decided, and the table-maker's dilemma that
bounds it, are the basis of all three and of the reference implementation.
The repository's `docs/resources.md` compares fixed-point libraries and their
math functions.

# Open questions

1. **Naming.** A namespace `std::math`, as in the implementation and in
   [@P4188R1], or overloads of `std::sin` and the others, with `sin<Out>`
   beside them?
2. **Correct rounding as a requirement.** The proposal requires the correctly
   rounded point. The cost is small onto coarse grids and 1.2–7× `<cmath>` at a
   `double`'s resolution. Should implementations be allowed a faithful result
   (one of the two neighbouring points) instead, at the price of results that
   differ between platforms? And since no bound on the precision a result
   needs is known for an arbitrary grid, may an implementation stop at a
   precision cap, as the reference implementation does, provided the result
   it then returns is the same on every platform?
3. **Deduced outputs.** The deduced output's grid follows the input's notch,
   with fixed ranges for `sin`, `cos` and `atan2`. `tan`'s range over the
   input's branch grows without bound as the branch nears a pole; should it
   be capped, or required to be named?
4. **The grid operations.** `abs`, `floor`, `round`, `fmod` and `pown` are
   exact and need no rounding. Should they move to the number paper, leaving
   this one to the functions that round?

# Proposed polls

1. SG6 wants correctly rounded mathematical functions for a number type whose
   step is part of its type, rounding once onto the output's grid.
2. Correct rounding should be required, not only recommended.
3. An implementation may stop at a precision cap, provided that its result is
   the same on every platform.
4. The functions should live in a namespace (`std::math`) rather than overload
   the `<cmath>` names.
5. SG6 encourages further work on this paper.

# Acknowledgements

The functions build on Ziv's strategy and on the correctly rounded libraries
CRlibm, CORE-MATH (Paul Zimmermann and its co-authors) and MPFR. The paper is
built with Michael Park's mpark/wg21.

---
references:
  - id: WG14N3220
    citation-label: N3220
    title: "Working Draft, Programming Languages — C (ISO/IEC 9899:2024 + C2y)"
    author:
      - literal: WG14
    URL: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3220.pdf
  - id: COREMATH
    citation-label: CORE-MATH
    title: "The CORE-MATH project: correctly rounded mathematical functions"
    author:
      - family: Zimmermann
        given: Paul
    URL: https://core-math.gitlabpages.inria.fr/
  - id: ZIV1991
    citation-label: Ziv1991
    title: "Fast evaluation of elementary mathematical functions with correctly rounded last bit"
    author:
      - family: Ziv
        given: Abraham
    container-title: "ACM Transactions on Mathematical Software 17(3)"
    issued:
      year: 1991
---
