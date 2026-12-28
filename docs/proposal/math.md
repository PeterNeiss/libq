---
title: "Correctly rounded math for qty"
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

We propose the functions of `<cmath>` for `std::qty`, the number with a range and a step
of [*qty: a number whose range and step are part of its
type*](https://github.com/PeterNeiss/libq/blob/v0.18.0/docs/proposal/num.md) (*the number
paper*). They also take a `std::quantity` [@P3045R10] that holds such a number, as proposed in [*A
number that knows its range, in
std::quantity*](https://github.com/PeterNeiss/libq/blob/main/docs/proposal/quantity.md) (*the
quantity paper*).

The step of a result is part of its type. So a function can round once, onto that step, and
the specification can say which value comes out: the *correctly rounded* one. The same
program then gives the same bits at compile time and at run time, on every platform, with
an FPU or without.

```cpp
using angle = qty<"[-8..8] 1/16384 round_half_away">;
constexpr auto s = std::math::sin(angle{1});         // 0.84149169921875, everywhere
```

The [implementation](https://github.com/PeterNeiss/libq/tree/v0.18.0) covers 39 functions.
At the resolution of a `double`, `sin`, `exp` and `atan` cost 1.1 to 1.6 times what the C
library's functions cost, and Lean proofs cover the fast paths.

# Revision history {- .unlisted}

R0: first revision.

# Motivation

**The result of `std::sin` is not specified.** It differs between libraries, between their
versions, and since `<cmath>` is `constexpr` ([@P0533R9], [@P1383R2]) also between a constant
and the same call at run time. That is acceptable for most programs, and not for a lockstep
simulation, a replay, a test expectation, or a certified controller.

**The precision is not the one that is needed.** Fixed-point code computes a sine in
`double` and rounds it onto its own step: two roundings, and near a midpoint the second one
picks the wrong neighbour. Code without an FPU has no standard function, and neither has
code that needs more than 53 bits.

Correct rounding solves the first problem. For the binary formats it is within reach:
CORE-MATH [@COREMATH] shows it at the speed of ordinary libraries, C23 reserves names for it
[@WG14N3220], and [@P3864R1] proposes it for C++. A type with a step solves the second. It
tells the function where to round. This paper puts the two together.

::: cmptable
### Today
```cpp
// Q1.14: two roundings, and the
// result depends on the C library
std::int16_t wave(std::int16_t a) {
  return static_cast<std::int16_t>(
    std::lround(std::sin(a / 16384.0) * 16384));
}
```

### With `qty`
```cpp
using angle =
  qty<"[-2..2) 1/16384 round_half_away">;

auto wave(angle a) {
  return std::math::sin(a);  // rounded once
}
```
:::

# A tour

The listings are regions of programs that the implementation compiles and runs as tests.
There, `qty` is an alias of the library's own name, `q::id`.

**A function rounds once, onto the step of its result.** The result's type is deduced, or
named in part or in full.

<!-- listing: math -->
```cpp
using angle = qty<"[-8..8] 1/16384 round_half_away">;
auto s = math::sin(angle{1});                 // 0.84149169921875, the nearest 1/16384
static_assert(grid_of<decltype(s)> == grid{{-1, 1}, per<(1 << 14)>});
auto c = math::cos<per<(1 << 8)>>(angle{1});  // 0.5390625: a coarser notch, named

using level = qty<"[0..4] 1/256 round_half_away">;
auto r = math::sqrt(level{2.25});  // 1.5, on [0, 2]
// math::sqrt(qty<"[-4..4] 1/256 round_half_away">{2.25}) does not compile:
// the grid reaches below 0, so take abs(x) or store x into a non-negative grid first
```

**The rounding mode picks the point. Exact values stay exact.**

<!-- listing: math_rounding -->
```cpp
using x_t  = qty<"[1..16] 1/64 round_half_away">;
using down = qty<"[0..16] 1/1024 round_floor">;
using up   = qty<"[0..16] 1/1024 round_ceil">;

auto lo = math::sqrt<down>(x_t{2});  // 1.4140625    = 1448/1024 ≤ √2
auto hi = math::sqrt<up>(x_t{2});  // 1.4150390625 = 1449/1024 ≥ √2
static_assert(math::sqrt<down>(x_t{2.25}) == math::sqrt<up>(x_t{2.25}));  // 1.5 exactly
static_assert(math::log2<down>(x_t{8}) == 3 && math::log2<up>(x_t{8}) == 3);

using plain = qty<"[1..16] 1/64">;            // no rounding in the type
auto e = math::exp(plain{1.5}, round_floor);  // the mode named on the call
constexpr auto at_compile_time = math::exp(x_t{1.5});
auto           at_run_time     = math::exp(x_t{1.5});
// at_compile_time == at_run_time, on every platform, with or without an FPU
```

**Units follow the function. An angle in degrees is reduced exactly.** The next two listings use the
quantities of the implementation, whose types name the unit in their text. What is
`qty<"[0..100] [m^2]">` there would be `std::quantity<square(si::metre), qty<"[0..100]">>`.

<!-- listing: math_quantity -->
```cpp
using down = qty<"[-1..1] 1/16384 round_floor">;
auto h = math::cos<down>(120_q * si::degree);  // exactly -1/2, even rounding down

using area_t = qty<"[0..100] 1/1024 [m^2] round_half_away">;
auto side = math::sqrt(area_t{2, square(si::metre)});  // 1.4140625 m: the unit's root
static_assert(std::is_same_v<decltype(side)::rep, qty<"[0..10] 1/1024 round_half_away">>);

using rad_t = qty<"[0..7] 1/1'000'000 round_half_away">;
auto right = value_cast<si::radian, rad_t>(90_q * si::degree);  // 1.570796 rad: π/2, rounded once
```

**A result can be named in degrees**, and is rounded once there.

<!-- listing: degrees -->
```cpp
using metres  = qty<"[-1000..1000] 1/10 [m]">;
using bearing = qty<"[-180..180] 1/100 [deg] round_half_away">;
metres east{300, si::metre}, north{400, si::metre};

auto b = math::atan2<bearing>(east, north);          // 36.87°, rounded once, in degrees
auto d = math::hypot(east, north, round_half_away);  // 500 m
```

# Design

## The contract

A function returns the point of its output grid that the rounding mode selects from the true
value. There is nothing else to specify about accuracy, and nothing left to the
implementation.

This is possible because the grid is in the type. For a `double` result, the same contract
fixes the precision at 53 bits. Here the program chooses: a coarse step is cheap, a fine one
costs more, and 2⁻¹⁰⁰ is allowed.

## The output

`fn(x)` deduces its output: the input's step and policy, and the range that the function takes
over the input's range, rounded outward. `sin` gives [−1, 1], and `exp` of [0, 3] gives
[1, e³]. A program names only what it wants to change:

| Call | Output |
|---|---|
| `fn(x)` | deduced |
| `fn<per<1000>>(x)` | deduced, with this step |
| `fn(x, round_floor)` | deduced, with these flags |
| `fn<Out>(x)` | `Out`; past its range, `Out`'s policy decides |
| `fn<Out>(x, round_floor)` | `Out`, stored under these flags |

The rounding mode is the call's, else the named output's, else the input type's, else
`round_half_away`.

## Domains are checked in types

`sqrt` of a grid that reaches below 0 does not compile, nor `log` of one that reaches 0, `asin`
of one past ±1, or `tan` over a pole. So most functions have no error at run time. Two depend on
the value: `fmod` by a grid that holds 0, and `pow` where 0 to a negative power is possible. They
return a `std::expected`, as a division does. So does a call that names an output which may be
too narrow.

## Exact cases

`exp(0)`, `log2(8)`, `sqrt(9/4)` or `sin(30°)` lie on a grid point and come out exactly, in every
rounding mode. For these functions, number theory says which rational inputs have rational
results (Lindemann–Weierstrass, Niven). There are few, and the implementation recognises them.

`abs`, `floor`, `round`, `fmod`, integer powers, `gcd` and factorials are exact on every input,
with a deduced type that holds the result.

## Quantities

The unit follows the function: `sqrt` of an area is a length, `atan2` of two lengths is an
angle, `exp` takes a quantity of dimension one.

A unit can have a factor of π. Then an angle is reduced by whole quarter turns *before* π is
used, so nothing is lost for large angles, and cos 120° is exactly −1/2. `asin`, `acos`, `atan`
and `atan2` can round once into degrees or turns. `value_cast<si::radian, Out>(q)` of [@P3045R10]
converts between such units; for an `Out` with a step it rounds once.

This part has been tried with the quantities of the implementation, and `sin`, `cos`, `tan`, their inverses and the
conversion across π also with `quantity` itself, in the fork of mp-units that the quantity paper reports on.

## Can an implementation always decide?

A result is rounded correctly if enough of its digits are known. How many are enough for the worst
input is not known in advance for an arbitrary function and step: the table-maker's dilemma. For
one format it can be searched, as CORE-MATH does for `float` and `double`.

A loop that computes with more and more precision [@ZIV1991] ends for every input, since every
result that is not one of the exact cases is irrational. But it has no bound that can be stated
beforehand. So an implementation has three options:

- **Loop without a limit.** Correct, with no promise about time.
- **Prove the worst case** for the types a program uses, by computing every input. The
  implementation has a tool for that. It is practical for up to about 10⁹ inputs.
- **Stop at a limit** and return the nearest point of the last approximation. The implementation
  stops at four times the precision it starts with, or later for functions that come close to a
  point, such as tanh. What remains is a chance of about one in 2³⁹ inputs for the coarsest
  outputs, and far less for finer ones, that the result is the wrong neighbour. It is the same
  wrong neighbour in every build.

We propose to require the first, and ask whether the third should be allowed
([Open questions](#open-questions), 1). Reproducibility does not depend on the answer.

## Alternatives considered

- **Faithful rounding**, either neighbour of the true value. Cheaper, but results differ again
  between platforms, which is the problem to be solved.
- **Compute in `double`, then store.** Two roundings, 53 bits, and an FPU.
- **Correct rounding for `float` and `double` only** [@P3864R1]. Useful, and not enough for a type
  with a step of its own.
- **Overloads of `std::sin`.** They cannot take the output as a template argument.

# Proposed interface

This is the shape, not wording.

```cpp
namespace std::math {
  // Each fn below stands for these forms:
  template<auto... Step, class In, class... Flags> constexpr auto fn(const In& x, Flags...);  // the output deduced
  template<class Out, class In, class... Flags>    constexpr auto fn(const In& x, Flags...);  // Out, or expected<Out, qty_error>

  // rounded once
  sqrt, cbrt, hypot(x, y)
  sin, cos, tan, asin, acos, atan, atan2(y, x)
  sinh, cosh, tanh, asinh, acosh, atanh
  exp, exp2, log, log2, log10, pow(base, e), pow_base<B>(x)

  // exact
  abs, sign, copysign(m, s), floor, ceil, round, trunc, fmod(x, y), pown<E>(x)
  gcd(a, b), lcm(a, b), factorial(n), binomial(n, k), falling_factorial(n, k), rising_factorial(n, k),
  multinomial(n...)
}
```

An argument `x` is a `qty`, or a `std::quantity` whose representation is one. `value_cast` of
[@P3045R10] takes a factor of π if the representation it names is a `qty` with a rounding mode.

| Function | Ill-formed unless | Deduced output |
|---|---|---|
| `sin`, `cos` | — | [−1, 1] |
| `tan` | the input's interval holds no pole | the range over it |
| `asin`, `acos` | the input lies in [−1, 1] | [−π/2, π/2], [0, π], rounded outward |
| `atan2(y, x)` | — | [−π, π], rounded outward; `atan2(0, 0)` is 0 |
| `sqrt`; `log`, `log2`, `log10` | the input lies in [0, ∞); in (0, ∞) | the range |
| `acosh`; `atanh` | the input lies in [1, ∞); in (−1, 1) | the range |
| `pow(b, e)` | `b` lies in [0, ∞) | the range, for `b` > 0 |
| `hypot(x, y)` | — | the range; the gcd of the steps |
| `floor`, `ceil`, `round`, `trunc` | — | integers |

An angle in degrees or turns says nothing about the step of its sine, so such a call names a step
or an output.

# Implementation experience

**How it works.** The implementation computes in fixed point with an error bound and rounds both
ends of the interval. If they agree, that is the result. If not, it computes again with twice the
precision. Before that path come faster ones: a table for an input of at most 256 values, kernels
in `double`, and kernels in pairs of `double`s. Each has a proven error bound, and passes on an
input that its bound does not decide. So the fast paths change the time and never the result.

**Speed**, in cycles on x86-64 with GCC 16, `-O3 -mfma`:

| | `sin` | `exp` | `atan` |
|---|---|---|---|
| `std::`, accuracy unspecified | 20 | 12 | 17 |
| CORE-MATH, a `double` correctly rounded | 20–23 | 13 | 17 |
| `qty`, a step of 2⁻²⁰ | 17 | 22 | 22 |
| `qty`, a step of 2⁻⁵² | 23 | 19 | 26 |

`log` onto 2⁻⁴⁸ takes 22 cycles, about twice `std::log`, and `sqrt` onto 2⁻⁵¹ 6, as `std::sqrt` does. Inputs that need
more than the fast paths take the integer path, some hundred to a few thousand cycles. Without an FPU every call does.

**How we know that it is right.**

- *Proofs.* About 1300 theorems in Lean 4, in 46 000 lines on top of Mathlib, prove the error bounds of
  the fast paths of every scalar function, that a fast path only returns what the exact path would, and
  that two builds return the same result whatever the compiler fuses. The repository states the ranges
  they cover. The proofs are about definitions in Lean, and these are compared with the C++ bit by bit on
  135 000 results. While proving the tangent of degrees we found a case where the integer path stopped
  too early, which no test had shown.
- *Exhaustion.* For 59 pairs of input and output types every input is computed on every path, and
  the hash of the results is checked in CI.
- *Measurement.* Against a `long double` reference no error is larger than half a step.

**No FPU.** A build without floating-point code runs in CI on each change and gives the same hashes.

# Impact on the standard

An addition on top of the number paper. No existing function changes. An implementation may choose
its method for each grid. A feature-test macro `__cpp_lib_qty_math`.

Wording will follow if SG6 and LEWG want the direction.

# Relation to other work

| Paper | Relation |
|---|---|
| [@P3864R1] correctly rounded functions | The same contract for `float` and `double`. An implementation of one helps the other. |
| [@P4231R0], [@P2746R7] rounding modes | The mode as an argument of the operation, as here. The names should agree. |
| [@P3375R3] reproducible results | Correct rounding makes a function reproducible by specification. |
| [@P4188R1] extensible math functions, [@P4461R1] | Also `std::math`, as customization points for user-defined types. [@P4461R1] asks what such a function has to specify. For `qty` the answer is short: the correctly rounded value. |
| [@P4213R1] Minimal SI | Has trigonometric functions for angles, which convert to radians and call `std::sin`. Here an angle in degrees is reduced before π is used, so sin 30° is exactly 1/2. |
| [@P4447R0] `errno`-less math | A function here has no `errno`: its domain is in the type, or it returns a `std::expected`. |
| [@P3605R1] `isqrt` | `sqrt(n, round_floor)` on whole numbers, with a deduced output, is that function. |
| [@P3935R4] `<cmath>` on C23 | Brings the C23 functions. |

**Outside the committee.** CRlibm and CORE-MATH give correctly rounded functions for the binary
formats, and IEEE 754 recommends them. MPFR gives them at any precision, chosen at run time.

# Open questions

1. **A limit on the search.** May an implementation stop at a stated precision and return a result that is
   the same everywhere, but in very rare cases not the correctly rounded one? Or should the standard
   require the correct one, with no bound on the time?
2. **The namespace.** `std::math` is also the name in [@P4188R1]. Can the two be one set of functions?
3. **The exact functions.** `abs`, `floor` or `gcd` do not round. Do they belong in the number paper?
4. **The deduced step.** A function's output takes the step of its input. Is that a good default, or
   should a call always name one?

# Proposed polls

1. SG6 wants math functions for a number type whose step is part of its type, rounded once onto the
   output's step.
2. The result should be the correctly rounded one by specification.
3. An implementation may stop at a precision limit if its result is the same on every platform.
4. SG6 encourages more work on this paper.

# Acknowledgements

The functions stand on Ziv's strategy and on the work of the authors of CRlibm, CORE-MATH and MPFR. The
library, its proofs and the drafts of these papers were developed with the help of Claude Code.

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
