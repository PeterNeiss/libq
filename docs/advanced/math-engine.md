# The math engine

How `q::math` rounds every result correctly, what exactly is guaranteed, the
domain of each function, and angles over many turns. [Math](../guide/math.md) has
the everyday view, [Writing fast code](../guide/fast-code.md#math-functions) the
speed.

- **A result does not depend on how it was computed.** The same value comes out
  on every platform, at compile time and at run time, with or without an FPU,
  under the build rules of [determinism](determinism.md#the-build-rules).
- **There is no precision ceiling.** A result on a notch of 2⁻¹⁰⁰ is correctly
  rounded too, and inputs and outputs may be grids past 64 bits.

## How it works

The engine computes a result in fixed point together with an error bound, and
maps both ends of that interval onto the output grid. When they land on the same
point, it is the correctly rounded result. When they do not, the engine computes
again at twice the precision (Ziv's strategy).

The precision follows the **output** grid: the bits that resolve its notch, plus 8.
Each call takes the first of four paths that applies, and all four give the same
point:

| Path | When | What it is |
|---|---|---|
| table | the input has at most 256 points and every result is in range | one load; the table is computed while compiling |
| `double` | the output needs at most 46–48 bits, by function | the library's own `double` kernels with a proved error bound |
| double-double | the output needs at most 94 bits, and the input 126 | pairs of `double`s, with a proved bound of about 2⁻⁷⁰, or 2⁻¹⁰⁰ where that decides too little |
| integer | always; the only path at compile time and without an FPU | Taylor series in wide fixed point |

A fast path returns a point only where its error bound proves it. Otherwise the
next one decides. [Internals](../internals.md#8-the-math-engine) has the kernels
and their bounds.

## What is guaranteed

- **The same point in every build.** Every path returns the point the integer path
  computes.
- **Exact values are exact.** Rational results such as `exp(0)`, `log10(1000)`,
  `sqrt(9/4)`, `8^(2/3)`, `hypot(3/2, 2)` or sin 30° are recognised and stored
  exactly, so they round correctly under every mode too. Number theory leaves only
  a few such inputs per function (Lindemann–Weierstrass, Niven).
- **Every other result is correctly rounded where the engine decides it,** which
  leaves out a result within about 2^−4W of a rounding boundary, W being the
  output's bits plus 8.
- **An undecided result is a guess, and the same guess in every build.** It is the
  point nearest the last approximation, so it may be the wrong neighbour.
- **Inverse trigonometry into degrees rounds once** when the result is named in
  degrees. A `value_cast` of a result in radians rounds a second time.

### When is a result decided?

An irrational result lies on no boundary, so doubling the precision decides it at
some point. How far that point is, nobody knows in advance for an arbitrary grid:
this is the table-maker's dilemma. So the engine stops at four times the start
precision. Where a function can come close to a grid point (tanh x → 1,
atan x → 0, √x near 2), it runs once more with the bits that takes, up to 2048.
`sqrt`, `cbrt` and `hypot` onto a notch 1/q are always decided.

A guess is rare: roughly one input in 2^(3W−9), which is one in 2³⁹ for the
coarsest outputs and far fewer for finer ones. For the grids of your own program
you can rule it out, by [computing every input](certify.md). All pairs of the
library and nearly all of the examples are certified this way
([certified.md](../certified.md)). [accuracy.md](../accuracy.md) measures the error
against a `long double` reference: at most half a notch everywhere.

The Lean proofs show for all scalar functions that two builds store the same
result, over the ranges the [proofs page](../../proofs/README.md) states.

## Output grids

- **Deduced**: the input's notch and policy, with `round_half_away` where it names
  no mode, and the function's range over the input's range, rounded outward. `sin`
  and `cos` always have [−1, 1] and `atan2` [−π, π]; `hypot` takes the gcd of both
  notches, `pow` the base's, `floor` and the like 1.
- **Past a named output's range** the policy decides: `clamp` saturates, `wrap`
  wraps the true value, and a checked output reports. `tan` cannot have a `wrap`
  output, since its value near a pole has no bound, and neither can a grid off the
  notch's multiples.
- **Large arguments**: the deduced forms of `exp`, `exp2`, `sinh` and `cosh` need
  |x| ≤ 4096, and a deduced `pow` stays below 2⁶⁵⁵³⁶. Past that, name an output.
  `sin` takes any argument.

## The functions

`constexpr` in every build, on every storage. A domain limit is checked in the
input's type and is a compile error.

### Exact grid operations

| Function | Output | Notes |
|---|---|---|
| `abs(x)` | `[min \|x\|, max \|x\|]` | exact |
| `floor`, `ceil`, `round`, `trunc` | notch 1 | exact; `round` sends a half away from zero |
| `sign(x)` | −1, 0 or 1 | by exact comparison |
| `copysign(mag, sgn)` | `±\|mag\|` for the signs `sgn` can take | `sgn == 0` counts as positive |
| `fmod(x, y)` | the sign of `x` | truncated division, exact; `expected` when `y`'s grid holds 0 |
| `pown<E>(x)` | widened at every multiply; an even power from the least \|x\|^E, never below 0 | `E ≥ 0`, known at compile time: repeated squaring |

These work on grids past 64 bits too, and need no rounding mode.

### Roots

| Function | Domain | Errors | Notes |
|---|---|---|---|
| `sqrt(x)` | x ≥ 0: a grid reaching below 0 does not compile | none | exact integer square root |
| `cbrt(x)` | all | none | exact integer cube root |
| `hypot(x, y)` | all | none | √(x² + y²), the sum formed exactly |

### Trigonometric (radians)

| Function | Domain | Deduced output | Errors |
|---|---|---|---|
| `sin`, `cos` | all | [−1, 1] | none |
| `tan` | one branch (kπ − π/2, kπ + π/2): an interval holding a pole does not compile | its range over the branch | `overflow` past `Out` |
| `atan` | all | (−π/2, π/2), rounded out | none |
| `asin`, `acos` | [−1, 1] | [−π/2, π/2], [0, π], rounded out | none |
| `atan2(y, x)` | all; `atan2(0, 0)` is 0 | [−π, π], rounded out | none |

### Hyperbolic

| Function | Domain |
|---|---|
| `sinh`, `cosh`, `tanh` | all (deduced forms: \|x\| ≤ 4096) |
| `asinh` | all |
| `acosh` | x ≥ 1 |
| `atanh` | −1 < x < 1 |

### Exponential and logarithmic

| Function | Domain | Errors | Notes |
|---|---|---|---|
| `exp`, `exp2` | all (deduced forms: \|x\| ≤ 4096) | none | `exp` also takes a multivector, each part of its output rounded once ([geometric algebra](geometric-algebra.md#exp)) |
| `log`, `log2`, `log10` | x > 0 | none | `log2`, `log10` of an exact power are exact |
| `pow_base<B>(x)` | `B` an integer ≥ 2, known at compile time (a builtin, or a grid number of any size) | none | |
| `pow(base, e)` | base ≥ 0 (a base grid below 0 does not compile); deduced form: Lower(base) > 0 | `expected` only when 0 to a negative power is possible: `division_by_zero`; `overflow` past `Out` | exact for integer exponents, and for p/q when the base is a perfect q-th power |

## Angles over many turns

No rational notch divides 2π, so how an angle survives many revolutions depends on
how it is carried.

**Best: a unit with a factor of π.** With units, a phase can be in turns, degrees,
or slots of 2π/65536 rad. `math::sin`, `math::cos` and `math::tan` reduce such an
angle exactly, by whole quarter turns, and only approximate the rest, at most π/4.
So it wraps at exactly one turn, and the exact values 0, ±1/2 and ±1 stay exact
under any rounding mode:

```cpp
#include <q/units/math.hpp>
using namespace q;

namespace q::units { inline constexpr auto slot = unit<"slot", "1/32768"_q * pi * si::radian>; }   // 2π/65536 rad

id<"[0..65535] [slot] wrap"> phase{0, slot};                   // wraps at exactly one turn
phase += 16384_q * slot;                                       // a quarter turn
math::sin<per<(1 << 14)>>(phase);                              // exactly 1
math::cos<per<(1 << 14)>>(120_q * si::degree, round_floor);    // exactly −1/2, even under round_floor
```

[`oscillator.cpp`](../../examples/oscillator.cpp) runs a phase counter this way,
and [`audio_mixer.cpp`](../../examples/audio_mixer.cpp) mixes tones whose phase
offsets are exact fractions of a turn.

**Radians that never wrap are exact too.** An angle accumulated on its own grid
(`x += step`) does not drift, and the functions reduce any argument far enough.
[`huge_angles.cpp`](../../examples/huge_angles.cpp) takes the sine of 10¹⁸ rad.

**Do not `wrap` an angle in radians.** The period, span + notch, is never exactly
2π: `id<"[0..6.28125] 1/64 wrap">` folds every 6.296875 rad, so each revolution
shifts the angle by about 0.014 rad.
