# Math

`<q/math.hpp>` has the functions of `<cmath>` for nums, in
`q::math`. Each result is the **correctly rounded** point of its
output grid, so it is the same on every platform, at compile time and
without an FPU.

```cpp
#include <q/math.hpp>
using namespace q;

using arg = id<"[-8..8] 1/16384 round_half_away">;
auto s = math::sin(arg{1});                     // 0.84149169921875, on the input's notch
auto c = math::cos<per<(1 << 8)>>(arg{1});      // 0.5390625: the notch you name
auto h = math::hypot(s, s);                     // √(s² + s²)
```

## Rounding

A result such as sin 1 lies between two points of any grid, so it is rounded
once. The mode is the first of these that is named:

1. the call's: `math::exp(x, round_floor)`;
2. the named output's: `math::sin<Out>(x)`. An `Out` without a mode needs one in
   the call;
3. the input type's;
4. `round_half_away`, the nearest point.

## Choosing the output grid

`fn(x)` **deduces** its output: the input's notch and policy, and the range the
function takes over the input's range. `sin` gives [−1, 1], and `exp` of [0, 3]
gives [1, e³], rounded outward. Name only what you want to change:

| Call | Output |
|---|---|
| `fn(x)` | deduced |
| `fn<per<(1 << 10)>>(x)` | deduced, on the notch you name |
| `fn(x, round_floor)`, `fn<per<1000>>(x, round_floor \| clamp)` | the same with your flags |
| `fn<Out>(x)` | `Out`, a type you name |
| `fn<Out>(x, round_floor)` | `Out`, stored under the call's flags |
| `fn<Out, In>(x)` | `Out`, with x converted to `In` first |

A value past `Out`'s range goes through `Out`'s policy, as in any store. The
output's notch decides what a call costs ([Writing fast
code](fast-code.md#math-functions)).

## The functions

| Group | Functions |
|---|---|
| exact | `abs`, `sign`, `copysign`, `floor`, `ceil`, `round`, `trunc`, `fmod`, `pown<E>` |
| roots | `sqrt`, `cbrt`, `hypot` |
| trigonometric (radians) | `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2` |
| hyperbolic | `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh` |
| exponential | `exp`, `exp2`, `log`, `log2`, `log10`, `pow`, `pow_base<B>` |
| counting | `factorial`, `binomial`, `falling_factorial`, `rising_factorial`, `multinomial` |
| number theory | `gcd`, `lcm` |

All of them take the forms above. A constant base or exponent comes first in the
brackets: `pow_base<10>(x)` is 10ˣ, `pow_base<10, Out>(x)` names its output, and
`pown<3>(x)` is x³. The exact functions (the first row and the last two) round
only onto an output you name.

## Counting

The counting functions take nums on the integers from 0, of any size, and are
exact. The result type is the range the inputs can produce:

```cpp
id<"[0..20]"> n = 20;
auto f = math::factorial(n);                    // id<"[1..2432902008176640000]">: 8 bytes
using small = id<"[0..60]">;
auto c = math::binomial(small{49}, small{6});   // 13983816, on [0, C(60, 30)]
auto p = math::falling_factorial(8_q, 3_q);                // 336: podium orders
auto m = math::multinomial(1_q, 4_q, 4_q, 2_q);            // 34650: MISSISSIPPI
auto big = math::factorial(id<"[0..100]">{100});           // 100!, on a wide raw
```

`binomial(n, k)` and `falling_factorial(n, k)` are 0 for k > n. A result type
past 16384 bits (above 1754!) does not compile.

`gcd(a, b)` and `lcm(a, b)` take whole numbers and fractions of any sign:
`gcd(3/2, 4/3)` is 1/6. As in the standard library, they are never negative, and
`gcd(0, 0)` and `lcm(0, b)` are 0. Two quantities run in their common unit: buses
every 12 min and 18 min meet every `lcm` = 36 min.
[`combinatorics.cpp`](../../examples/combinatorics.cpp) computes odds as exact
fractions.

## Errors

A domain limit is checked in the input's *type*, so a call that could leave the
domain does not compile:

| Call | Does not compile when the input's grid |
|---|---|
| `log` | reaches 0 |
| `sqrt`, the base of `pow` | reaches below 0 (`pown<E>` takes a negative base) |
| `asin`, `acos` | passes [−1, 1] |
| `tan` | holds a pole, an odd multiple of π/2 |

Two functions depend on the value and return a `std::expected`: `fmod` where the
divisor's grid holds 0, and `pow` where 0 to a negative power is possible.

A named output is plain where `Out` holds the function's whole range, clamps or
wraps. Elsewhere the result is a `std::expected<Out, error>` with
`error::overflow` for a value past `Out`. Where the library bounds no range (`exp`
of `|x|` past 4096, `pow` of a base grid that reaches 0), a checked `Out` does not
compile: give it `clamp` or `wrap`.

## Angles

Angles are in radians, as in `<cmath>`. With `<q/units/math.hpp>` an angle can be
a quantity in degrees, in turns, or in any unit that is a rational multiple of π.
Then the reduction is exact, and so are the values that should be:

```cpp
#include <q/units/math.hpp>
using namespace q;

id<"[0..360] [deg]"> deg{120, si::degree};
math::cos<per<(1 << 14)>>(deg, round_floor);   // exactly −1/2, even rounding down
```

A call on such an angle names the result's notch, since a notch in degrees says
nothing about it.

Do not `wrap` an angle in radians: a grid's period is never exactly 2π, so each
turn would shift the angle. Carry a wrapping phase in degrees, turns or steps of
2π/2ⁿ, as [`oscillator.cpp`](../../examples/oscillator.cpp) does.

## Quantities

`<q/units/math.hpp>` gives each result the unit it should have:

| Function | Takes | Gives |
|---|---|---|
| `abs`, `floor`, `ceil`, `round`, `trunc` | any quantity | the same unit |
| `sqrt`, `cbrt` | a unit with that root | the root of the unit: m² → m |
| `sin`, `cos`, `tan` | an angle in rad, degrees, turns, … | a plain num |
| `asin`, `acos`, `atan` | a dimensionless quantity | rad, or degrees where `Out` is in degrees |
| `atan2(y, x)` | two quantities of one dimension | rad or degrees, as `asin` |
| `hypot(x, y)`, `gcd(x, y)`, `lcm(x, y)` | two quantities of one dimension | their common unit |
| `exp`, `exp2`, `log`, …, `atanh`, `pow_base<B>`, `pow` | dimensionless quantities | a plain num |
| `exp`, `log`, `sqrt` | a [multivector](../advanced/geometric-algebra.md#exp) | a multivector, each part rounded once |
| `value_cast<si::radian, Out>(q)` | an angle in degrees or turns | rad, rounded once |

`fn<L>(q)`, with `L` a num, names only the result's number, and the unit follows:
`math::sqrt<L>(area)` is a length on `L`. `fn<Q>(q)` names the whole quantity:
`math::atan2<bearing>(east, north)` with `bearing` in degrees rounds once, in
degrees. Of plain nums, `asin`, `acos`, `atan` and `atan2` give a plain num in
radians, as in `<cmath>`.

A level in dB converts with [`to_linear` and `to_level`](../advanced/levels.md).

## Constants

`math::pi`, `math::two_pi`, `math::e`, `math::ln2`, `math::sqrt2` and 13 more are
computed while compiling, to the precision each use needs. `Out o = math::pi`
rounds π correctly onto `Out`, `radius * math::two_pi` takes 2π to `radius`'s
resolution, and `x < math::pi` compares exactly.
[Constants](../advanced/constants.md) lists them, and the physical constants.

## Details

- [The math engine](../advanced/math-engine.md): how a result is rounded
  correctly, what is guaranteed, each function's domain, angles over many turns.
- [Certifying math](../advanced/certify.md): proving the results for the grids
  your program uses.
- [Determinism](../advanced/determinism.md): the build rules behind "the same
  bits everywhere".
