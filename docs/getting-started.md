# Getting started

A short tour of the ideas behind `libq`, each with one example. It
takes about ten minutes; the [guides](README.md#guides) take each idea further.

## Your first program

The library needs GCC 16 in C++26 mode with static reflection. It is
header-only: put [`include/`](../include) on the include path.

```cpp
#include <q/id.hpp>
#include <q/id/io.hpp> // printing
#include <iostream>
using namespace q;

int main() {
    id<"[0..100]"> a{70}, b{58};
    auto sum = a + b;           // a new type, id<"[0..200]">
    std::cout << sum << '\n';   // 128
}
```

```bash
g++-16 -std=c++26 -freflection -I include first.cpp && ./a.out
```

With CMake, link the `libq::libq` target instead ([README](../README.md#getting-it)).
Each feature is a header of its own, so a program includes only what it uses:
the number, its text, the math, the units
([headers](README.md#headers)). `<q/fwd.hpp>` names the types without
defining them, for headers that only pass them along.

## A number with a grid

A num is a number that carries its **grid**: a lower limit, an upper
limit and a step, the *notch*. All three are exact and known at compile time,
and the value can never leave the grid.

```cpp
using integers = id<"[0..100]">;                      // the integers 0 … 100
using halves   = id<"[0.5..10]">;                     // 0.5 … 10 in steps of 1/2
using q14      = id<"[-1..1] 1/16384">;               // −1 … 1 in steps of 1/16384
```

Both limits belong to the grid. With two limits the notch is the coarsest one
that keeps every integer and both limits on the grid; `per<D>` names a step of
1/D. An `id<"[0..100]">` is stored in one byte, because 101 values fit in a
`uint8_t`.

## Arithmetic widens

`+`, `-` and `*` compute a **result type** that holds every value the
operation can produce, so the result cannot overflow:

```cpp
integers a{70}, b{58};
auto s = a + b;        // id<"[0..200]">: 128
auto d = a - b;        // id<"[-100..100]">: 12
auto p = a * b;        // id<"[0..10000]">: 4060
auto t = a + 1_q;      // a plain 1 has no grid: write 1_q
```

`a + 1` does not compile, because a plain `int` says nothing about its range.
`1_q` is the number 1 as a num of one point; `0.25_q` and `"2/3"_q` are
exact fractions, and `std::cw<N>` is a number the code computes while compiling.

Division is exact. When the divisor's grid cannot hold 0, the result is a plain
value; when it can, the result is a `std::expected` that you check:

```cpp
auto q = a / id<"[1..10]">{4};     // 17.5, exactly
auto r = a / b;                    // std::expected: b's grid holds 0
if (r) { /* *r is 35/29, exactly */ }
```

## The policy decides at the store

A value can only fail to fit when it is **stored** into a type with a smaller
grid: on construction, `=`, `+=` and the like. The type's **policy**, its
second template argument, decides what happens then:

```cpp
id<"[0..100] clamp"> y{150};      // 100: saturates
id<"[0..359] wrap">  z{370};      // 10: wraps around
id<"[0..100]">        x{50};      // a constant: checked while compiling (150 would not compile)
int  n = 150;                     // read at run time
auto m = id<"[0..100]">::try_make(n);   // a std::expected: error::overflow
```

Nothing throws. A store that the grids cannot prove to fit names what happens
(`try_make`, `clamp`, `wrap`, an `error&`, an `on_error` hook) or does not
compile.

A value between two notches needs permission to round:

```cpp
using hundredths = id<"[0..1000] 1/100 round_half_away">;
hundredths x{19.999};             // 20.00
```

The policies are `clamp`, `wrap`, the rounding modes (`round_half_away`,
`round_floor`, `round_ceil`, `round_half_even`, `round_toward_zero`) and
`unsafe`, which drops the checks. Combine them with `|`:
`id<"[0..100] clamp|round_half_away">`.
[Policies](guide/policies.md) has the details, including every way a store
reports.

## Reading values out

A num does not turn into an `int` by itself. Name the type you want:

| Write | Gives |
|---|---|
| `x.to<int>()` | an `int` when every value of the grid fits one (nothing is checked), else a `std::expected<int, error>` that fails if the value does not |
| `x.to<double>()` | a `double`, rounded once |
| `x.numerator()`, `x.denominator()` | the exact value as a fraction, two nums |
| `std::cout << x`, `std::format("{}", x)` | the exact value as text |

A num on non-negative integers is an index, and a container takes it as
it is: `v[x]` ([Conversions](guide/conversions.md#indices)).

## Units

`<q/units.hpp>` adds physical quantities. A quantity is a num
with a unit:

```cpp
using namespace q;

constexpr auto km = si::kilo(si::metre);
id<"[0..500] 1/1000 [km]"> leg{12.5, km};                    // 12.5 km, to the metre
auto total = leg + 800_q * si::metre;                        // 13300 m, exact
total.in(km);                                                // 13.300 km
// leg + si::second;                                         // does not compile
// id<"[0..500] [km]"> bad{12};                   // does not compile: name the unit
```

A unit conversion only rescales the grid, so it is exact and costs nothing at
run time. A quantity compares only with a quantity of its kind
(`total > 10_q * km`), never with a bare number; only a dimensionless one, such
as a percentage, does (`p < 1`). Temperatures are points
on a scale:

```cpp
auto oven = point<international::degree_Fahrenheit>(id<"[0..600]">{350}); // <q/units/international.hpp>
oven.point_in(si::degree_Celsius);                       // 530/3 ℃, exactly
```

You can add units and dimensions of your own, such as a currency or hit
points; see [Units](guide/units.md).

## Math

`<q/math.hpp>` has `sin`, `cos`, `sqrt`, `exp`, `log` and the rest
of `<cmath>`, on nums. Each result is the **correctly rounded** point of
its output grid, and it is the same on every platform, at compile time and
without an FPU. A result is rounded, so the input or the output must allow it:

```cpp
using arg = id<"[-4..4] 1/1024 round_half_away">;
math::sin(arg{1});                                  // 0.841796875: the output grid follows the input
using out = id<"[0..2] 1/100 round_half_away">;
math::sqrt<out>(id<"[0..4]">{2});            // 1.41: you name the output grid
```

With `<q/units/math.hpp>`, angles can be in degrees, and the
reduction is exact: the sine of 30° is exactly 1/2.

```cpp
math::sin<per<1000>>(30_q * si::degree);   // 0.500
```

## How a value flows

An audio sample, in full scale (FS), through a gain (a ratio) and a bias (a sample):

```cpp
namespace q::units { inline constexpr auto FS = base_unit<"FS", "amplitude">; }   // units of your own: in q::units
using sample = id<"[-1..1] 1/16384 [FS]">;
using mix    = id<"[-4..4] 1/16384 [FS] round_half_away|clamp">;
sample s = read_input();                         // 1. enter the bounded world once
auto   m = s * gain + bias;                      // 2. compute: the types widen, nothing overflows
mix    out{m};                                   // 3. store at the end: the policy rounds and clamps
double d = out.numerical_value_in(FS).to<double>();   // 4. leave for floating point, explicitly
```

Convert in once, compute exactly, and narrow once at the end. Steps 1 to 3
are exact; step 4 is explicit because it gives that up.

## Where to go next

| You want to… | Read |
|---|---|
| write grids, use the predefined formats | [Grids](guide/grids.md) |
| choose what happens at the edges, handle errors | [Policies](guide/policies.md) |
| divide, round, sum a range | [Arithmetic](guide/arithmetic.md) |
| convert, print, parse | [Conversions and text](guide/conversions.md) |
| loop over a grid, use the STL | [Ranges and the STL](guide/ranges.md) |
| work with metres, ℃, currencies, your own units | [Units](guide/units.md) |
| call sin, sqrt, exp | [Math](guide/math.md) |
| make it fast | [Writing fast code](guide/fast-code.md) |
| know more | the [advanced topics](README.md#advanced-topics) |
