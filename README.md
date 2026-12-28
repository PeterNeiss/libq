# libq: numbers that cannot go out of range

[![CI](https://github.com/PeterNeiss/libq/actions/workflows/ci.yml/badge.svg)](https://github.com/PeterNeiss/libq/actions/workflows/ci.yml)

`libq` is a header-only C++26 library for numbers whose **range and
step size are part of the type**. Arithmetic widens the result type, so it
cannot overflow. When a value is stored into a narrower type, a policy you
pick decides what happens. The library also has physical units with exact
conversions, and math functions that round correctly onto any output grid.

```cpp
#include <q/id.hpp>           // the number
#include <q/math.hpp>         // sin, sqrt, exp, …
#include <q/units.hpp>        // quantities
#include <q/units/math.hpp>   // math on quantities
using namespace q;

id<"[0..100]"> a{70}, b{58};
auto sum = a + b;                           // id<"[0..200]">: 128, cannot overflow
id<"[0..100] clamp"> capped{sum};           // 100: the type's policy decides

id<"[0..500] 1/1000 [km]"> leg{12.5, si::kilo(si::metre)};
auto total = leg + 800_q * si::metre;   // 13300 m, exact
auto speed = total / id<"[1..600] [min]">{20, si::minute};
speed.in(si::kilo(si::metre) / si::hour);   // 39.9 km/h

using amplitude = id<"[-1..1] 1/1000 round_half_away">;
math::sin<amplitude>(30_q * si::degree);               // exactly 0.5
math::sqrt(id<"[0..10] 1/1000 round_half_away">{2});   // 1.414, correctly rounded
```

[Try it on Compiler Explorer](https://godbolt.org/z/6MTacaKK6): libq 0.18.0 with GCC 16.

## What you get

- **Arithmetic cannot overflow.** `+ - * /` compute a result type that holds
  every possible result, at compile time.
- **You decide what happens at the edges.** Only a store into a narrower type
  can fail, and the type's policy decides: report an error (the default),
  saturate (`clamp`), wrap around (`wrap`), or round.
- **Exact by default.** Values are integers or exact fractions. A step of
  1/100 holds cents exactly, and a division is exact unless you ask it to round.
- **Physical units, and units of your own.** SI and ISQ quantities, ℃/℉
  temperatures, and mixed-unit sums that are exact. A dimension of your own
  (a currency, hit points, ADC counts) never mixes with anything else.
- **Correctly rounded math.** `sin`, `sqrt`, `exp`, … return the correctly
  rounded point of the output grid, with the same bits on every platform, at
  compile time and without an FPU.
- **Fixed point without the bookkeeping.** A grid is a Qm.n format whose scale
  and range the compiler tracks; the storage (`uint8_t` … `int64_t`, or wider)
  follows from the grid.

## Getting it

The library needs **GCC 16** in C++26 mode with static reflection
(`-std=c++26 -freflection`), or an [experimental Clang](docs/advanced/clang.md). It has
no other dependencies.

**Header-only.** Put [`include/`](include) on the include path and compile
with `g++-16 -std=c++26 -freflection -I include app.cpp`.

**CMake.** Install the library and link the `libq::libq` target, which
adds `-freflection` for you:

```bash
cmake --workflow --preset gcc-release           # gcc16-release names g++-16
cmake --install build/gcc-release --prefix /opt/libq
```

```cmake
find_package(libq REQUIRED)             # with -DCMAKE_PREFIX_PATH=/opt/libq
target_link_libraries(app PRIVATE libq::libq)
```

`add_subdirectory` or `FetchContent` on this repository gives the same
target, without the tests and examples.

Each feature is a header of its own, so a program pays only for what it
includes:

| Header | Holds |
|---|---|
| `<q/id.hpp>` | the number `id`, its arithmetic, policies, ranges |
| `<q/math.hpp>` | `q::math`: correctly rounded functions and constants |
| `<q/units.hpp>` | quantities, the SI and ISQ catalog |
| `<q/units/math.hpp>` | the math functions on quantities: degrees, roots of units, … |
| `<q/dynid.hpp>` | [`dynid`](docs/advanced/dynid.md): a number whose type is a text read at run time |
| `<q/id/io.hpp>`, `<q/units/io.hpp>` | text: `to_string`, `<<`, `std::format`, `parse` |

Everything is in namespace `q`, the math functions in `q::math`. The
[documentation map](docs/README.md#headers) lists every header.

## Documentation

Start with **[Getting started](docs/getting-started.md)**, a ten-minute tour.
Then read the guides for everyday use:
[grids](docs/guide/grids.md) ·
[types as text](docs/guide/id.md) ·
[policies](docs/guide/policies.md) ·
[arithmetic](docs/guide/arithmetic.md) ·
[conversions and text](docs/guide/conversions.md) ·
[ranges and the STL](docs/guide/ranges.md) ·
[units](docs/guide/units.md) ·
[math](docs/guide/math.md) ·
[fast code](docs/guide/fast-code.md).

[docs/README.md](docs/README.md) maps all pages, with the advanced topics.

## Examples

[`examples/`](examples/) holds 47 programs, each checking its own output
([all by theme](docs/README.md#examples)). A few to start with:

- [`basics.cpp`](examples/basics.cpp): clamp, wrap and bounded loops.
- [`units.cpp`](examples/units.cpp): conversions, kinds, temperatures.
- [`money.cpp`](examples/money.cpp): a currency of your own, a tax rounded once
  to the cent.
- [`clock.cpp`](examples/clock.cpp): a wrapping carry through s, min, h and months.
- [`navigation.cpp`](examples/navigation.cpp): range and bearing with the math functions.
- [`fixed_point.cpp`](examples/fixed_point.cpp): Q formats as grids.
- [`sensor_log.cpp`](examples/sensor_log.cpp): sensors whose types come from a config
  text, at run time.
- [`solar_system.cpp`](examples/solar_system.cpp): nanometres across the solar
  system, on a grid past 64 bits.

## Status

Under development: the API may change between versions, and the
[changelog](CHANGELOG.md) lists each change with its replacement.
[What may change](docs/stability.md) has the details. Three draft
papers for the C++ committee are in [docs/proposal](docs/proposal), not yet
submitted. Developed with [Claude Code](https://claude.com/claude-code).

To contribute, see [CONTRIBUTING.md](CONTRIBUTING.md).

## License

Apache License v2.0 with LLVM Exceptions.
