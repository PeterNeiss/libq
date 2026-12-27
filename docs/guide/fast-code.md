# Writing fast code

A num is one integer, and most operations cost what that integer costs. This
page collects what costs more, why, and what to choose instead.

The times are for one call on the maintainer's machine (x86-64, GCC 16,
`-O3 -mfma`). Yours will differ; the ratios are what matters.
[Performance](../performance.md) has the full tables, and [How close to native
speed](../advanced/native-speed.md) says what no choice of types can avoid.

## In short

| Do | Rather than | Gain |
|---|---|---|
| choose a power-of-two notch, `1/1024` | a decimal one, `1/1000` | rounding and math functions 1.2–1.3× faster |
| keep as few steps as the job needs | spare range and precision | nearly twice the speed for half the width, in a loop |
| name a quotient's type, `div<Out>(a, b)` | work with the exact `a / b` | 10× and more |
| add up with `sum<Target>(v)` | `total += x` in a loop | 9× |
| name a math function's notch, about 2⁻⁴⁰ or coarser | the finest one | 4–7× against 2⁻⁸⁰ |
| use types that prove a store fits | a check at each store | no check is compiled |

## Choosing a grid

`+`, `−`, `×` and comparisons run on the raw integers, so on any notch they
cost a few native instructions. The grid matters when a value is **rounded**
onto a notch, when it goes through a **math function**, and for how **wide**
its integer is.

### A power-of-two notch

| | Notch 1/1000 | Notch 1/1024 |
|---|---|---|
| `a + b`, `a * b`, `a < b` | 0.8 ns | 0.8 ns |
| round onto a coarser notch (1/100, 1/64) | 0.8 ns | 0.7 ns |
| round a product, `mul<Out>(a, b)` | 1.0 ns | 0.8 ns |
| round a `double` | 1.8 ns | 1.7 ns |
| `sin`, input and output (10⁻⁶, 2⁻²⁰) | 5.4 ns | 4.3 ns |
| `exp`, input and output (10⁻⁶, 2⁻²⁰) | 7.7 ns | 5.9 ns |

**Why:** rounding onto a power of two drops bits with a shift; onto a decimal
notch it takes a multiplication. And a multiple of 1/1024 is
a `double` exactly, while one of 1/1000 is not, so a math function has to
divide to read it and to allow for that rounding.

Keep a decimal notch where tenths or cents must be exact. The sums cost
nothing extra.

### As few steps as you need

The number of steps, (Upper − Lower)/Notch, picks the [raw
integer](../advanced/storage.md#which-raw-a-grid-gets). In a loop
`c[i] = a[i] + b[i]` over [0, 100]:

| Notch | Raw | Per element |
|---|---|---|
| 1 | `uint8_t` | 0.02 ns |
| 2⁻⁸ | `uint16_t` | 0.03 ns |
| 2⁻¹⁶ | `uint32_t` | 0.06 ns |
| 2⁻⁴⁰ | `uint64_t` | 0.11 ns |
| 2⁻⁶⁰ | two 64-bit limbs | 0.42 ns |

**Why:** half the width puts twice as many values into a SIMD register, and past
64 bits no single instruction does the job. A product gets there first, since it
needs the bits of both operands.

Limits count as much as the notch: `id<"[0..255]">` is a byte,
`id<"[0..256]">` is not.

**The exception:** a notch that holds every value of the source rounds
nothing. A store from 1/1024 onto 1/4096 takes 0.6 ns, onto 1/64 0.7 ns.

### Notches that divide each other

A sum lies on the gcd of its notches. 1/64 + 1/1024 stays on 1/1024, but
1/64 + 1/1000 needs 1/8000: the addition is as fast, its result has 8 times
the steps. Powers of two always divide each other.

### Limits on multiples of the notch

`{{0, 10}, 1}` rather than `{{0.5, 10.5}, 1}`. Off the multiples, a value is an
offset plus an integer, so rounding onto such a grid takes 1.1× the time and a
math function's result 2×.

### No fractions in a hot loop

The exact `a / b` is a fraction on a [continuous
grid](grids.md#continuous-grids): 23 ns, against 2.3 ns for `div<Out>(a, b)`,
and every operation after it is slow too. **Why:** each result is reduced by a
gcd. A fixed denominator needs no fractions: thirds are exact on a notch of 1/3.

## Arithmetic

```cpp
using sample = id<"[-1..1] 1/1024 round_half_away">;
sample a{0.5_q}, b{0.25_q};
auto   once = mul<sample>(a, b);                  // rounded once, 1/8
auto   half = div(a, 3_q, round_toward_zero);     // a native division: 170/1024
```

- **Name the result.** `mul<Out>` and `div<Out>` round the exact result once
  and form no wider type on the way.
- **Use `sum` and `dot` for many values.** `sum<Target>(v)` checks the total
  only and vectorizes: 0.02 ns per element, where a checked `total += x` takes
  0.21 ns.
- **Over an `mdspan`,** the [algorithms](../advanced/mdspan.md) vectorize; a
  loop over `indices` may not.
- **Step by whole notches.** `x += 0.5_q` adds a constant where the notch
  divides 0.5.
- **Divide with `div(a, b, mode)`** where a whole-notch quotient will do. On
  integer grids it is the native division.
- **Round down if you may.** A store under `round_floor` takes 0.5 ns, under
  `round_half_away` 0.7 ns: the first drops bits, the second adds half a notch
  by the value's sign. Math functions are the other way round: there the
  nearest modes are up to 1.3× faster than the directed ones.

## Checks

```cpp
using small = id<"[0..100]">;
small a{40}, b{70};
id<"[0..200]">       s = a + b;     // every sum fits: no check
id<"[0..100] clamp"> c = a + b;     // it may not: a compare
```

- **Let the grids prove it.** A store that always fits has no check. Keep the
  wide result types in between, and store once at the end.
- **In a loop over elements, report into an `error_set`:** 0.20 ns per
  element, against 0.32 ns into an `error&`. It records without a branch, so
  the loop vectorizes at `-O3` (at `-O2`, if the arrays cannot alias). In a
  loop that stays scalar, or for `+=`, use the `error&`.
- **A checked running total cannot vectorize,** whichever way it reports,
  since each step depends on the last. Use `sum`.
- **`unsafe` comes last,** in an inner loop you have proven. It reaches native
  speed, down to bytes, and a value out of range is undefined behaviour.

## Math functions

The **output's** notch decides the cost:

| Output notch | `sin` | `exp` | `atan` | Computed in |
|---|---|---|---|---|
| 2⁻²⁰ | 4.2 ns | 5.0 ns | 5.4 ns | `double` |
| 2⁻⁴⁰ | 5.0 ns | 6.2 ns | 6.5 ns | `double` |
| 2⁻⁴⁶ | 5.4 ns | 7.4 ns | 9.5 ns | mostly `double` |
| 2⁻⁵² | 5.6 ns | 4.7 ns | 6.5 ns | pairs of `double`s |
| 2⁻⁶⁰ | 11 ns | 12 ns | 6.5 ns | pairs of `double`s |
| 2⁻⁶⁴ | 17 ns | 17 ns | 17 ns | pairs of `double`s |
| 2⁻⁸⁰ | 34 ns | 27 ns | 42 ns | pairs of `double`s |
| 2⁻⁹⁶ | 120 ns | 110 ns | 150 ns | wide integers |

**Why:** every result is correctly rounded, which takes more bits than the
result has. [The math engine](../advanced/math-engine.md#how-it-works) lists
the limits; they count the bits from the largest result to the notch, so a wide
range uses them up too. Next to `<cmath>`, the functions run between 2× slower
and 3× faster onto the input's notch. Onto 2⁻⁵², `sin`, `exp` and `atan` are 1.1–1.6×
slower; `log`, `log2`, `exp2` and `tan` onto 2⁻⁴⁸ are about 2× slower, `log10` and `sqrt` as fast.

- **Name the notch:** `math::sin<per<(1 << 20)>>(x)`. Without one, the result
  gets the input's.
- **An input of up to 256 points is a table:** one load, 0.7 ns instead of 6.
  Each table adds about 0.13 s of compile time.
- **Take angles in degrees or turns.** They cost no more than radians, and a
  [wrapping phase](../advanced/math-engine.md#angles-over-many-turns) never
  drifts.
- **Allow for a rare slow call** in real-time code. Where `double` leaves the
  rounding open (3 in 10 000 calls of `sin` onto 2⁻²⁰), wide integers decide
  it, usually in 0.1–0.2 µs.
- **Multivectors:** `exp` and `log` of a complex number take 13 ns, `sqrt` 9 ns,
  onto 2⁻²⁰.

## Building

- **Optimize:** `-O2` at least; `-O3` vectorizes more loops.
- **`-mfma` on x86-64.** CMake adds it
  ([`LIBQ_FMA`](../../CONTRIBUTING.md#options)); without it, each fused
  multiply-add in a math function is a library call. The results are the same.
- **Compile time:** include only the headers you use. Grid numbers past 64
  bits and tables are the expensive parts.
- **Precompile the headers** in a program of several files. A small file then
  compiles in half the time (`basics.cpp`: 2.6 s, then 1.3 s), a large one in
  85 % of it. In CMake, with a target `app` that links `libq::libq`:

  ```cmake
  target_precompile_headers(app PRIVATE <q/units.hpp> <q/units/io.hpp> <q/math.hpp>)
  ```

  The compiled headers take about 170 MB on disk. They are built once per target
  and again when a flag changes; a second target with the same flags shares them
  through `target_precompile_headers(tool REUSE_FROM app)`.

## Measuring

`tools/perf_gate/perfmap.py run '^grid/'` measures most of the figures on this
page; the `libq.perf_report` target writes the [performance
tables](../performance.md). In a benchmark of your own, spread the inputs over
the whole grid and use every result: the compiler computes a constant input
while compiling, and sorted ones make branches look free.
