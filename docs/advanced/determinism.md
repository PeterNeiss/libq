# Determinism and reproducibility

The same inputs give the same bits, across builds, optimisation levels and
machines. That matters for replay, lockstep networking, deterministic simulation
and regression baselines. This page says what is guaranteed, under which build
rules, and how it is checked.

## In short

| Layer | Reproducible | Condition |
|---|---|---|
| arithmetic, policies, storage | **always** | none: integers and exact fractions |
| units: conversions, sums, points | **always** | none: a conversion is an exact rescale |
| text: `to_string`, `parse`, `std::format` | **always** | none: no locale, but for `{:L}` |
| `uniform<T>(rng)` | **always** | the same generator and seed |
| constants, everything `constexpr` | **always** | none |
| conversions to and from `float` and `double` | **yes** | the build rules below |
| `q::math`, on nums and quantities | **yes** | the build rules below; none under `LIBQ_MATH_NO_FP` |
| conversions to and from `long double` | **per format** | one rounding to the platform's `long double` (x87 80-bit, IEEE quad, or `double`) |
| `std::hash` | **per standard library** | built on its `std::hash` of integers: do not store the values |

## The build rules

The code that uses `double` relies on IEEE-754 binary64, rounded to nearest, with
no rewrites that change values:

- **Fast math does not compile.** `-ffast-math`, `-fassociative-math` and
  `-ffinite-math-only` stop with an `#error` at the first include.
- **Do not pass `-funsafe-math-optimizations`.** On its own it defines no macro, so
  the library cannot detect it.
- **Excess precision does not compile**: 32-bit x86 on the x87 unit. Compile for
  SSE2 (`-msse2 -mfpmath=sse`).
- **Leave the floating-point environment alone**: no `fesetround`, no
  flush-to-zero.
- `-mfma` is safe, and `LIBQ_FMA` adds it on x86-64. The fast paths are written so
  that fused operations cannot change a result.

`LIBQ_MATH_NO_FP` removes floating point from the math engine
([freestanding](freestanding.md#math-without-an-fpu)). The results are the same.

## Why it holds

- **The core is integers.** Every num holds a fixed-width integer or an exact
  fraction. A `double` is read from its bits, exactly, and written with one
  correct rounding.
- **The math engine has one answer.** A result is the point the integer path
  computes. A path that uses `double` returns a point only where its error bound
  proves it is that one. So an x86 host, a soft-float core and constant evaluation
  agree.
- **Constants are computed, not copied.** They come from exact integer series while
  compiling. Two files hold generated numbers: the minimax polynomials in
  `math/detail/minimax.hpp`, and the large tables of `atan`, `log` and `cbrt` in
  `math/detail/tables.hpp`, which a test compares bit for bit with the series. Both
  only help to decide when a result is safe to return early.
- **Random draws have a recipe of their own.** `uniform<T>` does not use
  `std::uniform_int_distribution`, whose algorithm each standard library chooses.

### When is a result decided?

The point is the correctly rounded one wherever the engine can decide it, and in
rare cases a guess that is the same in every build. [The math
engine](math-engine.md#when-is-a-result-decided) says when that happens, and how to
rule it out for your grids.

## How it is checked

- **CI** runs the exact-value tests with GCC 16 on x86-64, in Debug, Release,
  sanitizer and `LIBQ_MATH_NO_FP` builds. The weekly run adds x86-64 without FMA,
  AArch64 (quad `long double`, unsigned `char`) and 32-bit x86 (no `__int128`).
- **`libq.certify`** computes every input of its math pairs twice, on the fast
  paths and on the integer path, and compares a hash of all results with
  [certified.md](../certified.md). Every configuration and platform has to
  reproduce the same hashes. [Certify](certify.md) your own grids the same way.
- **A differential test** (`tests/differential`) recomputes arithmetic, rounding
  stores and conversions exactly in Python, with random seeds in the weekly run.
- **Lean proofs** show that two builds store the same result
  ([what they cover](../../proofs/README.md#what-the-theorems-cover)).
- **A poisoned `<cmath>`** comes first on the include path of a
  `LIBQ_MATH_NO_FP` test, so floating-point math cannot creep back in.

## Value stability across releases

An input keeps producing the same bits from one release to the next, so stored
results and replay logs survive an upgrade. The hashes in
[certified.md](../certified.md) and the exact-value tests pin the math results. A
value changes only where it was wrong, and the [changelog](../../CHANGELOG.md)
lists it under Fixed.
