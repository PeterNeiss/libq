# Determinism and reproducibility

libq is built for results you can reproduce: the same inputs give the same
bits, across builds, optimisation levels and machines. That matters for
fuzzing corpora, record and replay, deterministic simulation, lockstep
networking and regression baselines. This page says exactly what is guaranteed,
and under which build conditions. It is also the home of the floating-point
build rules that the other pages link to.

## In short

| Layer | Reproducible | Condition |
|---|---|---|
| integer and fraction storage, `+ − × ÷`, policies | **always** | none: fixed-width integers and exact fractions |
| units: conversions, mixed-unit sums, points | **always** | none: a conversion is an exact grid rescale |
| conversions to and from `double` and `float` | **yes** | IEEE-754, round to nearest; fast-math and x87 excess precision are rejected at compile time |
| conversions to and from `long double` | **per format** | one rounding to the platform's `long double` (x87 80-bit, IEEE quad, or `double`) |
| `q::math`, `units/math.hpp`, `value_cast` across π | **yes** | the same build rules as `double`, for the floating-point tiers (none under `LIBQ_MATH_NO_FP`); see [the math engine](#the-math-engine) for what *correctly rounded* covers |
| compile-time constants and coefficient tables | **always** | `constexpr` series; the minimax coefficients are committed hex literals |
| text: `to_string`, `parse`, `<<`, `>>`, `std::format` | **always** | none: integer digits, no locale |
| `uniform<B>(rng)` | **always** | the same generator and seed |
| `std::hash` values | **per standard library** | built on `std::hash` of the raw's integers |

A math result is the integer path's grid point in every build: a
floating-point tier returns a point only where its error bound settles it, and
then it is the point the integer path computes. So an x86 host, a soft-float
core and constant evaluation agree bit for bit. That point is the correctly
rounded one wherever the engine decided it, which is every result except one
within about 2^−4W of a rounding boundary; [below](#when-is-a-result-decided)
says what happens there, how rare it is, and how to certify a type pair.

## The integer and fraction core

Every num holds a fixed-width integer (an index or the value) or an exact
fraction, and all of its arithmetic is integer or exact fraction arithmetic.
There is no floating point on these paths, so nothing for a platform to round
differently:

- The widths are fixed: the 64-bit paths work in `std::int64_t` and `std::uint64_t`,
  and wide raws are arrays of 64-bit limbs.
- A continuous num stores a fraction of two 64-bit integers
  (`id/detail/rational.hpp`), the library's own type. Its 64-bit steps on
  such raws are overflow-detecting (`id/detail/numbers.hpp`) and fall back to
  exact wide integers, or a grid bound proves they fit, so no step wraps.
- A `double` is read straight from its IEEE-754 bits: a finite
  `double` is exactly significand · 2^exponent, with no `<cmath>` and no FPU
  rounding (`id/detail/float_bits.hpp`).

Quantities add nothing that could differ: a unit conversion multiplies the
grid by an exact rational at compile time, and a mixed-unit sum adds two exact
rescales. Two builds on two architectures produce the same bits.

## Conversions to and from `double`

A `double` stored into a num is rounded exactly. On a grid whose values
are doubles with a power-of-two notch, v / notch is exact and is rounded by
the policy's mode (`detail::snap_double_index`, `grid.hpp`); on any other grid
the `double` is first turned into its exact fraction. Reading a num as a
`double` is one correctly rounded IEEE operation where the grid allows it
(`detail::as_double`), else a decode of the fraction.

**The build rules.** IEEE-754 `+ − × ÷` are deterministic given round to
nearest even (the default), binary64, and no rewrites that change values:

- A build with `-ffast-math`, GCC's `-fassociative-math` or `-ffinite-math-only`
  (which define `__FAST_MATH__`, `__ASSOCIATIVE_MATH__` or
  `__FINITE_MATH_ONLY__`), stops with an `#error` at the first include.
- `-funsafe-math-optimizations` alone defines no macro, so it cannot be
  detected: don't pass it.
- Excess precision stops with an `#error` too: a build whose
  `__FLT_EVAL_METHOD__` is not 0. That is
  32-bit x86 on the x87 unit, which works at 80 bits and rounds when a value
  leaves a register. Compile for SSE2 (`-msse2 -mfpmath=sse`).
- Flush-to-zero modes and `fesetround` are outside the guarantee.

## The math engine

`q::math` and the units math return the **correctly rounded point
of the output grid**, under the output's rounding mode
([the math engine](math-engine.md#how-it-works)), for every result the engine decides (the
exception is [below](#when-is-a-result-decided)). Such a result depends only
on the input value and the output grid, so it cannot depend on how it was
computed. The fast paths (tables, `double` and double-double kernels) return a
point only when their error bound proves it is the one the integer path
returns. The integer path, the only one at compile time and without an FPU,
uses no `<cmath>`, no run-time tables and no generated code.

The floating-point tiers rely on the build rules above, plus:

- an explicit `std::fma` and a 1.5× margin on every bound, so FMA contraction
  cannot change a result (`-mfma` is safe; `LIBQ_FMA`, default `ON`,
  adds it on x86-64);
- error-free sums fenced with `__builtin_assoc_barrier`, so
  `-ffp-contract=fast` cannot fuse them.

`LIBQ_MATH_NO_FP` removes both tiers, with the same results: every kernel's
bound is proved ([internals.md](../internals.md#10-the-math-engine), which
lists each place where the engine chose correctness over speed).
`libq.certify`, below, checks the tiers against the integer path on every
input of its pairs.

### When is a result decided?

Every rounding boundary — a grid point, or the midpoint between two — is
rational, so a result can lie exactly on one only if it is rational. At a
rational input the rational results are few and known: `exp(0)`, `log(1)`,
`2^−1`, `log2(8)`, `sqrt(9/4)`, `8^(2/3)`, `hypot(3/2, 2)`, sin 30°, and the
like. Lindemann–Weierstrass, Niven's theorem and the rational root theorem
leave no others, and the engine stores each one exactly
(`tests/math.test.cpp` puts every kind on a tie, under
every rounding mode). Every other result is irrational, so doubling the
precision decides it at some point.

How far that point is, nobody knows in advance for an arbitrary grid. Bounds
on the worst case exist only for fixed formats such as binary64, found by
long searches; this is the table-maker's dilemma, and no amount of testing
solves it. So the engine caps the doubling at four times the start precision
W, the output's bits plus 8 (at least 16). Where the input's grid bounds how
close a result can come to a grid point without reaching it (tanh x → 1,
atan x → 0, log₂ x near 8, √x near 2, eˣ → 0), the function then runs once more
with the bits that this takes, up to 2048 of them. `sqrt`, `cbrt` and `hypot` onto
a notch 1/q are always decided this way, short of that limit. A result still
undecided after that lies within about 2^−4W of a boundary, and the engine
stores the point nearest its last approximation: the same in every build, but
a guess, which may be the wrong neighbour.

A guess is the same in every build only where every build makes it. A fast
tier never guesses: it returns the correctly rounded point or nothing. So the
integer path has to decide, before its cap, every result that a fast tier
decides. The precisions are chosen for that: the results that a fast tier's
bound tells from a boundary are farther from it than the integer path's error
at the cap. The case that needs care is a tiny result under a directed mode
(`round_ceil` of 10⁻²⁰ is one notch), because the boundary is 0 and a relative
bound tells any nonzero value from it.

An irrational result with no reason to be near a boundary is undecided at the
cap for roughly one input in 2^(3W−9): one in 2³⁹ for the coarsest outputs,
and far fewer for fine ones. For a type pair whose input has up to a few
million points, exhaustion settles the question. The certify tool
([certify.md](certify.md)) computes every input of a pair both through the
public call and through the integer path alone, counts the guesses, and
certifies the pair when no result differs and none was guessed. It also
hashes all the results, so another machine or build can show it computed
the same bits. The library's pairs are all certified ([certified.md](../certified.md)):
every function, on coarse 4-bit outputs (a cap of only 64 bits), fine and
decimal ones, and outputs on the double-double tier. So is every pair the
examples use, short of five with too many inputs (up to 10¹⁹): the grids of
real programs, such as 2⁻¹⁴ coordinates, 1/4096 ratios and decibel steps.
`find_grids.py` finds the pairs your own build uses and certifies them.

## Other surfaces

- **`float`.** A store from a `float` reads its exact value, like a
  `double`. `to<float>()` rounds the exact value once: where its `double` is
  a tie between two floats, the tie is decided from the value, not from the
  `double`.
- **`long double`.** A `long double` source is exact everywhere, including the
  bits past a `double`'s. `to<long double>()` rounds the exact value once to
  the platform's `long double`. That type is 80-bit x87 on x86 Linux, IEEE
  quad on AArch64 Linux, and `double` on some other platforms, so the bits match
  between machines with the same format, not across formats.
- **Text.** `to_string`, `parse`, `operator<<`/`>>` and the
  `std::formatter`s write and read the digits themselves: no `printf`,
  `to_chars`, `strtod` or locale. Only an integer spec that the formatter
  forwards to `std::formatter<std::int64_t>` and that asks for the locale
  (`{:L}`) depends on it.
- **Random sampling.** `uniform<B>(rng)` draws from the generator's raw
  outputs by a fixed recipe, not through `std::uniform_int_distribution`,
  whose algorithm each standard library picks for itself. A seeded
  `std::mt19937_64` gives the same B on every standard library (pinned in `ranges.test.cpp` and `big_grids.test.cpp`).
- **Hashing.** `std::hash<num>` hashes its raw with `std::hash` of the
  raw's integers (and combines them for a fraction or wide raw), which each
  standard library defines for itself. Hash values, and so the iteration order of unordered containers, are
  stable within one standard library but not across them. Don't store them.

## How it is checked

- CI runs the exact-value pins on x86-64 Linux with GCC 16, in Debug,
  Release and sanitizer builds. It also runs an `LIBQ_MATH_NO_FP=ON`
  cell, where the integer path computes every result alone. The weekly
  run adds three platforms: x86-64 without FMA (`-DLIBQ_FMA=OFF`, so
  `std::fma` is a library call), AArch64 (IEEE quad `long double`,
  unsigned `char`), and 32-bit x86 on SSE2 (no `__int128`, 32-bit
  `size_t`).
- The differential oracle (`tests/differential`) recomputes
  arithmetic, rounding stores, `to<float>`/`to<double>` and π conversions
  exactly in Python. ctest runs a fixed seed, and a scheduled CI run takes a
  random seed and twenty times the cases.
- `libq.certify` sweeps every input of its math pairs, as
  [above](#when-is-a-result-decided), and checks every result hash against
  [certified.md](../certified.md): the pairs up to 2²⁰ inputs in an optimized
  build, the small ones in a debug build. Each configuration (optimized,
  debug, the FP-free build) and each of the platforms above has to
  reproduce the same hashes. The weekly run
  recomputes every pair, up to 2³² inputs, and its slow debug build
  (`-DLIBQ_SLOW_TESTS=ON`) scans the examples' symbols and fails if one of
  their pairs has no row.
- The FP-free smoke test puts a poisoned `<cmath>`
  (`tests/nofp_poison`) first on the include path, so a
  `LIBQ_MATH_NO_FP` build that pulls in floating-point math fails to
  compile.
- Lean proofs (`proofs/`) cover the decision steps: where the integer path or
  a fast tier decides, the slot is the correctly rounded one, in every build.
  For `sin`, `cos`, `tan`, `exp`, `exp2`, `log`, `log2`, `log10`, `sinh`, `cosh`,
  `tanh`, `asinh`, `acosh`, `atanh`, `atan`, `atan2`, `asin`, `acos`, `pow`, `pow_base`, `sqrt`, `cbrt` and `hypot`, and
  for `sin`, `cos`, `tan` and `value_cast` of angles with a factor of π and `asin`, `acos`, `atan` and `atan2` into such
  units, they prove the whole claim, with every tier: two builds store the same result.
  [Its README](../../proofs/README.md) lists what is proved and for which arguments.

## Value stability across releases

The other half of the promise: an input keeps producing the same bits from one
release to the next, so stored results, golden files and replay logs survive
an upgrade.

- The transcendental values are pinned by the result hashes of
  [certified.md](../certified.md) and by exact-value tests
  (`math_engine.test.cpp`, `constexpr.test.cpp`).
  They are the contract: a change to any of them does not merge silently.
- Values change only on purpose, in a release that re-pins the tests and lists
  the change by function. Algebraic results (`+ − × ÷`, conversions, rounding)
  change only where a result was wrong, and each fix is listed in the
  changelog under Fixed. So is each math value that was wrong and changed: on
  grids that do not pass through 0, and for arcs into units of many turns.

## Compile-time determinism

Constants and series tables (π, ln 2, ln 10, the Taylor coefficients, the
double-double tier's tables) come from exact integer series in `constexpr`
code. The one generated file is `math/detail/minimax.hpp`: the double tier's
minimax polynomials for `exp`, `log`, `atan` and `asin`, fitted offline with
Sollya (`tools/minimax/gen.py`) and committed as exact hex
literals, each with a certified error bound that the kernel's proof uses.
Sollya is needed only to regenerate the file, and `math_engine.test.cpp`
checks every fit against its bound. These kernels only decide when a result
is safe to return early; the value is always the integer path's. Every math
function is `constexpr`, and a result computed at compile time equals the run
time one.

## Checklist

- Transcendentals need the same rules for their floating-point tiers (or
  `LIBQ_MATH_NO_FP`). Their results are then the same in every build,
  and correctly rounded wherever the engine decides them, which `certify`
  checks for a type pair.
- For conversions with `double`: round to nearest even, IEEE-754 binary64,
  no `-funsafe-math-optimizations` (fast-math and x87 excess precision are
  rejected).
- `-mfma` is safe.
- `long double` results match only between platforms with the same
  `long double` format, and `std::hash` values only within one standard
  library.
- Toolchain: GCC 16 in C++26 mode with `-freflection`.
- To keep floating point out entirely, build with `-DLIBQ_MATH_NO_FP=ON`
  ([freestanding.md](freestanding.md#math-without-cmath-libq_math_no_fp)).

## Where to go next

| You want | Read |
|---|---|
| sin, cos, sqrt, … | [Math](../guide/math.md), [the math engine](math-engine.md) |
| the storage rules | [Storage](storage.md) |
| fast grids for fixed point | [For fixed-point users](fixed-point.md) |
| *why* it is shaped this way | [internals.md](../internals.md) |
