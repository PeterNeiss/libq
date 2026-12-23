# Certifying the math of your own grids

The math engine rounds correctly wherever it can decide a result, and otherwise
stores a [deterministic guess](math-engine.md#when-is-a-result-decided). For the
grids your program uses you can find out whether that ever happens: the certify
tool computes every input.

## What a certificate says

For one function and one pair of grids (input → output), the tool computes every
input twice: as a run-time call does, and on the integer path alone, as constant
evaluation does. The pair is **certified** when both agree everywhere and no result
was a guess. Then every result is

- the **correctly rounded** point, and
- **the same in every build**, under the build rules of
  [determinism](determinism.md#the-build-rules).

It also prints a **SHA-256 hash of all results**. Two machines that print the same
hash computed the same bits, so running the tool on another compiler or an ARM
board is a determinism check of the grids you ship.

[certified.md](../certified.md) lists the library's own pairs and those of the
[examples](../../examples). CI recomputes them, and the hashes must match.

## Certify your program's grids

**1. Build your program unoptimized**: a Debug build, or `-O0`. It keeps a symbol
for each math call, whose name spells both grids, also those that were deduced.

**2. Find the pairs.** `find_grids.py` scans a folder and its subfolders for
object files, libraries and executables, and reads their symbols with `nm`:

```sh
python3 tests/certify/find_grids.py path/to/build
```

```text
find_grids: 76 files scanned, 25 math pairs found
  acos                 8193 inputs  {[-1, 1], 1/4096} round_half_away -> {[0, 3217/1024], 1/4096} round_half_away
  atan2          1073807361 inputs  {[-1, 1], 1/16384} round_half_away x {[-1, 1], 1/16384} round_half_away -> ...
  ...
```

**3. See what certification costs.** `--run` writes a certify program for the
pairs (`--emit FILE` names it), compiles it optimized, and runs it.
Arguments after `--` go to that program; `--estimate` times a sample of each
pair and stops:

```sh
python3 tests/certify/find_grids.py path/to/build --run -- --estimate
```

```text
certify: 20 of 25 pairs, 2.2 G inputs, about 7 min 34 s
  acos             8193 inputs                ~<1 s  {[-1, 1], 1/4096} round_half_away -> ...
  atan2           1.1 G inputs         ~2 min 53 s  {[-1, 1], 1/16384} round_half_away × ...
  atan2         274.9 G inputs  skipped ~12 h 58 min  {[-1024, 1024], 1/256} round_half_away × ...
  sin           4.6e+18 inputs  skipped ~9.2e+04 years  {[0, 4611686018427387903], 1} checked -> ...
```

**4. Certify.** Drop `--estimate`. On a terminal, the tool shows its progress
and the time left. Each pair ends with a line, and the table follows on stdout:

```text
[3/20] sin  61%  14.2 M/s  ETA 3 s (all: 6 min 50 s)
[3/20] certified sin in 5 s, about 6 min 45 s left
```

`--markdown FILE` also writes the table as a page. Keep it next to your code:
`--check FILE` later fails if any hash changes, which makes a regression test
of every math result your program can produce.

The certify program's options:

| Option | Effect |
|---|---|
| `--estimate` | list the pairs and the estimated time, then stop |
| `--max-slots N` | skip pairs with more than N inputs (default 2³², about an hour; a debug build caps it at 4096) |
| `--max-seconds S` | skip pairs estimated to take longer than S seconds |
| `--pair TEXT` | only the pairs whose "function input output" contains TEXT |
| `--markdown FILE` | also write the table as a Markdown page |
| `--check FILE` | fail unless every hash equals the one in FILE's table |
| `--require-all` | with `--check`: a pair skipped by `--max-slots` must still have a row in FILE |
| `--dump` | print every result record (what the hash covers) |
| `--progress`, `--no-progress` | progress on stderr; the default is "when stderr is a terminal" |

`find_grids.py` takes `--nm` (the `nm` of your toolchain), `--cxx`, `--cxxflags`
and `--std` for the compile, `-I` for the include directory (default: this
repository's), and `--json FILE` for the pairs as JSON.

## Reading the table

| function | input | output | inputs | guesses | fp ≠ integer | SHA-256 of the results | verdict |
|:--|:--|:--|--:|--:|--:|:--|:--|
| `sin` | `{[-4, 4], 1/262144} round_half_away` | `{[-64, 64], 1/16} round_floor, clamp` | 2097153 | 0 | 0 | `bd2965…` | certified |

- **inputs** is the number of grid points of the input (the product, for
  `atan2`, `hypot` and `pow`).
- **guesses** counts the results the integer path left undecided. Any guess fails
  the pair.
- **fp ≠ integer** counts the inputs where a fast path returned something else than
  the integer path. Any count fails the pair. No pair has had one yet.
- **SHA-256** is defined by the results alone. Each input, in grid order
  (for two inputs, the first argument's points outer), contributes 17 bytes:
  a kind byte (0 for a value ≥ 0, 1 for a negative value, 2 for an `error`),
  then the reduced value's numerator magnitude and denominator, 8 bytes
  little-endian each (for an `error`, its code and 0). `--dump` prints the
  records; `tests/certify/check_hash.py` recomputes the hash with
  Python's `hashlib`.

## Your own pair list

A certify program is a list of pairs handed to `certify::main`.
`find_grids.py --emit` writes one; you can also write or extend one by hand,
for example for a call that only runs at compile time and leaves no symbol.
`runner::section("## …")` starts a new table under a heading:

```cpp
#include "certify.hpp" // tests/certify; before any libq header

using namespace q;
using in_t  = id<"[-4..4] 1/16384 round_half_away">;
using out_t = id<"[-1..1] 1/1024 round_floor">;

void pairs(certify::runner& r) {
    r.unary<out_t, in_t>("sin", [](in_t x) { return math::sin<out_t>(x); });
    r.binary<out_t, in_t, in_t>("atan2", [](in_t y, in_t x) { return math::atan2<out_t>(y, x); });
}
int main(int argc, char** argv) { return certify::main(argc, argv, pairs); }
```

Compile it optimized (`-O2 -DNDEBUG`) with `-I tests/certify -I include`. The
repository's own list, [`certify.test.cpp`](../../tests/certify.test.cpp), is
written the same way.

To count guesses in a program as it runs, build it with `LIBQ_MATH_INSTRUMENT=1`
and read the counters in `math::driver`.

## Limits

- **Size.** A run computes a few million results a second, so pairs up to about
  2³² inputs are practical. Larger ones are skipped with their estimated time. For
  them the [general guarantee](math-engine.md#what-is-guaranteed) holds.
- **What the scanner cannot see.**
  - Calls inlined away by an optimized build, and calls evaluated only at
    compile time, leave no symbol. Build unoptimized, or add the pair by hand.
  - `math::sin` and `cos` of an angle in degrees or turns are reported,
    but not certified: the tool cannot rebuild their unit types.
  - Inputs on continuous grids have no finite set of inputs, and are
    reported as not certifiable. So is a pair with a grid number past the
    64-bit rational, which the certify program cannot spell.
