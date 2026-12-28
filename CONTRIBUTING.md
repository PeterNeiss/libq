# Contributing

How to build and test the library, what to run before a pull request, and
how the generated files are made. The library needs **GCC 16** in C++26 mode
with static reflection (`-freflection`). An [experimental
Clang](docs/advanced/clang.md) runs the tests too, except those of GCC's tools and messages.

## Build and test

The CMake workflow presets configure, build and test in one step:

```bash
cmake --workflow --preset gcc-debug      # Debug with sanitizers
cmake --workflow --preset gcc-release    # RelWithDebInfo
```

The `gcc-*` presets use the `g++` on the path, which must be GCC 16; the
`gcc16-*` presets name `g++-16`. `cmake --list-presets=workflow` lists them.
GoogleTest is the installed one, or else fetched. Configured by hand:

```bash
cmake -B build -S . -DCMAKE_CXX_COMPILER=g++-16 -DCMAKE_CXX_STANDARD=26
cmake --build build
ctest --test-dir build
```

### Options

| Option | Default | Effect |
|---|---|---|
| `LIBQ_BUILD_TESTS` | `ON` at top level | the tests |
| `LIBQ_BUILD_EXAMPLES` | `ON` at top level | the examples, each also a test |
| `LIBQ_BUILD_TOOLS` | `OFF` | the benchmarks, the perf workload and the targets that regenerate `docs/performance.md` and `docs/accuracy.md` |
| `LIBQ_CERTIFY_FULL` | `OFF` | the certify test checks every pair of `docs/certified.md` (up to 2³² inputs, minutes), not only those up to 2²⁰ |
| `LIBQ_SLOW_TESTS` | `OFF` | the slow tests: the math sweeps over every function on every grid family (two more minutes to compile), and in a Debug build `find_grids`, which reads the examples' math instantiations |
| `LIBQ_PART` | `all` | build one third of the tests and examples, as CI does in parallel jobs: `math` (the math and geometric-algebra tests, accuracy, certify), `tests` (every other test) or `programs` (the examples, the papers' programs and the tests of dynid) |
| `LIBQ_FUZZ` | `OFF` | the property fuzzer (`tests/fuzz.test.cpp`, a minute to compile), and random inputs against MPFR and GMP (`tests/mpfr.test.cpp`, with `libmpfr-dev`), run as tests in an optimized build |
| `LIBQ_PROOFS` | `OFF` | check the Lean proofs (`proofs/check.sh`) as a test; needs elan and a first download of about 2.5 GB ([proofs/README.md](proofs/README.md)) |
| `LIBQ_WARNINGS_AS_ERRORS` | `OFF` | `-Werror` for the tests and examples |
| `LIBQ_MATH_NO_FP` | `OFF` | build without hardware floating point: the math engine's integer path computes every result |
| `LIBQ_FMA` | `ON` | add `-mfma` on x86-64 to everything that links `libq::libq` |
| `LIBQ_INSTALL` | `ON` at top level | install the headers and the files `find_package(libq)` needs |
| `LIBQ_BENCH_CPU` | `3` | the core `libq.perf_report` pins the benchmark to (`taskset -c`; with `LIBQ_BUILD_TOOLS=ON`) |

`LIBQ_FMA` needs a Haswell/Piledriver (2013) or later CPU; turn it
off for older ones. The results do not depend on it, only the speed of the
math functions.

### Test labels

`ctest -L <label>` runs one group:

| Label | Runs |
|---|---|
| `example` | the 47 programs in `examples/` |
| `proposal` | the programs the papers in `docs/proposal/` quote, and that the papers quote them verbatim |
| `paper` | the programs of *int considered harmful* (`docs/int-considered-harmful/`): the `b*` and `m*` ones run, `x01` and `x02` keep their diagnostics (the others only compile) |
| `compile-fail` | `tests/fail/`: ill-formed uses that must keep their diagnostics; each case names the expected message on its first line (`// EXPECT: …`) |
| `fuzz` | the property fuzzer and the comparison with MPFR (with `-DLIBQ_FUZZ=ON`, in an optimized build: `Release`, `RelWithDebInfo`, `MinSizeRel`; the weekly CI run's `release-fuzz`) |
| `differential` | the differential oracle (`tests/differential`, when Python 3 is found), which recomputes arithmetic, stores and conversions exactly in Python |
| `accuracy` | the math accuracy sweep |
| `certify` | the certified math pairs of `docs/certified.md` |
| `proofs` | the Lean proofs of the math engine (with `-DLIBQ_PROOFS=ON`) |
| `tooling` | no pre-C++26 compatibility code or old name came back; every header is in the installed file set; the gdb printers (`tools/gdb`) show what `to_string` prints (where gdb is installed); with `LIBQ_BUILD_TOOLS=ON`, the developer tools in `tools/` still work against the headers (`tools_check`) |
| `perf` | the code generation guard (`tests/perf_codegen.test.cpp`, x86-64): the hot paths stay call-free |

## Before a pull request

1. **Run the configurations CI runs** (`.github/workflows/ci.yml`): Debug with
   sanitizers (`gcc-debug`), Release, `-DLIBQ_MATH_NO_FP=ON`, and Debug with
   `-DLIBQ_WARNINGS_AS_ERRORS=ON`. There must be no warnings.
2. **Update the docs and the changelog.** A user-visible change gets an entry
   under *Unreleased* in [CHANGELOG.md](CHANGELOG.md), and the pages that
   describe it change with it ([below](#documentation)).

CI also builds the tests for 32-bit x86 and with [Clang](docs/advanced/clang.md), without
optimization. A weekly run adds what takes longer: the slow tests, the developer tools, the
full certify run, TSan, the fuzzer, the [regression
gate](#comparing-two-versions-of-the-headers), builds without FMA and on AArch64, and the
optimized ones for 32-bit x86 and with Clang.

### Style

Code is formatted by hand, laid out for the reader; no formatter runs:

- Allman braces: every block brace on its own line (a one-line body such as
  `{ return Raw; }` stays on one line).
- Two-space indentation, namespace bodies included; lines up to about 119
  columns.
- Lines that form a table (aliases, declarations, initializers, calls) are
  aligned in columns.
- Locals are brace-initialized where the initializer already has their type
  (`const auto total{a + b};`); `=` stays where a value converts.
- Comments break at clause and sentence boundaries.

## Header smoke tests

Every header compiles on its own (`all_verify_interface_header_sets`, the
interface header set of the `libq` target). Three translation units check
what the headers promise together:

- `freestanding_smoke`: every header but the text ones, with exceptions off
  and an error handler of its own (`set_error_handler`).
- `nofp_smoke`: every header but the random ones under
  `LIBQ_MATH_NO_FP`, with a poisoned `<cmath>` first on the include path,
  so no floating-point header comes in.
- `fwd_only`: `<q/fwd.hpp>` alone names the types and defines none.

A new header goes into `include/q/CMakeLists.txt` (the `header_set` test fails
without), and a public one into the smoke tests that should see it.

## Developer tools

`tools/` holds the developer tools: the minimax generator, the perf comparison
scripts below, `symbol_lengths.sh` (how long the names of types are, mangled and
printed), `units_compile_time.sh`, `coverage.sh` (the lines of the headers that no
test runs) and the [gdb
printers](docs/advanced/diagnostics.md#values-in-gdb). With `LIBQ_BUILD_TOOLS=ON` the
`tools_check` test keeps them working against the headers.

## Generated files

| File | Made by | Regenerate |
|---|---|---|
| `docs/performance.md` | `libq.bench` | `cmake --build <dir> --target libq.perf_report` (`LIBQ_BUILD_TOOLS=ON`, a Release build) |
| `docs/accuracy.md` | `libq.accuracy` | `cmake --build <dir> --target libq.accuracy_report` (`LIBQ_BUILD_TOOLS=ON`) |
| `docs/certified.md` | `libq.certify` | `cmake --build <dir> --target libq.certify_report` (an optimized build) |
| `include/q/math/detail/minimax.hpp` | Sollya 8.0 | `python3 tools/minimax/gen.py` (about a minute) |
| `include/q/math/detail/tables.hpp` | the integer path's series (`tests/dd_tables.hpp`) | build and run `tools/dd_tables.cpp`, as its first lines say |

The certify test compares every result hash with `docs/certified.md`, so a
change to a math result shows up there;
[advanced/certify.md](docs/advanced/certify.md) explains the tool.

### The instruction-count gate

`tests/check_perf.py` runs the perf workload under cachegrind
and compares its instruction count with `tests/perf_baseline.json`
(needs valgrind and `LIBQ_BUILD_TOOLS=ON`). Instruction counts do not
depend on the machine's load; compare before and after on the same build, or
refresh the baseline with `--update`.

### Comparing two versions of the headers

The scripts in `tools/perf_gate/` compare a change with a
baseline, given as two include dirs (a baseline:
`git archive HEAD include | tar -x -C <dir>`). They need g++-16 (or `$CXX`
for `irgate.sh` and `weekly_gate.sh`), and write to `build/perf-gate/`. Each
script's header says how to call it.

The weekly CI run (`perf-gate` job) runs `weekly_gate.sh` against the commit
in `tools/perf_gate/baseline`, and a failed weekly run opens an issue labelled
`weekly-ci`. To accept a regression, or when the baseline's headers no longer
build the current sources, set that file to a newer commit of main.

| Script | Measures |
|---|---|
| `irgate.sh <a> <b> [<threshold %>]` | the cachegrind instruction count of the perf workload's 24 keys, before and after (needs valgrind); with a threshold it exits 1 when a key grows by more |
| `weekly_gate.sh <a> <b>` | the weekly CI gate: `irgate.sh` at most +1 % per key, and the compile time and peak memory of the units.hpp TUs of `tools/units_compile_time.sh`, the headers of a program with units and printing, and five heavy examples at most +10 % each (needs valgrind and GNU time) |
| `gate.sh <label> <inc>`, `instrdiff.py <a.md> <b.md>` | the benchmark table for one include dir; the rows whose instr/op moved |
| `kern.sh <inc> <kernels.cpp>` | per `k_*` function: hot-path instructions, divisions, stack canary, calls |
| `dyn.sh <inc> <driver.cpp>` | instructions per iteration of a loop, with `perf stat` |
| `matrix.sh <commit>` | a commit's Debug and `LIBQ_MATH_NO_FP` builds and tests, in a separate worktree |
| `perfmap.py inventory \| run [regex] \| report` | every public run-time operation on every grid shape and policy, against an ideal twin (`twins.hpp`): static asm counts and run time; `inventory.cpp` lists the public surface. Links CORE-MATH (`build/core-math-lib/libcoremath.a`) and GMP (`-lgmp`) as references |

## Documentation

The docs have three levels, mapped in [docs/README.md](docs/README.md):
[Getting started](docs/getting-started.md), the everyday guides in `docs/guide/`, and
the details in `docs/advanced/`.

- A fact has one home, and other pages link to it. A guide stays short and links to
  the advanced page for the rest.
- Every C++ block compiles against the current headers, and a value in a
  comment is the value the code produces.
- Links are relative, so they work on GitHub and in a checkout.
- The three draft papers are in `docs/proposal`: `make -C docs/proposal`
  builds them, and `make -C docs/proposal check` checks that their listings
  equal `docs/proposal/examples/*.cpp`.
