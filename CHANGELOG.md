# Changelog

## Unreleased

### Added

- `value_cast<M>(x)` stores a whole multivector into the declared type M and reports what does not fit: a `std::expected`
  with the error of the first part that fails. It takes a flag too, `value_cast<M>(x, clamp)`.

### Changed

- Most stores that 0.19.0 made slower are fast again. In cycles: a `double` to the nearest onto steps of 1e-13 that
  clamps 8 (was 9) or wraps 9 (12), one that clamps onto steps of 1e-17 15 (17), and `+=` on degrees that wrap 2.0
  (2.3). An `int` stays in 32 bits where the grid's values fit them.
- `Q::try_make(q)` of a quantity, and `P::try_make(p)` of a point, do not compile as before, but the message now names
  `value_cast<Q>(q)`. It said that a number alone has no unit.

## 0.19.0 — 2026-12-29

Stores compile faster and to less code, and values past 64 bits divide 1.3 to 2.6 times as fast at `-O2`. `exp`, `log`
and `sqrt` take more multivectors: every element of 3-D space, two rotations in 4-D space, screw motions. Units and
numbers are apart inside the library, and `id` and `dynid` share one set of unit rules.

### Upgrading from 0.18.0

Nothing to change.

### Added

- `math::exp`, `math::log` and `math::sqrt` of a multivector take parts that commute, where one blade commutes with
  every part and is the product of each two others that do: rotations of two planes in 4-D space, a boost with a
  rotation, screw motions, and every element of 3-D space. Each part is correctly rounded. A call takes 1,200 to 3,000
  cycles.
- The operators pass a `std::expected` point on, as they do a quantity: `celsius::try_make(v, si::degree_Celsius) - p`.

### Changed

- The Lean proofs cover every step of `exp`, `log` and `sqrt` of multivectors whose parts anticommute. One bound in
  `exp` was too small to be proved from 6 parts on, though no input is known that exceeds it. It is now the proved one.
- Stores compile faster and to less code. Storing a `double` takes the compiler 5 to 13 times less work for each further
  type, and such stores into 20 wrapping types are 16 KB of code (was 228). The example `money` is 24 % smaller,
  `sensor_fusion` 72 %.
- Some stores run faster, in cycles: a `double` that wraps onto 1/1000 16 (was 23), one onto steps of 1e-17 33 (45), an
  integer onto steps of 60 8 (24), and a number onto a grid that lacks its value, with the error reported, 6 (164).
  Slower: a single `long` that clamps, 4 (3), and a `double` that clamps onto steps of 1e-17, 17 (15).
- Values past 64 bits divide faster. In cycles, optimised with `-O2`: three limbs of 64 bits by two 59 (was 97), four by
  one 45 (89), eight by four 174 (246). At `-O3`, which unrolled more before, up to 25 % less time, and at worst 5 cycles
  more. All widths past four limbs share one function: `circuit` and `solar_system` have 9 % less code. A small program
  that only divides short values has a few KB more.
- `conversion_overflows` and `conversion_rounds` of a `double` onto a grid with steps take 16 to 34 cycles (were 46 to 275).

### Fixed

- `constexpr auto r = math::exp<C>(0.5_q * i + 0.25_q * j)`, a function of a multivector whose coefficients are
  constants, did not compile in constant evaluation.
- Two points in degrees from one origin, `id<"[0..360] [deg] @0">`, did not subtract or compare. `dynid` already did.

## 0.18.0 — 2026-12-28

`dynid` is a number whose type is read at run time, from a configuration file for example, and that behaves as the `id`
of the same text. Geometric algebra computes only the parts that can be other than 0; its quotients, `sandwich`, `exp`,
`log` and `sqrt` run 1.4 to 60 times as fast. `asin`, `acos`, `asinh`, `acosh`, `atanh` and `pow` onto fine notches run
2.4 to 3.3 times as fast. Six errors of `id` in rare stores and quotients are fixed.

### Upgrading from 0.17.0

Only geometric algebra, and code that spells out the type of an exact quotient, may need a change:

- `inverse(x)`, `a / b` and `sandwich(V, x)` return the value itself, no longer a `std::expected`, where the type proves
  the norm other than 0: drop the `*` or `.value()` after it, which does not compile.
- A deduced multivector has no part that can only be 0, so its type and its text are shorter: `v * v` of a constant
  vector is a number, and `v - v` is `multivector<>`. `part(x, u)` reads a missing part as 0, as before. To keep a part,
  name the result's type.
- The deduced type of `x / y` can have a smaller bound on its denominators: `<1024>` where it was `<1048576>`. Stores and
  `auto` are not affected.

### Added

- `<q/dynid.hpp>`: [`dynid`](docs/advanced/dynid.md), a number whose type is an id's text that the program reads at run
  time: `dynid::try_make("[0..300] 1/10 [km/h]", 42.5, si::kilo(si::metre) / si::hour)`. It rounds, clamps, reports,
  converts and computes as that id, in 8 bytes.
- A [reference](docs/reference.md): every public name, one line each. A test compares it with the library by
  reflection.
- How to [precompile the headers](docs/guide/fast-code.md#building), which halves the compile time of a small file.

### Changed

- `math::asin`, `acos`, `asinh`, `acosh`, `atanh` and `pow` of a `double` have a quick kernel each, as `sin`, `exp`
  and `log` have. Onto steps of 2⁻⁴⁸ to 2⁻⁵², in cycles: `asin` 39 (was 92), `acos` 41 (101), `asinh` 46 (140),
  `acosh` 41 (137), `atanh` 36 (115), `pow` 55 (176).
- An exact root or power is recognised under every rounding mode. Under a directed one, in cycles: `hypot(3, 4)` 49
  (was 582), `cbrt(8)` 245 (788), `pow(4, 1.5)` 136 (4,096).
- The Lean proofs cover both: the new kernels' bounds, and that an exact result found in `double`s is the one the
  integer path finds.
- The Lean proofs cover the integer path of `math::exp` of a multivector.
- A multivector result has only parts that can be other than 0: of constants, `(e1 + e2) * (e1 + e2)` is the number 2
  (it had a part 0 e₁e₂), and the polynomial `(1_q + x) * (1_q - x)` is 1 − 1 x². With nothing left the result is the
  zero `multivector<>`, which now also compares with a number. A type you name keeps every part.
- `rotate(R, x)` and `sandwich(V, x)` leave out the parts that cancel for every rotor, and have the range of their
  formula: ±100 per part for a rotor on [-1, 1] and a vector on [-10, 10] (was ±120). `squared_norm(x)` starts at 0, not
  below. `inverse(x)`, `a / b` and `sandwich(V, x)` are plain, not a `std::expected`, where the type proves the norm other
  than 0: `inverse` of a complex number with its real part in [1, 10].
- `sandwich(V, x)` and `a / b` of multivectors divide once, at the end, so their denominators are at most the norm. In
  cycles: `sandwich` of a rotor and a vector 430 (was 25,700), a reflection 240 (1,870), `z / w` 140 (580).
- `math::exp` of a multivector whose blades square to −1 has a quick kernel for fine notches. Onto 2⁻⁵² from inputs on
  1/16384, in cycles: a complex number 62 (was 116), a bivector to a rotor 128 (241), a quaternion 171 (244). The Lean
  proofs cover its bounds.
- `math::log` and `math::sqrt` of a multivector whose blades square to −1 have the same: in cycles, `log` of a complex
  number 79 (was 216) and of a quaternion 160 (386), `sqrt` 99 (195) and 195 (350).
- The type of an exact quotient has a tighter bound on its denominators: between two values on one notch the notch
  cancels, so `x / y` on 1/1024 with |y| ≤ 1 is `<1024>` (was `<1048576>`). The values are the same; more quotients fit
  64-bit fractions, and a chain of them stays narrow.
- Exact fractions compute their gcd without a branch on the values, in half the cycles: a quotient of two values on
  1/2^30 takes 178 (was 668), of two integers up to 1000 82 (146). The instruction count is higher.

### Fixed

- `math::exp` of a multivector did not return where the argument's type reaches results near the largest double (a scalar
  part in ±350 with a hyperbolic one in ±354, or a scalar part up to 708) and the integer path decides: without an FPU,
  and next to a rounding boundary.
- `wrap` onto a range of 2⁶² or more steps stored a wrong value, without an error, from a type with a negative lower
  limit and a finer notch: 1 on `[-1..1] 1/1024` became 0 on `[0..18446744073709551615]`.
- `wrap` of an integer near ±2⁶³ onto a notch of 1/n stored a wrong value where `n − Lower` passes 64 bits.
- `wrap` of a far value onto a continuous grid with bounded denominators folds; it reported `overflow`.
- `x /= y` under a rounding mode rounded twice on grids whose steps are not the integers or the multiples of the notch:
  10 / 4 onto `[0..100] 2 round_half_away` gave 4 (by way of 3), and is 2.
- `0_q % x` aborted for an `x` on a grid past 64 bits.
- A store of a whole-number type into steps so fine that the range counts past 64 bits did not compile:
  `id<"[-1..1] 1e-18 clamp">::try_make(n)` for an `n` on `[0..100]`.

## 0.17.0 — 2026-12-27

Faster math: `sqrt` costs what `std::sqrt` costs, and `log`, `log2`, `log10`, `exp2` and
`tan` onto fine notches take a quarter to half the time they took. `<q/math.hpp>` compiles in less
than half the instructions. No result changes.

### Upgrading from 0.16.0

Nothing to change.

### Added

- A page on [what may change between releases](docs/stability.md), and how to write code that an upgrade does not
  disturb.

### Changed

- A math function under a directed mode (`round_floor`, `round_ceil`, `round_toward_zero`) returns
  the usual exact results at once: at 0 and 1, such as `sin(0)`, `exp(0)` and `log(1)`, in 2 to 30
  cycles (was 140 to 480); a power, such as `log2(8)`, `log10(100)` and `exp2(3)`, in 45 to 90 (was
  700 to 760); and a multiple of 30° or 45°.
- `math::sqrt` costs what `std::sqrt` costs, 6 cycles, also onto a step of 2⁻⁵¹ (was 22). It decides
  every input in integers, squares and midpoints too, which took 200 to 260.
- `math::log`, `log2`, `log10`, `exp2` and `tan` of a `double` have a quick kernel each, as `sin`, `exp` and `atan`
  have, and the Lean proofs cover them. Onto steps of 2⁻⁴⁸ to 2⁻⁵⁰, in cycles: `log` 22 (was 63), `log2` 25 (84),
  `log10` 25 (83), `exp2` 18 (65), `tan` 43 (89).
- A type whose every value is a `double` is read as one. Types up to 3 bits below that limit were not, so
  `math::log` of `id<"[1/1024..1024] 0x1p-40">` took the slower path.
- The Lean proofs cover `units::power_sum`, the sum of two levels.
- `<q/math.hpp>` takes less than half the compiler instructions, 6.0 billion (0.16.0: 13.6), and a program with
  many `math::` functions is back at what it took with 0.15.0. Since 0.16.0 each program that includes the header
  computed the kernels' tables, used or not. The largest ones are written out now, so `atan` and `asin` also take a
  fifth less than with 0.15.0.

## 0.16.0 — 2026-12-26

As fast as careful code: stores, products and quotients cost what a hand-written version with
the same checks and the same rounding costs. Math functions onto fine notches take a third to
half the time they took, of an angle in degrees or turns down to a tenth. The results are the
same, and the Lean proofs cover the new paths.

A signed Q format's raw is its two's complement word now, so an existing buffer of Q15 samples
can be viewed as it is.

### Upgrading from 0.15.0

Look at code that reads `raw()` or calls `from_raw` on a type with values below 0 and a notch
other than 1, such as `id<"[-1..1) 1/32768">`:

| Before: an index from the lower limit | Now: value/notch |
|---|---|
| `x.raw()` of −1 is 0, of 0 is 32768 | `x.raw()` of −1 is −32768, of 0 is 0 |
| `std::uint16_t` | `std::int16_t` |

`step()` and `from_step(i)` still count from the lower limit, and are what code wants that needs
an index. Raws that 0.15.0 wrote are read back by `from_step`.

A `mul<Out>`, `div<Out>` or `x.to<T>(mode)` whose every rounded result fits returns the value
itself, no longer a `std::expected`: drop the `*` or `.value()` after it, which does not
compile.

### Added

- The library compiles with a second compiler, an experimental Clang with C++26
  reflection ([building with Clang](docs/advanced/clang.md)). Every certified math pair
  has the same hash as with GCC.
- `value_cast<Q>(q)` takes a quantity type across a factor of π too: degrees into
  `id<"[-7..7] 0x1p-40 [rad] round_half_away">`.
- A page on [converting older software](docs/advanced/porting.md): what five ports taught.
- `parse<T>(text)` of a `std::string_view` or `std::string` needs only `<q/id.hpp>`, and
  `abs(x)` without its namespace says where the function is.

### Changed

- **The raw of a signed Q format is its two's complement word.** A lattice through 0 with
  values below 0 stores value/notch, as whole numbers always did, where that needs no wider
  type than an index: `id<"[-1..1) 1/32768">` is an `int16_t` with the bits of a Q15, so an
  existing buffer can be viewed with `raw_accessor`. It was an unsigned index from the lower
  limit. Code that reads `raw()` or calls `from_raw` on such a type sees other numbers;
  `step()` and `from_step(i)` still count from the lower limit. Sizes do not change.
- The proof that a store fits counts the rounding in, as the store always did: every value of
  `[0..9.5] 1/2` fits `[0..9] round_floor`, so the store compiles without a channel. For the
  same reason `mul<Out>`, `div<Out>` and `x.to<T>(mode)` return a plain value, not a
  `std::expected`, where every rounded result fits: `id<"[0..255.5] 1/2">` to `std::uint8_t`
  under `round_floor`.
- **Stores, products and quotients cost what careful hand-written code costs**, with the same
  results as before. They run in the narrowest integers that hold their values, without a
  branch, so loops over them vectorize. Cycles per element:

  | | 0.15.0 | Now | By hand |
  |---|---|---|---|
  | Q15 product, to the nearest | 8.6 | 0.8 | 0.8 |
  | product on 1/1000, to the nearest | 4.0 | 1.3 | 1.3 |
  | quotient onto 1/1024 | 10 | 2.0 | 2.0 |
  | sum of two `int16_t`, clamped | 2.0 | 0.7 | 0.6 |
  | product of two 2⁻⁵⁰ grids | 671 | 4.1 | 4.0 |
  | sign of a sum of two 64-bit integers | 144 | 3.7 | 3.5 |
  | `double` onto 1/100 | 7.7 | 5.0 | 5.6 |
  | sum of two `int16_t`, checked into an `error_set` | 2.0 | 1.2 | 1.3 |

  [How close to native speed](docs/advanced/native-speed.md) has the whole comparison, and
  the hard reasons why some of it cannot be free.
- `math::sin`, `cos`, `exp` and `atan` onto fine notches take a third to half the time for an
  input that is a `double` exactly, with the same results: onto 2⁻⁵², `sin` 23 cycles (was 49),
  `exp` 19 (50) and `atan` 26 (75). It holds down to about 2⁻⁵⁸, for `atan` 2⁻⁶⁵. Lean proofs
  cover the new kernels.
- A math function that clamps (`math::sin<id<"[-1/2..1/2] 0x1p-52 round_half_away|clamp">>(x)`)
  decides a result far past an end at once, on notches finer than about 2⁻⁴⁶: 24 cycles on
  average (was 592).
- For these kernels, a program with many `math::` functions takes about 15 % more compiler
  instructions than with 0.15.0. Other programs compile as before.
- Integers past 64 bits stay integers, of up to 256 bits, and no longer become fractions: a
  16.16 quotient takes 24 instructions (was 857), a store of 1/10000 steps times 2⁻⁵⁰ ones
  20 (1015), and a `double` that wraps around 78 (1961). A quotient restores its sign without
  a branch, so signs at random cost nothing. A sum `a + r * t` with decimal constants, whose
  lattice misses 0, takes a multiplication where it took a loop of divisions, and `+=` onto an
  `unsafe` 64-bit type stays in 64 bits.
- `math::sin` and `cos` of an angle in turns or degrees, onto notches past a `double`'s, have
  the fast path that radians had: onto 2⁻⁵⁰, 62 cycles (was 470). So have `math::tan`,
  `asin`, `acos`, `atan` and `atan2` into turns or degrees, and `value_cast` across π. Onto
  2⁻⁵²: `tan` 138 cycles (was 1078), `asin` 130 (1737), `atan` 102 (987), degrees to radians
  33 (221). The arcs into coarse notches are fast too where the argument is no `double`
  exactly: `atan` onto 2⁻²⁰ degrees 52 (629). Lean proofs cover all of it.
- A `double` onto a decimal grid finer than about 2⁻⁵¹ takes 15 cycles (was 690):
  `[-50..50] 1e-17`.

### Fixed

- `math::tan` of degrees or turns: the integer path, which runs without an FPU and at compile
  time, could take its best guess for a large result on a coarse notch next to a midpoint. Its
  last step now goes as deep as the fast path decides.
- `values<T>` of whole numbers below 0 (`[-5..6]`) compiles.
- `mul<Q>` and `div<Q>` of an angle and a number: a number times an angle is an angle.
- `libq::libq` passes its compiler options to C++ files only, so a target may have C files too.
- A double below about 1e-300 stored into a grid past double's own precision
  (`[-4000000000..4000000000] 1/1000003`): without a rounding mode it could come out as an
  end of the grid or as `overflow`. It is `rounding_error`, like any other value between
  two notches.
- The least doubles stored with `round_ceil` or `round_floor` onto a notch of 2, 4, 8, …:
  5e-324 rounded up onto `[-64..64] 4` gave 0. It is 4.

## 0.15.0 — 2026-12-24

One way to write each thing: a flag is always an argument, `x.with(clamp) = v` and
`math::exp(x, round_floor)`, and replaces the type's own flag of its kind in every form.
The second spellings of the operators are gone. This release changes names: the tables
below list each old spelling with its new one.

Points (a temperature, a level from a reference) store, report, clamp and iterate as
quantities do, and the limits of a quantity type carry its unit.

Programs compile faster: `<q/units.hpp>` alone takes about 20 % fewer compiler
instructions.

### Upgrading from 0.14.0

A flag is always an argument now, as in `T{v, clamp}` and `div(a, b, round_floor)`. The old
spellings do not compile, with a message that names the new one:

| Before | Now |
|---|---|
| `T::try_make<clamp>(v)`, `Q::try_make<clamp>(v, u)` | `T::try_make(v, clamp)`, `Q::try_make(v, u, clamp)` |
| `x.with<clamp>() = v` | `x.with(clamp) = v` |
| `x.on_error<round_floor>(ec) = v` | `x.on_error(ec, round_floor) = v` |
| `x.to<int, round_floor>()`, `to<int, round_floor>(x)` | `x.to<int>(round_floor)`, `to<int>(x, round_floor)` |
| `parse<T, clamp>(text)` | `parse<T>(text, clamp)` |
| `math::exp<round_floor>(x)`, `math::sin<per<1000>, round_floor, clamp>(x)` | `math::exp(x, round_floor)`, `math::sin<per<1000>>(x, round_floor \| clamp)` |
| `to_level<Out, clamp>(x)`, `to_linear`, `power_sum` | `to_level<Out>(x, clamp)` |
| flags in a template parameter `F` | `make_policy<F>()` as the argument |

These names are gone, each for the spelling beside it:

| Before | Now |
|---|---|
| `add(a, b)`, `sub(a, b)`, `mul(a, b)`, `add_all(a, b, c)`, `mul_all(a, b, c)` | `a + b`, `a - b`, `a * b`, `a + b + c`, `a * b * c`. `mul<Out>`, `div`, `mod` and `divmod` stay |
| `common_num_t<A, B>` | `std::common_type_t<A, B>` |
| `p.in(u)` of a point, which kept its origin (20 ℃ `.in(si::kelvin)` read 20 K) | `p.point_in(u)`, from `u`'s own origin: 293.15 K |
| `exact_cast<T>(v)`, `v.to<int>()` where no value of `v`'s type can fit (`exact_cast<T>(2.5_q)` onto integers): always an error at run time | does not compile |
| `T{'5'}`, `x == true`, a character or a `bool` where a number is stored or compared | an integer: `T{c - '0'}`, `T{b ? 1 : 0}` |
| `base_dimension_def`, `basis_product`, `basis_rule`, `kind_expr`, `kind_factor`, `symbol_text`, `unit_atom`, `reference_key`, `mag_t`, `kind_ref` | in `q::detail`: no program needs to name them |

### Added

- `sum<T>(range, clamp)`, `sum<T>(m, clamp)` of an mdspan, `value_cast<Q>(q, clamp)` and a
  math function onto a named output, `math::exp<Out>(x, round_floor)`, take flags for
  their store too.
- A point (a temperature, a level from a reference) stores as a quantity does:
  `P::try_make(v, u)` for a run-time number, `p.with(clamp) = p2`, `p.on_error(ec)`,
  `p.on_clamp(f)` and `p.on_wrap(f)`, `P{p2, clamp}`, `exact_cast<P>(p2)` and
  `value_cast<P>(p2)`. `min`, `max`, `midpoint`, `lerp`, `values`, `cursor`, `++`,
  `uniform`, `std::hash` and the `conversion_*` tests take points too.
- `lower_of`, `upper_of` and `notch_of` of a quantity type are quantities (100 m), of a
  point type its limits as points (60 ℃) and its notch as a difference. `q.step()`,
  `Q::from_step(i)`, `step_count_of<Q>` and `step_t<Q>` work as on a num, and a
  quantity has `%=`.
- `T::try_make(h)` and `x.on_error(ec) = h` take a num on a finer notch and report a value
  between the notches as `rounding_error`; they needed a rounding mode or `exact_cast`.
  Quantities, points and `value_cast` do the same. A store that can never succeed still does
  not compile, and the message says so.
- A cursor over a quantity or a point is an iterator with `end(t)` as its sentinel, as one
  over a num is: `std::ranges::subrange{t, end(t)}`.

### Fixed

- A flag named for one store replaces the type's own of its kind in every form, as the
  docs say: on a `round_floor` type `x.with(round_ceil) = 3.5` stored 3 and stores 4
  now, and `T::try_make(12, wrap)` on a clamping type clamped. `try_make`, `with`,
  `on_error` and `parse` combined the two sets; the constructor `T{v, round_ceil}` was
  right.
- `std::numeric_limits` of a point was the unspecialised template, so `max()` and
  `lowest()` of −40 … 60 ℃ were both 0 ℃. They are 60 ℃ and −40 ℃.
- `has_flag(p, checked)` was true for every policy, `unsafe` ones included. It is true
  for a policy without `unsafe`.
- `%`, `mod`, `divmod` and `%=` take a constant on fractional grids: `x % 5_q` of an
  `id<"[0..100] 1/2">`, `7.5_q % 2_q`. It compiled only where both sides were whole numbers.
- `policy_of` of a quantity or a point was always empty, whatever its flags. It is the
  policy of its number.

### Changed

- The documentation is a quarter shorter, and each fact has one home. Levels (dB, dBm,
  octaves) have [a page of their own](docs/advanced/levels.md). Corrected: a type's
  rounding mode never rounds a `/` or a `%`, only the store of the result.
- Including the headers costs less: `<q/units.hpp>` alone takes about 20 % fewer compiler
  instructions, and `<q/units/constants.hpp>` on top of it about 35 % fewer. The catalog's
  lookup table is written out instead of found by a walk over its namespaces, the constants
  that follow from the SI's defining ones are written as their exact values (each formula
  is checked in `tests/units_catalog.test.cpp`), and the quotient of two dimensions is
  formed in one step. Same units, values and types.
- Programs that use the math functions or geometric algebra compile faster too: together
  with the headers, audio_math and moon_rocket take 13 and 15 % fewer compiler
  instructions, quaternions and geometric_algebra 12 and 14 %, and all 46 examples 9 %.
  The math engine's rarely reached general steps are compiled for size (not under
  `LIBQ_MATH_NO_FP`), its series lengths and small grid numbers are computed with less
  work, and a product of multivectors adds each blade's products once instead of forming
  a sum per product. Same results and types.
- Every num type costs the compiler less, and `<q/id.hpp>` no longer includes
  `<functional>` and `<atomic>`: small programs take 3 to 5 % fewer compiler instructions
  again, all 46 examples 2 %. A type checks its key and grid as values and forms the
  messages only when one is wrong; the messages are the same. A program that used
  `<functional>` or `<atomic>` through libq includes them itself now.

## 0.14.0 — 2026-12-20

The Lean proofs that every build stores the same result cover all 23 functions of
the math engine now: `tan`, `pow`, `pow_base`, the roots, the arcs and the inverse
hyperbolics joined the others, and so did `sin`, `cos`, `tan` and `value_cast` of
angles in degrees or turns and the arcs into them. The double-double tier takes its
error bounds from the proofs, up to 2.2 times smaller than before, so it decides more
results alone: `atan` onto 2⁻⁶⁶ takes 24 ns instead of 44, `asin` 38 instead of 65,
with the same results.

Math results next to a rational value, a pole or a large exponent are rounded the
right way: `atan` of 10⁻³⁰ under `round_ceil` gave 0, and `tan` next to a pole gave
0 where it should clamp or report.

The weekly CI run tests AArch64, x86-64 without FMA and 32-bit x86 too, each against
the hashes of `docs/certified.md`, and all three store the same bits. On a target
without `__int128` math constants onto a few hundred bits compile now.

### Upgrading from 0.13.0

Nothing to change: no name or signature changed. Results differ only where 0.13.0
rounded wrongly (see *Fixed*).

### Changed

- The logarithms' tables build about four times faster at compile time, and ten times
  for outputs or inputs of several hundred bits. Same results.
- The Lean proofs that every build stores the same result cover `tan`, `pow`,
  `pow_base`, `sqrt`, `cbrt`, `hypot`, `asinh`, `acosh`, `atanh`, `atan`, `atan2`, `asin` and
  `acos` too, `sin`, `cos`, `tan` and `value_cast` of angles in degrees or turns, and `asin`,
  `acos`, `atan` and `atan2` into such units.
- `asinh` and `acosh` on the double-double tier add their argument's two parts with
  `two_sum`: `fast_two_sum` relied on ties rounding to even next to a power of two.
  `asinh` takes about 0.5 ns more there, `acosh` the same.
- The double-double tier's lean kernels reach one more bit of output: their error bounds
  are now the ones the Lean proofs show, up to 1.6 times smaller. Onto that bit `sin`,
  `cos`, `tan`, `exp`, `exp2`, `sinh`, `cosh`, `tanh`, `log2`, `pow_base`, `atan` and
  `atan2` are 12–43 % faster (`atan` onto 2⁻⁶⁵ takes 28 ns, was 43). Same results.
- `asinh`, `acosh`, `atanh`, `atan` and `atan2` next to 0 run their last, deepest step
  with the bits of the input's denominator alone (and of `atan2`'s x's magnitude), as
  their proofs need: on an input grid of wide range it is up to a quarter faster, or not
  needed at all, and such a call compiles up to 10 % faster. Same results.
- `atan` and `atan2` on the double tier take no branch that depends on the input: 7–15 %
  faster onto notches down to 2⁻⁴⁶, on inputs in random order. On inputs in order, whose
  branches the processor predicts, they take 5–10 % more instructions
  ([performance](docs/performance.md)). Same results.
- `atan` and `atan2` on the double-double tier reduce their argument in steps of 1/64, not
  1/32, so their lean kernel reaches three more bits of output: 13–50 % faster onto 2⁻⁶⁴ to
  2⁻⁶⁸ (`atan` onto 2⁻⁶⁶ takes 24 ns, was 44). A file that calls them compiles about 0.15 s
  longer, for the larger table. Same results.
- The double-double tier's full kernels and `cbrt`'s lean one take their error bounds from
  the Lean proofs too, up to 1.8 times smaller: fewer results fall to the integer path onto
  the finest notches, up to 6 % faster there (`cbrt` onto 2⁻⁶⁴ 7 %). Same results.
- `asin` and `acos` on the double-double tier take the tail of their lean kernel's series in
  one fma, after its small parts: one rounding at the tail's size, not four. The error bound
  is 2.2 times smaller (5.35·10⁻²², as the Lean proof shows), so the lean kernel reaches one
  more bit of output: `asin` onto 2⁻⁶⁶ takes 38 ns, was 65; `acos` onto 2⁻⁶⁵ 35 ns, was 63;
  both are 8–11 % faster one notch coarser. Same results.
- The full atan kernel's series is two terms shorter (its argument is within 1/128 now, so
  the rest stays below 10⁻³⁷): `atan`, `atan2`, `asin` and `acos` are 3–5 % faster onto the
  notches it takes. Same results.
- The weekly CI run tests three more platforms, each against the hashes of
  `docs/certified.md`: x86-64 without FMA (`-DLIBQ_FMA=OFF`), AArch64, and 32-bit x86
  on SSE2, which has no `__int128`.

### Fixed

- Math results next to a rational value are rounded the right way however near they are.
  `atan` of 10⁻³⁰ under `round_ceil` gave 0, not one notch, and `log2(8 + 10⁻³⁰)` under
  `round_floor` gave the notch below 3: past four times the output's bits the engine
  stored its last approximation. `tan`, `atan`, `asin`, `acos`, `asinh`, `acosh`, `atanh`,
  `atan2`, `log`, `log2`, `log10`, `sqrt`, `cbrt`, `hypot`, `pow` and `pow_base`, and the
  functions of units across π, now run once more with the bits that the input's grid
  calls for, as `sin`, `exp` and `tanh` did.
- `tan` next to a pole gave 0 where the result lies past the output's range: it clamps or
  reports now. And `tan` onto a notch finer than about 2⁻¹⁰⁰⁰ compiles.
- A math function of an input grid with small values alone and a fine notch
  (`[1e-25..1e-20]` by 1e-25) computed with a cut-off denominator at compile time and
  under `LIBQ_MATH_NO_FP` (`sqrt` of 4·10⁻²² gave 5·10⁻⁸). So did the exact arithmetic of
  nums from about 10⁻⁸⁰ down: a constant in range was refused.
- `tan` and `atanh` next to a pole and `pow` with an exponent past 2⁴⁰, of an input that is
  no exact double and onto a very coarse output, could differ between run time and a
  constant expression (`pow` of 1 + 3.3·10⁻¹⁶ to 5.4·10¹⁶ onto a notch of 5·10⁷ gave 0 at
  run time): the double tier's error bound held to the first order alone. It leaves those
  calls to the other paths.
- `to<double>()` of a grid that reaches near ±2⁶³ compiles.
- On a target without `unsigned __int128` (32-bit x86, for one) math constants and
  functions onto outputs of several hundred bits did not compile: the division of two
  64-bit words by one took 64 steps a call and ran out of GCC's constexpr operation limit.
  It divides by 32-bit digits now (Knuth's algorithm D), and every 64-bit build checks
  that path against the native 128-bit one.
- The error bound of the logarithm inside `pow` and `cbrt` on the double tier left out one
  rounding: it was 8 % too small. The decision's margin covered it, so no result was wrong.

## 0.13.0 — 2026-12-15

The library is libq, the quantity library, named the way libm is the math
library. Its namespace is `q` (`q::id<"[0..100] clamp">`, `q::units`,
`q::math`), its headers are `<q/…>` with the number in `<q/id.hpp>`, and its
macros and CMake options start with `LIBQ_`. An id without a unit is called a
*num*, and the names built on the old noun follow it: `num_like`,
`num_range`, `num_assignable`, `common_num_t`. The repository moves to
github.com/PeterNeiss/libq.

**An installed 0.12.0 does not compile**, because two headers were missing from
its file set. 0.13.0 installs all of them, and a test compares the list.

The math functions are faster, with the same results but for the fixes below: fine
outputs (notches past 2^-52 or 10^-15) take a fast path instead of the exact engine
(`sin` onto 2^-60 180 → 22 ns), and so do `tan` of an angle in degrees and the `log`
and `sqrt` of a multivector. For `sin`, `cos`, `sinh`, `cosh`, `tanh`, the
exponentials and the logarithms, Lean proofs show that every build stores the same
result. Reading a quantity with its unit takes nanoseconds instead of microseconds.

Compile times fall too, on the same machine: `units.hpp` 1.7 → 1.15 s, 200
quantity expressions 10.2 → 9.2 s, `examples/rsa.cpp` 18 → 7 s.

New are levels (dB, dBm, octaves: `<q/units/levels.hpp>`), `q::error_set` for
checked loops that vectorize, and gdb printers that show a num as its value.

### Upgrading from 0.12.0

- The library is renamed:

  | Before | Now |
  |---|---|
  | `namespace ins`, `ins::units`, `ins::math`, … | `namespace q`, `q::units`, `q::math`, … |
  | `#include <inside/inside.hpp>` | `#include <q/id.hpp>` |
  | `#include <inside/inside/…>` | `#include <q/id/…>` |
  | `#include <inside/units.hpp>`, `<inside/math.hpp>`, `<inside/fwd.hpp>`, … | `#include <q/units.hpp>`, `<q/math.hpp>`, `<q/fwd.hpp>`, … |
  | macros and CMake options `INSIDE_…` | `LIBQ_…` (`LIBQ_MATH_NO_FP`, `LIBQ_FMA`, `LIBQ_INSTALL`, …) |
  | CMake: `find_package(inside)`, `inside::inside`, the targets `inside.tests.*`, `inside.perf_report`, … | `find_package(libq)`, `libq::libq`, `libq.tests.*`, `libq.perf_report`, … |
  | `insidable`, `inside_range`, `inside_assignable`, `common_inside_t` | `num_like`, `num_range`, `num_assignable`, `common_num_t` |
  | diagnostics `inside: …`, the error handler's `ins: <message>` | `libq: …`, `libq: <message>` |

  For a code base:

  ```bash
  sed -i -E 's/\bins::/q::/g; s/\bnamespace ins\b/namespace q/g;
    s#<inside/inside\.hpp>#<q/id.hpp>#g; s#<inside/inside/#<q/id/#g; s#<inside/#<q/#g;
    s/INSIDE_/LIBQ_/g; s/\binsidable\b/num_like/g; s/\binside_range\b/num_range/g;
    s/\binside_assignable\b/num_assignable/g; s/\bcommon_inside_t\b/common_num_t/g' \
    $(git ls-files '*.cpp' '*.hpp')
  sed -i -E 's/\binside::inside\b/libq::libq/g; s/find_package\(inside\b/find_package(libq/g;
    s/INSIDE_/LIBQ_/g' $(git ls-files '*CMakeLists.txt' '*.cmake')
  ```

- A name `q` of your own at namespace scope (a helper function `q(n, d)`, a
  variable) is ambiguous with the namespace where both are visible: rename it.
  A local variable `q` is fine.
- `<q/units.hpp>` no longer has the international units or the SI 2019
  defining constants' units. Include `<q/units/international.hpp>` for
  `international::` (yd, ft, in, mi, nmi, lb, oz, lbf, kn, ℉, and their
  symbols in a quantity's text), and `<q/units/constants.hpp>` for `si2019::`
  (c, h, e, k, N_A, g₀, …, and their symbols `c_0`, `h_P`, …). `units.hpp`
  compiles in 1.2 s instead of 1.9 s.

### Changed

- The catalog gives each unit by its magnitude and its kind or dimension
  (`unit_def{"N", isq::force}`), and a derived constant by its formula on the
  defining constants' magnitudes and dimensions, instead of by other units
  (`si::kilogram * si::metre / square(si::second)`): that formed a unit type and
  read its text back for each step. The units are the same, field for field
  (`tests/units_catalog.test.cpp` defines each the old way and compares);
  `units/constants.hpp` compiles in 2.3 s instead of 3.0 s. `unit_def` and
  `origin_def` have the constructors for that form: a magnitude and a dimension,
  an absolute origin and an offset.

- Compiles take about a quarter less time and a third less memory: the 46
  examples 313 s → 238 s of CPU, the largest translation unit 1.33 GB →
  0.9 GB.
  - `<q/math.hpp>` no longer computes π's bounds for `tan` in every
    translation unit; they are literals now, checked against the computed
    ones by a test (the header alone 2.4 s → 0.7 s).
  - A number past 64 bits (a literal, an id's text, grid arithmetic) is no
    longer interned at each step of reading or reducing it
    (`examples/rsa.cpp` 21 s → 7.6 s, 1.33 GB → 0.61 GB).
  - A quantity's unit symbol is written while compiling, so a translation
    unit that prints quantities holds 10–18 % less code.
- A result that reflection or interning computes while compiling (a unit's
  dimension and magnitude, why two quantities do not add, a result type's key,
  a big grid's step count) is kept in a `static constexpr` variable: GCC keeps
  no such call's result and computed it again at every use. Small in a whole
  `-O2` compile: the 46 examples 232 s → 230 s of CPU, `quaternions` and `rsa`
  2–4 % in the best of three, 200 quantity expressions 10.7 s → 10.2 s.
- Faster at run time (perfmap's instruction counts):
  - an integer stored onto a grid whose limits are no integers
    (`formats::uq8_8`, `[0..1) 1/4`) is two compares and a shift (60
    instructions and 4 calls before, under `unsafe` too);
  - `to_string` of a quantity 715 → 264 instructions; `std::format` of a
    num that is no integer 7–14 % fewer;
  - `parse` 37 instructions fewer: its plain-decimal fast path is always
    inline;
  - `parse<Q>` of a quantity with its unit: in its own unit ("12.345 km/h")
    6.1 µs → 17 ns, in another one (m/s into km/h) 5.6 µs → 94 ns. The
    factor and the number are read in one limb where they fit, instead of the
    width every readable unit could need, and their product is stored as a
    64-bit rational where it is one; a symbol is looked up among the units
    that end in its last byte (an index of each set of readable units) and
    compared where its length fits; and a number in the quantity's own unit
    (in unit one, or in a unit named in code that converts by a factor of 1)
    needs no lookup and is read by the num's parser. The error codes are the
    same as before.
  - a math function with a result finer than 2^-52 or 10^-15, or an input of
    more than 53 bits, has the double-double tier too: a result of up to 2^94
    notches from 0 (was 2^62 and no finer than 2^-52), an input of up to 2^126.
    Onto 2^-60 from 2^-60, `sin` 180 → 22 ns, `sqrt` 234 → 16 ns, `pow` 680 →
    53 ns; onto 2^-64, `sin` 360 → 20 ns, `exp` 340 → 17 ns; onto 2^-80, `sin`
    380 → 37 ns, `atan` 400 → 58 ns. The results are the same;
  - the tier's bounds are all proved, at about 2^-100 (the full kernels' were
    measured, and taken as 2^-88), and an input of more than 53 bits on a binary
    notch is read without a division (`sin` onto 2^-52 from 2^-52: 21 → 16 ns;
    `pow` onto 2^-52: 41 → 34 ns);
  - every function of the double-double tier is faster. Onto 2^-52: `cbrt` 30 →
    13 ns, `asin` and `acos` 43–47 → 19 ns, `sqrt` 8.1 → 4.9 ns, `atan2` 29 →
    20 ns, `atan` 23 → 16 ns, `asinh` and `acosh` 39 → 27 ns, `hypot` 13 → 9 ns,
    `sin` 14 → 10.5 ns, `log` 15 → 13 ns, the others 4–9%; next to the C
    library's functions they take 1.1 to 3.2 times as long. `cbrt` costs 0.2 s
    more compile time where it is used. The results are the same;
  - a math function rounds as fast in a directed mode (`round_floor`, …) as to
    nearest: `sinh` onto 2^-20 9.0 → 6.3 ns;
  - a math function's result on a notch past 64 bits (2^-96, 10^-27) is rounded
    by a shift, as on a coarser one, instead of by a division of wide
    fractions;
  - the exact engine, which computes every result the faster tiers leave, is
    faster: its series multiply without shifts and signs, a binary input is read
    without a division, and `atan` divides once instead of twice. Onto 2^-96,
    `sin` 187 → 124 ns, `exp` 153 → 110 ns, `atan` 205 → 128 ns. The results are
    the same;
  - `tan` of an angle in a unit with a factor of π (°, a turn) has a double
    tier, as `sin` and `cos` have: the angle is reduced exactly in 64-bit
    integers, and the exact engine runs only where the double's interval
    leaves the rounding open (onto a 2^-20 grid: 120 → 6.3 ns).
  - `log` and `sqrt` of a multivector have double and double-double tiers, as
    `exp` has (a complex number onto a 2^-20 grid: log 1.7 µs → 14 ns, sqrt
    1.8 µs → 9 ns). The results are the same.
  - `exp`, `log` and `sqrt` of a multivector take the double-double tier for
    parts of up to 2^94 notches from 0, as a number's do: a rotor's `exp` onto
    2^-64 3.6 µs → 76 ns, a complex number's `log` 2.0 µs → 87 ns, its `sqrt`
    2.3 µs → 73 ns, and onto 2^-60 `exp` and `log` are 10–30% faster.
- Checked loops (measured: docs/performance.md, the paper's p02 and p03):
  - `q::sum` vectorizes at `-O2` too: it adds runs of 64 elements, a loop of
    known length (a checked sum of 1000 `u32`: 0.214 → 0.069 ns per element at
    `-O2`, 0.054 → 0.026 at `-O3`);
  - a sum of two integers within 31 bits adds in `int32` instead of `int64`, so
    a checked store after it needs no widening: the paper's p02 checked loop
    0.62 → 0.54 ns per element, 98.7 % of a hand-written checked struct (was
    85 %); instruction counts elsewhere unchanged (irgate);
  - a checked compound op (`acc.on_error(ec) += v`) records its failure into
    the `error&` out of line, so GCC no longer turns the record into a `cmov`
    chain at `-O3`: a checked running total 0.69 → 0.22 ns per element at
    `-O3` (the bench's checked accumulate 15.6 → 24.6 % of native). It stays
    scalar, whichever channel: whether a step fails depends on the steps
    before it. `q::sum`, which checks the total, is the fast checked sum.
- `q::error_set`: a channel that keeps each error code that occurred, not their
  order (`x.on_error(set) = v`, `make_policy<F>(set)`, `contains`, `empty`).
  A store onto an integer grid records into it without a branch (its value a
  select, the failure one bit), so an element-wise checked loop vectorizes
  where the compiler sees the arrays apart (`-O3`, or `-O2` without possible
  aliasing): `c[i].on_error(set) = a[i] + b[i]` onto `[0, 200]` takes 0.20 ns
  per element against 0.32 into an `error&`. In a loop that stays scalar, the
  `error&` is faster; a compound op records behind a branch, as an `error&`
  does.
- Levels, `<q/units/levels.hpp>` (opt-in, ISO 80000-3): a power level and a
  field level in dB and B, a logarithmic frequency range in oct, st and cent,
  and reference levels as points (dBW, dBm; dBV, dBmV, dBµV; dBSPL).
  `to_linear<Out>(L)` (10^(L / 10 dB) of a power level, 10^(L / 20 dB) of a
  field level, a reference level's quantity), `to_level<Out>(x)` and
  `power_sum<Out>(a, b)` (two incoherent sources) each round once onto Out.
  A level is no plain number, and a power level does not convert into a field
  level. Left out, as they do not convert exactly: the neper, the decade, dBu.
  The examples that defined their own dB and octave use the catalog's.
- A quantity's text no longer reads a unit whose kind is a sibling of the
  target's: "-6 dBm" (a power level) is `incompatible_unit` for a field level,
  as storing one is. A unit of a parent or child kind still reads (a metre
  into a height).
- A unit's text is read at compile time in a third of the operations (the
  syntax tells an ASCII character from a superscript at once), so code that
  names many unit types compiles faster.
- The benchmarks (`libq.bench`, docs/performance.md, tools/perf_gate) are
  measured by a harness of the repository's own, tests/bench_harness.hpp,
  instead of nanobench: the same method (11 epochs of about 1 ms, medians,
  the loop and the counter reads taken off), with no download. Its `instr/op`
  column counts the call alone; nanobench's `ins/op` took off one instruction
  of the two the loop costs, so small rows read one or two instructions lower.
  `tools/perf_gate/insdiff.py` is `instrdiff.py`.
- The developer tools work against the headers again (perfmap, its inventory
  and twins, `matrix.sh`, `irgate.sh` with all 14 workload keys,
  `symbol_lengths.sh`), and the weekly CI run keeps them so: its release
  configuration builds with `LIBQ_BUILD_TOOLS=ON` and runs the new
  `tools_check` test.
  `tools/convert_ids.py` and `convert_ids_symbols.cpp` are gone: they rewrote
  0.11 spellings, and the v0.12.0 tag keeps them.
- The weekly CI run gates performance against a committed baseline
  (`tools/perf_gate/baseline`, a commit): `tools/perf_gate/weekly_gate.sh`
  fails when a perf-workload key's instruction count grows by more than 1 %,
  or the compile time or peak memory of the units TUs and three heavy
  examples by more than 10 %. A failed weekly run opens an issue labelled
  `weekly-ci`. `irgate.sh` takes a threshold as its third argument.
- The property fuzzer is built only with the new option `LIBQ_FUZZ` (a minute
  to compile in each configuration): the weekly CI run builds and runs it
  (`release-fuzz`), pull requests no longer do.
- Pull requests are checked in three parallel parts per configuration, chosen
  with the new option `LIBQ_PART` (`math`, `tests`, `programs`; `all` is the
  default), the release ones at `-O2`. The weekly CI run builds everything whole
  and at `-O3`. The tests compile faster too: those of text past 64 bits hide
  their literals from GCC, which folded the whole wide parse (84 → 14 s); the
  sweeps over every math function on every fine grid family run under
  `LIBQ_SLOW_TESTS`, which the weekly run turns on in its release builds; and
  seven determinism pins that `docs/certified.md` holds as hashes are gone.
- The programs of *int considered harmful* use today's API and run as tests
  (`ctest -L paper`); the paper quotes their current output, today's
  benchmark figures and the current paths.
- The FP-free smoke test compiles the text headers too: libstdc++'s
  `<format>` pulls in no `<cmath>`.
- The README has no Compiler Explorer link: it read the single header, which
  0.12.0 dropped.
- The performance advice is one page, [Writing fast code](docs/guide/fast-code.md):
  which grids are fast and why, checks in loops, and what a math function costs.
  The pages it was spread over link to it.
- The docs say what the code does: the header tables list every header, the
  inverse trigonometric functions into degrees round once, CI's debug
  configurations certify the pairs up to 4096 inputs, and more.

### Added

- gdb printers, `tools/gdb/libq_printers.py`: a num, a quantity or a point
  prints as its value and unit (`48.68 USD`, `20.0 deg_C @ice_point`) instead of
  its members, also in a `std::vector`, `std::optional`, `std::expected` or
  `std::variant`, where libstdc++'s printers stop with "syntax error"; a
  backtrace names the types by their text. `source` the file in gdb
  ([values in gdb](docs/advanced/diagnostics.md#values-in-gdb)).
- `proofs/`: Lean 4 proofs that the math engine's decision steps round
  correctly in every build, and that `sin`, `cos`, `exp`, `exp2`, `log`,
  `log2`, `log10`, `sinh`, `cosh` and `tanh` store the same result in every
  build: the bounds of the `double` and the double-double kernels, the integer
  path's error at every precision, and that it decides whatever a fast tier
  does. What is still assumed for the other functions is listed in
  [proofs/README.md](proofs/README.md). `proofs/check.sh` checks them, and
  with `-DLIBQ_PROOFS=ON` a ctest does.

### Fixed

- An installed library compiles: the header file set left out
  `id/detail/constant.hpp` and `units/detail/unit_text.hpp`, so
  `#include <q/id.hpp>` failed after `cmake --install` (0.12.0 too). A test now
  compares the file set with the headers there are.
- The weekly `find_grids` test finds the examples' pairs again. Since the
  string id (0.12.0) a demangled type spells its key text as a char array,
  which the script did not read, so it found no pair; it now reads that text
  and writes `id<"…">` types (it wrote `num<…>`, which no longer exist).
- `q::sum` over continuous elements with too large a denominator bound is
  rejected at once (4.9 s → 0.6 s of compile time), with its own message alone:
  the least common multiple that the check rules out was still computed, until
  GCC gave up with a second error.
- `to_string` of a quantity with a decimal notch no longer draws two false
  `-Wstringop-overflow` warnings from GCC at `-O2`. CI's release builds treat
  warnings as errors now, as the debug build does.
- `tools/perf_gate/perfmap.py` parses again (three rows held unescaped
  quotes since the `_q` literal).
- Wrong results on a grid that does not pass through 0 (`[0.5..3.5] 1`: its
  limits are no multiples of its notch). `exp` of a multivector, and `asin`,
  `acos`, `atan` and `atan2` straight into degrees, read such an input as the
  multiple of the notch below it (`exp` of 0.5 i was 1). `sin`, `cos`, `tan`
  and `value_cast` of an angle in degrees, the arcs into degrees, `log` and
  `sqrt` of a multivector and `power_sum` rounded onto such an output as if it
  passed through 0, so they could miss the nearest point. Radian functions
  were right.
- `math::log` and `math::sqrt` of a multivector compile for parts past about
  ±709: they computed the bounds of `exp`'s result, which overflow there.
- `math::log` of a multivector compiles with parts and results as fine as
  2^-52: the exact engine's tables there passed the compiler's evaluation
  limit as one constant, and are now one constant per entry.
- `math::log` and `math::sqrt` of a multivector, on the exact engine, prove
  their result next to a part of about 2^-60 and less: their error count
  overflowed there, so the result was stored as the nearest point without
  proof (a guess, which no case found to be wrong).
- `math::asin` and `acos` straight into a unit of very many turns give the
  same point in every build. Such a unit makes a small angle far smaller, and
  the integer path had no bits for that: under `round_ceil` or `round_floor`,
  `asin(2^-49)` into 10⁹ turns was one notch at run time but 0 in a constant
  expression and under `LIBQ_MATH_NO_FP`. One notch is right.

## 0.12.0 — 2026-12-04

An inside type can be spelled as text, and prints the same way:
`ins::id<"[0..10) 1/4 clamp">` is the grid from 0 to 39/4 in quarters that
clamps, and diagnostics print it as `ins::id<ins::key{"[0..10) 1/4 clamp"}>`.
Every spelling of a grid and policy is one type, and the operators' results
read the same way: `decltype(id<"[1..9]">{} + id<"[1..9]">{})` is
`id<"[2..18]">`. A string `_q` literal is a value with its type:
`"42 [1..100)"_q` ([spelling a type as text](docs/guide/id.md)).
A quantity's type adds its unit: `id<"[0..300] [km/h] clamp">` is a quantity
in km/h, read by the unit's symbol among the units visible where it is named,
with a kind that is not the unit's own after it in braces
(`id<"[0..9] [m]{height}">`, `[m*s]{any duration*length}`), and
`"42 [1..100) [km/h]"_q` a quantity value. Every quantity is an `id`.

Units and references are typed by their text too
(`unit_t<unit_key{"km/h"}>`, `reference_t<reference_key{"[m]{height}"}>`),
read among the units of `ins::units`: the catalog and your own. Two units
compare by value, as one of each (`i * j == k`, `si::metre < km`), and units
of other kinds, dimensions or origins do not compile. A dimensionless quantity
that is a plain number meets numbers: `5 % == 0.05_q`, and `5 % + 1_q` is
105 %. The single header gives way to the feature headers and
`<inside/fwd.hpp>`, so a translation unit pays only for what it includes.

Shorter type names for insides and quantities: a grid holds its limits as
members of their own, a zero grid number is all zero bits (so a mangled name
leaves it out), and kind and origin references are plain pointers. Compile
time is higher: `units.hpp` parses in 1.8 s (1.1 s in 0.11.0) and 200
quantity expressions take 11.0 s (7.7 s), on the same machine
(`tools/units_compile_time.sh`).

### Upgrading from 0.11.0

- One literal, `_q`, for every constant: `3_q`, `0.25_q`, `0x1p-15_q`,
  `"2/3"_q` (exactly the point 2/3), `"42 [1..100)"_q` (a value with its
  type). `_ins` is gone; rename it. `just<N, D>` is gone too: a literal ratio
  is `"N/D"_q` or a decimal (`just<1, 3>` is `"1/3"_q`, `just<27315, 100>` is
  `273.15_q`), and a value the code computes is the standard
  `std::cw<V>` (`std::constant_wrapper`): `x * std::cw<N>` in a template,
  `x <= std::cw<upper_of<T>>`, `T{std::cw<N>}`, `std::cw<v> * si::metre`.
  The operators, comparisons, compound assignments and constructors read a
  `std::cw<V>` as the point V; functions (`max`, `mod`, the math functions)
  take an inside, so pass them `2_q` or a point type. Two wrappers combine by
  std's own rules (`std::cw<1> / std::cw<3>` is `std::cw<0>`), and a
  wrapper of a double is rejected as the double is (`std::cw<0.1>` is not
  1/10 - write `0.1_q`).
- Every type is `id<key K>`: `inside<G, P>`, `quantity<R, Rep>`,
  `quantity_point<R, O, Rep>` and `basic_quantity` are gone. Write the text
  (`id<"[0..100] clamp">`, `id<"[0..300] [km/h]">`,
  `id<"[-40..125] [deg_C] @ice_point">`), or for a type computed from values
  `id<key{G, P}>`, `id<quantity_key<R, Rep>>` and `id<point_key<R, O, Rep>>`.
  `tools/convert_ids.py` rewrites a code base: every spelling it can read as
  text, as written, the rest in the computed form; with `--check` it writes
  each rewrite as a type a build proves equal to the old one.
- Deduce `template <key K> f(id<K>)` for `template <grid G, policy_flag P>
  f(inside<G, P>)`, `quantity_like Q` (with `Q::reference` and `Q::rep`)
  for `quantity<R, Rep>`, and `point_like P` (with `P::reference`,
  `P::origin` and `P::rep`) for `quantity_point<R, O, Rep>`. A partial
  specialization on a quantity is constrained on `quantity_like`
  (`template <quantity_like Q> struct trait<Q>`); an explicit instantiation is
  `template struct id<…>`. `grid_of<T>` and `policy_of<T>` read the grid and
  the policy as before. Hooks (`on_wrap`, `on_clamp`, `on_error`) get the
  quantity as its own type.
- A string `_q` literal with an origin is a point:
  `"21.5 [-40..125] 1/10 [deg_C] @ice_point"_q`.
- A quantity's unit needs a text that reads back to it where the type is
  formed, or the quantity does not compile: give a unit of your own a symbol
  the catalog does not read, and a prefixed unit of your own a tag
  (`inline constexpr auto kftm = si::kilo(ftm);`). A text reads whole symbols
  only: a unit's own, the catalog's prefixed units in wide use (km, ms, kHz,
  …) and tags of your own; no prefix is read into a symbol.
- A unit whose plain symbol has an ASCII one of its own is read and printed
  in ASCII by that one: the speed of light is `c_0`, Boltzmann's constant
  `k_B`, Planck's `h_P`, Faraday's `F_Faraday` (`text_encoding::ascii`; the
  symbols print as before).
- `parse<Q>` and `>>` read a unit as a type's text reads it: whole symbols,
  the catalog's tables first (its constants too: `"1 c_0"` parses), then
  your own unit tags. No prefix is read into a symbol any more (`"5 Mm"`,
  `"5 rd"` are unknown units unless a tag names them), and a symbol two of
  your own units share is unknown instead of read with a prefix.
- A unit's symbol (and its ASCII one) holds no space, `*`, `/`, `^`, bracket
  or parenthesis: the unit's definition says so (was: the quantity's type,
  later). `cursor` is no word of a type's text of your own (it marks a
  cursor's number, which `cursor<T, Step>` makes).
- ℃ and ℉ are `deg_C` and `deg_F` in ASCII (were `` `C `` and `` `F ``), the
  arcminute and the arcsecond `arcmin` and `arcsec` (were `'` and `''`, which
  a number's digit separator kept from reading back), so a type spells
  `id<"[-40..125] [deg_C] @ice_point">`; `℃`, `′` and `″` still read. In ASCII
  output a symbol of its own takes a space: `90 deg`, `30 arcmin`.
- Two units equal in every respect with one symbol (a unit declared twice,
  as a named definition and as a one-liner) are one quantity type: a type
  spells its unit by its symbol.
- `inside_range<T>` takes the inside type, as `values<T>` does:
  `inside_range<id<"[0..9]">>{5}` for `inside_range<{0, 9}>{5}`, and
  `inside_range<T>` for `inside_range<grid_of<T>, policy_of<T>>`. Its second
  parameter is the value type (a quantity on T's number); a range of
  `grid_of<T>` alone, which dropped T's policy, is now `T`'s own.
- `grid`'s members are `Lower`, `Upper`, `Notch` and `MaxDenominator`; the
  nested `Interval` is gone. `g.interval()` gives the limits as an interval,
  and a structured binding of a grid takes four names. `grid{{lo, hi}, notch}`
  is spelled as before.
- A `reference`'s parts are read through `unit()`, `kind()`, `kind_of()` and
  `derived()` (`Q::reference.U` is `Q::reference.unit()`), and
  `r.with_unit(u)` is the same kind facts on another unit.
- `kind_ref` and `origin_ref` are `const kind_def*` and `const origin_def*`
  and never null: none is `&kind_def::none` or `&origin_def::none`, which have no name.
  `ref_or_none` and its `.P` are gone. A truth test such as `if (opts.kind)`
  or `!P::origin` still compiles but is now always true or always false:
  test `->Name.empty()`. A kind and an origin need a name.
- `unit_value::Size` is `size()`.
- A zero grid number is `grid_number{0, 0, 0}`, and a value past 64 bits
  `grid_number{1, 0, …}`, for code that reads `Num` and `Den` itself.
- Units, kinds, origins and basis vectors of your own are declared in
  `namespace ins::units` or a namespace in it: a quantity's text (its type,
  a `"…"_q` literal, `parse`) reads them there and nowhere else. Move them
  there (`namespace ins::units { inline constexpr auto fathom = unit<…>; }`);
  one declared elsewhere is "expected a unit in ins::units". The catalog
  lives there too (`ins::units::si`, `ins::units::isq`,
  `ins::units::international`, `ins::units::si2019`,
  `ins::units::codata2022`, `ins::units::percent`), and `ins` has
  `using namespace units;`, so `si::metre` and `ins::si::metre` are
  unchanged. Diagnostics and symbols spell the catalog's definitions
  `ins::units::si::metre_def`.
- A unit's type is its text: `si::kilo(si::metre) / si::hour` is
  `unit_t<unit_key{"km/h"}>`, and `unit_t<"km/h">` names it. `unit_t<U>` of a
  `unit_value` is gone: `unit_type<U>` is the type of the unit value `U`
  (`q.numerical_value_in(unit_type<Q::unit>{})`), and a template that takes a
  unit tag deduces `template <unit_key K> void f(unit_t<K>)` and reads
  `unit_t<K>::value`. A named unit's tag holds its definition (`.Def`,
  `.Prefix`, `.Named`), so a tag is no longer an empty object.
- A reference tag's type is its text too: `isq::height[si::metre]` is
  `reference_t<reference_key{"[m]{height}"}>` (the unit in brackets, the kind
  in braces, as a quantity's key spells them), and
  `reference_t<"[m]{height}">` names it. `reference_t<R>` of a `reference`
  value is gone; a template that takes a reference tag deduces
  `template <reference_key K> void f(reference_t<K>)` and reads
  `reference_t<K>::value`.
- So a unit needs a text wherever it is used, not only in a quantity's type:
  a unit of your own whose symbol the catalog reads (`base_unit<"km", …>`) is
  an error where it is declared, and a prefixed unit that neither the catalog
  nor a tag of yours names (`si::yocto(si::gram)`: yg) is an error where its
  value is needed; name it with a tag in `ins::units`
  (`inline constexpr auto yg = si::yocto(si::gram);`). A prefix without a
  symbol (10⁴) makes no unit. A unit's text holds an exponent up to ±9 per
  symbol and 12 in all, as a quantity's always did (`pow<127>(si::degree)` no
  longer forms a unit). The catalog's are and litre are defined by their
  magnitudes (same units).
- Two units (and two `kind[unit]` references) compare by value, as one of
  each, the way a unit already compared with a quantity: `i * j == k` for
  the quaternion units, `si::metre < km`, `si::milli(si::kelvin) < si::kelvin`.
  Units of other dimensions or kinds do not compile, with the reason
  (`si::hertz == si::becquerel`: "comparing units of different kinds"), as
  their quantities do not; nor do units whose points count from different
  zeros (`si::degree_Celsius == si::kelvin`: compare `1_q * u` steps or
  points). A unit without an origin of its own compares by value. `u == v`
  was the identity of their texts; a test for the same unit is
  `std::same_as<decltype(u), decltype(v)>`.
- The single header `single_include/inside/inside.hpp` is gone, with its
  generator, the `inside.amalgamate` target and the macros that only it read
  (`INSIDE_NO_STRING`, `INSIDE_NO_UNITS`, `INSIDE_NO_MDSPAN`). Put `include/`
  on the include path (or link `inside::inside`) and include the headers of
  the features you use; a header you leave out costs nothing, which is what
  those macros did. The last single header is the v0.11.0 tag's, which is
  also where the Compiler Explorer links point.
- `units/io.hpp`, `units/mdspan.hpp` (and the quantity reader behind
  `units/io.hpp`) bring the units machinery, `units/core.hpp`, not the
  catalog: a translation unit that names `si::metre` or reads `"5 km"`
  includes `units.hpp` (`units/io.hpp` parses in 1.2 s instead of 2.2 s,
  `units/mdspan.hpp` in 0.85 s instead of 1.95 s).

### Changed

- `<inside/fwd.hpp>`: forward declarations, as `<iosfwd>` is for the
  streams. A header that only names the types (`const id<"[0..100] clamp">&`,
  `id<"[0..300] [km/h]">*`, `template <unit_key U> f(unit_t<U>)`) includes it
  instead of the definitions; it holds `key`, `grid`, the policies, `error`,
  `id`, the unit and reference keys and the tag types `unit_t`,
  `reference_t`, `kind_t` and `origin_t`, declared (0.45 s, about the
  standard library it needs, against 1.7 s for `units.hpp`).

- A dimensionless quantity that is a plain number (a percentage, a quantity
  of unit `one`, `i * i` of an algebra; not an angle) meets numbers. It
  compares with any number by its value in unit one (`p == 0.05_q`,
  `p < 1`); in `+`, `-`, `%`, `min`, `max`, `midpoint`, `+=` and `-=` the
  number has a grid (`1_q`, `std::cw<n>`, an inside) and counts in unit one,
  so 5 % + `1_q` is 105 %. `p + 1` names `1_q` in its error.
- Unit and reference types print and mangle as their text
  (`tools/symbol_lengths.sh`, GCC 16, characters, main → now):

  | Unit | Mangled | Printed |
  |---|---|---|
  | `si::metre` | 154 → 60 | 140 → 31 |
  | `si::kilo(si::metre) / si::hour` | 189 → 77 | 186 → 34 |
  | a named unit of your own (`defined_by<fathom_def>`) | 144 → 72 | 129 → 33 |
  | `i * i` (i = e₁e₂) | 117 → 74 | 97 → 34 |
  | `isq::height[si::metre]` | 205 → 130 | 234 → 51 |

  A unit's value is read from its text where it is first used, and a formed
  unit's text is checked to read it back: compile time (instructions) against
  the previous change, `units.hpp` +22 % (12.90 → 15.78 G; +11 % against
  main), 200 quantity expressions +5 %, `units.test.cpp` +2 %; reference
  tags as text add 0.1–0.6 %. Run time unchanged. The 12 injected errors of
  `examples/` print 98 227 characters (102 576 on main).

- A text looks each name up once, not once per text: the catalog's tables,
  then the tags in `ins::units` (instead of every namespace of the program);
  a unit found brings its kind and default origin (a `base_unit`'s kind has
  no tag of its own). Compile time (`perf stat`, instructions, against
  main at 9c8460aa): `units.hpp` −9 % (14.23 → 12.90 G),
  200 quantity expressions −4 %, `units.test.cpp` −34 % (265.6 → 176.0 G),
  30 texts over 5 catalog symbols 4.67 → 0.49 G above `units.hpp`, 5 symbols
  of your own 3.92 → 0.48 G above their definitions. Run time unchanged.

- Every type holds its grid, policy, unit, kind and origin as text
  (`ins::key`), so it prints as it is spelled. `tools/symbol_lengths.sh`,
  GCC 16, characters, 0.11.0 → the shorter names below → the text:

  | Type | Mangled | Printed |
  |---|---|---|
  | `id<"[0..100]">` | 135 → 96 → 86 | 147 → 132 → 29 |
  | `id<"[0..1] 1/100 round_half_away">` | 136 → 97 → 196 | 151 → 136 → 49 |
  | `id<"[0..1] <1000>">` | 136 → 103 → 111 | 148 → 133 → 34 |
  | `id<"[0..100] [m]">` | 373 → 206 → 107 | 404 → 232 → 33 |
  | `id<"[0..100] [km/h]">` | 377 → 350 → 124 | 429 → 448 → 36 |
  | `id<"[-50..50] [deg_C] @ice_point">` | 469 → 260 → 196 | 508 → 276 → 49 |

  A mangled name holds about 5 characters per character of the text, so a
  long text (flag words) mangles longer than the grid numbers did. The 12
  injected errors of `examples/` print 99 578 characters (0.11.0: 122 484).
  Compile time (`perf stat`, instructions, against the shorter names):
  `inside.hpp` +2.5 %, `units.hpp` +61 %, 200 inside expressions +18 %, 200
  quantity expressions +49 %, `units.test.cpp` +80 %, `arithmetic.test.cpp`
  +20 %. A quantity's type reads its text back where it is formed (a lookup
  of each symbol, the catalog's tables first), and the catalog's kinds and
  origins have tables of their own. Run time: the instruction counts of the
  perf workload are unchanged. The templates on quantities take the types
  alone (no defaulted reference and number parameters): `operator+` on two
  km/h quantities mangles in 136 characters (594 with them), and the 12
  injected errors print 10 % less. The tests and examples form 4018 types; their
  longest text is 1033 characters, of the 2048 a key holds.
- Type names (`tools/symbol_lengths.sh`, GCC 16, characters):

  | Type | Mangled before → now | Printed before → now |
  |---|---|---|
  | `inside<{0, 100}>` | 135 → 96 | 147 → 132 |
  | `inside<{{0, 1}, per<100>}, round_half_away>` | 136 → 97 | 151 → 136 |
  | `quantity<si::metre, …>`, also kg and km | 373 → 206 | 404 → 232 |
  | J | 373 → 206 | 404 → 232 |
  | S | 380 → 209 | 410 → 234 |
  | a point in ℃ | 469 → 260 | 508 → 276 |
  | ftm: `defined_by` | 363 → 196 | 393 → 221 |
  | km/h | 377 → 344 | 429 → 441 |
  | `isq::velocity[m/s]` | 413 → 357 | 455 → 453 |

  A reference that is not one named unit and its own kind (a unit of several
  factors, a kind named with `kind[unit]`, a product of kinds) holds its parts
  and keeps about its length. The 46 examples' symbols at -O0 shrink by 12 %
  (31.9 MB → 28.2 MB), their objects by 7 %. Compile time (`perf stat`,
  instructions): `units.hpp` −1.0 %, 200 quantity expressions −1.7 %, 200
  inside expressions unchanged, `inside.hpp` +0.1 %, `arithmetic.test.cpp`
  +0.4 %. Run time: the instruction counts of the perf workload are
  unchanged.
- `_q` and `std::cw<V>` in place of `_ins` and `just` (GCC 16, `perf stat`
  instructions): `inside.hpp` and `units.hpp` +0.2 %, 200 inside expressions
  +1.3 % (half the literals' parse, half the operators' test for a wrapper),
  200 quantity expressions +0.8 %, `units.test.cpp` +0.8 %,
  `arithmetic.test.cpp` +2.8 %. The 12 injected errors of `examples/` print
  0.3 % more. Run time: unchanged.
- A reference holds its parts in one plain form; the union that held a named
  unit as its atom only shortened unit tags and internal symbols once types
  were spelled as text. Compile time: 200 quantity expressions +0.5 %
  (longer internal symbols, +0.6 % at -O0), `units.test.cpp` −1.0 %, the rest
  within ±0.3 %; diagnostics and run time unchanged.
- A clean-code pass over every header: one name for each repeated condition
  (a call's one-shot policy, a store proven under it, a hook that needs the
  value, the bound of a grid's magnitudes, a store that takes any value), one
  helper for each repeated computation, macro families for the overload sets
  that differed only in their operator, and a proxy (`with<F>()`, `on_*()`)
  that holds one action instead of a tuple. One integer codec covers every
  64-bit lattice (a Q format is its notch-1/K case), a unit's text has one
  grammar for the compile-time and the run-time reader, and `/`, `%` and
  `divmod` test a zero divisor once. The library is about 1,100 lines
  shorter. The `_r` literal, which no library code used, is the tests' own now
  (`tests/rational_literal.hpp`). Compile time: `inside.hpp` −1.0 %,
  `units.hpp` −0.8 %, 200 plain expressions −3.9 %, 200 quantity expressions
  −1.8 %, `arithmetic.test.cpp` −0.7 %, `units.test.cpp` +0.2 %; run time
  unchanged (instruction counts identical on all 13 gate benchmarks);
  diagnostics of 12 injected errors −10 %.
- `%` of integers past 64 bits is twice as fast (1394 → 683 instructions
  each): the remainder is stored by its index instead of through a reduced
  wide fraction.

### Fixed

- A point past 64 bits plus an inside on a small grid did not compile in a
  constant expression (`0x1p99_q + id<"[0..9]">{3}`): the point entered the
  wrapping work type through a checked cast. It enters as its residue now,
  as the index part already did; run time was right before.
- An integer inside times a `std::cw<V>` was a builtin number
  (`id<"[0..9]">{} * std::cw<5>` was an `unsigned long`), and a comparison
  with one compared builtins: both operands converted. They are inside
  operations now.
- `min` and `max` of two points kept the lattice through both on the one
  value left (`min(id<"[5]">{}, id<"[100]">{})` was `id<"[5..5] 95">`),
  which a quantity could not hold: the result is the point `id<"[5]">`.
- An optimized build with `-Wnull-dereference` warned in a comparison of grid
  numbers (an interval's `<=>`): the optimizer saw the interned value's
  pointer as null on a path only a compile-time value reaches.

## 0.11.0 — 2026-11-21

Short type names: the catalog's units, kinds and origins are named definition
objects, so diagnostics and symbols spell `si::volt` as
`(& ins::si::volt_def)` instead of its whole definition, and units of your
own can be declared the same way with `defined_by`. Quantities read from text
with their units, and `>>` reads what `<<` writes. Basis vectors name their
rule: beside the geometric one, `inner` (Rⁿ with the dot product) and
`polynomial` (a variable, with `<inside/units/polynomial.hpp>` for the
calculus). Multivectors gain `log`, `sqrt`, `sandwich` and `rotate`, and
`exp<C>` reports a part that misses C as an `expected`. Angles round once in
degrees: `asin`, `acos`, `atan` and `atan2` give one straight into a unit with
a factor of π, and `tan` takes one. A unit is one of itself in arithmetic,
so `just<1> *` is rarely needed. Every value in the examples that measures
something carries its unit.

### Upgrading from 0.10.0

- `parse<Q>(text)` of a quantity reads the number **with its unit**:
  `parse<metres>("5")` is now `error::missing_unit`. Write the unit in the
  text (`"5 m"`, or any unit that converts exactly: `"5 km"`), pass it apart
  (`parse<Q>("5", "km")`), or name it in code (`parse<Q>("5", si::metre)`).
  `to_string(q)` reads back: `parse<Q>(to_string(q)) == q`.
- A unit's factors print joined by `·` (ASCII `*`) instead of a space:
  `kg·m²/s²`, `J/(K·kg)`, `[1/381·ft]`, a multivector's `2 m·e₁ + 1 m·e₂`.
  A quantity's text is then one number and one unit token, so `>>` reads
  what `<<` writes; `parse` still accepts a space between factors.
- A basis vector names its rule: `basis_vector<"e₁", +1>` is now
  `basis_vector<"e₁", geometric<+1>>` (and `basis_vector_def{"e1", +1}` is
  `{"e1", geometric<+1>}`), beside the new rules `inner` and `polynomial`.
- A unit or kind that re-declares a catalog entry by its content
  (`base_unit<"m", "length">` for `si::metre`) still compares equal to it and
  converts, but is now another type. A sum of the two may run in either unit.
- A quantity or a multivector never compares with a number, whatever is
  included: only plain insides compare with numbers. `<inside/units/geoalg.hpp>`
  (also pulled in by `<inside/units/math.hpp>`) let `==` take a number on
  either side, so `quantity<percent, …>{5, percent} == 5` compiled with it and
  not without. Compare with a quantity, or with a unit as one of itself:
  `i * i == -one`, `q * inverse(q) == one`, `u * u == just<5> * one`.
- `math::exp<C>(x)` of a multivector returns `std::expected<C, error>` where a
  part of C may not hold its value (`error::overflow` when one misses), as
  `f<C>(x)` of an inside does; it reached the error handler before. Where
  every part holds every value, C stays plain: a rotor's parts on [-1, 1] do
  (|cos|, |sin| ≤ 1 exactly).

### Added

- `sandwich(V, x)`: a versor acting on x with x's grades kept, V x V⁻¹ for a
  rotor and V x̂ V⁻¹ for an odd versor, so `sandwich(n, v)` is the reflection
  in the plane orthogonal to n (an `expected` when V's norm can be 0, as
  `inverse`). `rotate(R, x)` is R x R̃ for a unit rotor, plain. Both replace
  `grade<1>(R * v * reverse(R))`.
- `math::log(x)` and `math::sqrt(x)` of a multivector on exp's domain
  (complex numbers, quaternions, rotors, boosts, dual numbers), every part
  rounded once on the exact engine: log(3 + 4i) = log 5 + atan2(4, 3) i,
  √(3 + 4i) = 2 + i exactly, the principal values log(−r) = log r + π i and
  √(−r) = √r i. A `std::expected` with `error::domain_error` where the type
  does not prove the domain (a negative quaternion scalar has no axis).
- `asin`, `acos`, `atan` and `atan2` straight into degrees or turns, rounded
  once: a named quantity result whose unit has a factor of π takes the angle
  in that unit (`math::atan2<bearing>(east, north)`), exact at Niven's angles
  (30°, 45°, 90°, …), with a double tier; an `expected` where the result may
  not hold every angle. `tan<C>(q)` of an angle in degrees, rounded once:
  a grid that holds a pole does not compile, and C's range is checked
  against the tangent's bound over the grid.
- Quantities and points read from text with their units: `parse<Q>(text)`,
  `parse<Q>(number, unit)`, `parse<Q>(number, u)` and the `parse_exact`
  forms, and `>>` into a `std::expected<Q, error>` (only there). The unit may
  be any unit visible at the call that converts exactly to Q's, the catalog's
  and your own (found by reflection; each call site gets the set it sees as a
  template argument), with prefixes, products, quotients, powers and scales,
  in UTF-8 or ASCII: `"1.5 h"` into minutes is 90 min, `"36 km/h"` into m/s
  10 m/s, `"350 ℉"` into a ℃ point 530/3 ℃. The factor is applied exactly,
  then Q's number type stores the value. New error codes: `missing_unit`,
  `unknown_unit`, `incompatible_unit`. `json_io.cpp` carries units in its
  keys (`"price[USD/item]": 19.99`).
- Inner basis vectors, `basis_vector<"R", inner>`: the vectors of Rⁿ with the
  dot product (b·b = 1, b₁b₂ = 0), so the product of two vectors is a number
  (with units, two lengths give an area). It is not associative:
  (b₁b₁)b₂ = b₂, but b₁(b₁b₂) = 0. `inverse(c)` is c / (c·c); the wedge, the
  contractions, duals and `exp` take geometric basis vectors only.
- Polynomial variables, `basis_vector<"x", polynomial>`: x·x = x², and sums of
  different powers are multivectors (3 + 2 x + 1 x²), with coefficients that
  carry units or blades. `<inside/units/polynomial.hpp>` adds
  `substitute(p, x, a)` (a value by Horner's rule with its range proved, or the
  composition p∘a), `derivative`, `antiderivative` and `divmod(p, d)` (exact
  fractions; a `std::expected` when d's leading coefficient can be 0).
- Examples `colorspace` (colours as vectors of inner basis vectors: mixing
  clamped to the gamut, luminance, RGB to CIE XYZ and filters as dot
  products, a 120° hue rotor) and `polynomials`.
- `math::gcd` and `math::lcm` take two quantities that add, in their common
  unit, exactly: `lcm(12 min, 18 min)` is 36 min, `gcd(3 cm, 4 mm)` 2 mm.
- A point type takes a number in its own unit, as a quantity does:
  `celsius{21.5, si::degree_Celsius}`, `celsius{v, si::degree_Celsius, clamp}`,
  so `std::vector<celsius> t = {{21.5, si::degree_Celsius}, …}`. A number in
  another unit does not compile (from which origin?).
- A unit is one of itself, under the rule of two quantities: it compares
  (`len > si::metre` is `len > 1 m`, `p == percent` is `p == 1 %`), adds and
  subtracts (`jar += international::pound`, `just<3> + x * x`, `R + G`),
  takes `%` and `divmod` (`divmod(t, si::hour)`), and multiplies a quantity,
  a point or a multivector from the left (`e1 * v`), so `just<1> *` is
  rarely needed. A plain inside takes no unit, a point compares with none,
  and a quantity is still made as number * unit. `-u` is the quantity −1 u.
- `defined_by<d>`: the unit, kind or origin that a named definition object
  defines. `unit_def`, `kind_def`, `origin_def` and `basis_vector_def` take
  the arguments of `unit<…>`, `kind<…>`, `origin<…>` and `basis_vector<…>`
  (`unit_def` a constant quantity, `kind_def` the `{.distinct, .recipe}`
  options, `origin_def` a kind, a dimension or a constant point):

  ```cpp
  inline constexpr unit_def fathom_def{"ftm", 1.8288_ins * si::metre};
  inline constexpr auto     fathom = defined_by<fathom_def>;   // printed as (& fathom_def)
  ```

  It compares equal to the one-liner `unit<"ftm", 1.8288_ins * si::metre>`
  and converts, but is another type. In a header, declare the definition
  `inline constexpr`. `examples/own_units.cpp` declares its currency this way.

### Changed

- The catalog (`units/systems.hpp`, `units/constants.hpp`) declares each entry
  as a named definition and its name. Type names (`tools/symbol_lengths.sh`,
  GCC 16, characters):

  | Type | Mangled before → now | Printed before → now |
  |---|---|---|
  | `quantity<si::metre, …>` | 837 → 373 | 1312 → 404 |
  | km/h | 1508 → 377 | 2118 → 429 |
  | J | 3006 → 373 | 8735 → 404 |
  | S | 6239 → 380 | 28636 → 410 |
  | a point in ℃ | 1751 → 469 | 7344 → 508 |
  | ftm: `unit<…>` → `defined_by` | 616 → 363 | 705 → 393 |
  | cts: `base_unit<…>` → `defined_by` | 834 → 352 | 1310 → 382 |

  A wrong-dimension sum's diagnostic shrinks from 14.8 KB to 1.9 KB, and the
  27 unit examples' symbols at -O0 by 32 % (objects by 23 %). Compile time
  (`perf stat`, instructions): `units.hpp` −6.9 %, 200 quantity expressions
  −11.5 %, `units.test.cpp` −4.5 %; one-line units defined by a quantity
  −4.5 %, one-line kinds +6 %.
- The definition holders build through the same constructors: `kind_holder`
  is one template, `origin_holder` has no lambda, and the positional
  `distinct`/recipe constructors of `kind_def` are gone.
- Every value in the examples and the docs that measures something carries
  its unit: temperatures are ℃ points (`algorithms.cpp` sorts and subtracts
  them), altitudes metres, shares percent, pixel values DN, audio samples full
  scale (FS), octaves a level unit, scores, trigger pulls, reloads, latency
  samples and edge crossings units of their own, and a JSON discount is in %.
  Predicates and self-checks compare with quantities, outputs print the
  quantities' own units, and a number type is never named after a unit
  (`tenths`, not `celsius`). Plain insides remain for pure mathematics,
  indices and ratios, and values that only show a mechanism have neutral
  names.

## 0.10.0 — 2026-11-20

The library stands on its own: `ins` instead of `beman::inside`, its own build
and CI. A grid number is a class of its own, held inline while it fits; the SI
base dimensions are base dimensions like yours; `on_error` and `with` replace
`policy`. Every header and example is laid out by hand. A unit's power of π no
longer wraps, a quantity that does not convert says why, quantity code compiles
faster, and a `double` is read with `to<double>()` alone. The papers are
pinned to this release.

### Upgrading from 0.9.0

- The library left its Beman-project names behind:

  | Before | Now |
  |---|---|
  | `namespace beman::inside` | `namespace ins` |
  | `namespace beman::inside::units` | `ins` as well: quantities, units and the catalog (`ins::si`, `ins::isq`, …) |
  | `#include <beman/inside/…>` | `#include <inside/…>` |
  | `single_include/beman/inside/inside.hpp` | `single_include/inside/inside.hpp` |
  | macros `BEMAN_INSIDE_…` | `INSIDE_…` (`INSIDE_MATH_NO_FP`, `INSIDE_NO_STRING`, …) |
  | CMake: `find_package(beman.inside)`, `beman::inside` | `find_package(inside)`, `inside::inside` |
  | CMake options `BEMAN_INSIDE_…` | `INSIDE_…`; `INSIDE_INSTALL` replaces `BEMAN_INSIDE_INSTALL_CONFIG_FILE_PACKAGE` |

  `using namespace beman::inside; using namespace beman::inside::units;`
  becomes `using namespace ins;`. The two `divmod_result` templates are one.
  The types a quantity's type name is made of (`unit_def`, `kind_def`,
  `symbol_text`, `definition`, `kind_holder`, …) moved from `detail` into
  `ins`, so type names in diagnostics are shorter
  (`tools/symbol_lengths.sh`, GCC 16, characters):

  | Type | Mangled before → now | Printed before → now |
  |---|---|---|
  | `inside<{{0, 1}, per<100>}, round_half_away>` | 145 → 136 | 221 → 151 |
  | `quantity<si::metre, …>` | 883 → 837 | 2371 → 1312 |
  | km/h | 1578 → 1508 | 3942 → 2118 |
  | J | 3154 → 3006 | 16051 → 8735 |
  | S | 6486 → 6239 | 52326 → 28636 |
  | a ℃ point | 1798 → 1751 | 12889 → 7344 |

  The vcpkg port and the Beman infrastructure (`infra/`, its toolchain files
  and `lockfile.json`) are gone; GoogleTest comes from `find_package` or a
  pinned FetchContent. CI runs on our own workflows with the `gcc:16` image,
  without the coverage upload. Developer scripts no test runs moved to
  `tools/`, and the paper's PDF is no longer committed (build it from the
  `.tex`).
- `grid_number` is a class of its own (it was an alias of an internal type),
  and its members mean something else: `Num` is the numerator's magnitude,
  `Den` the denominator with the sign, `0` for a value past 64 bits, which
  `Big` then holds. `numerator()` and `denominator()` give the signed
  numerator and the denominator in lowest terms.
- `policy` is gone from inside and quantity. The error channel is the
  `on_error` overload that takes an `error&` (beside the hook `on_error(f)`),
  and the flags for one operation are `with`:

  | Before | Now |
  |---|---|
  | `x.policy(ec) += y` | `x.on_error(ec) += y` |
  | `x.policy<round_floor>(ec) = v` | `x.on_error<round_floor>(ec) = v` |
  | `x.policy<clamp>() = v` | `x.with<clamp>() = v` |
  | `(a * b).policy<round_toward_zero>()` | `(a * b).with<round_toward_zero>()` |

  `make_policy<F>(ec)` for a constructor (`T{v, make_policy<clamp>(ec)}`)
  and `policy_of<T>` are unchanged.
- The SI base dimensions are base dimensions like yours: the catalog declares
  `isq::length` as `kind<"length", base_dimension<"length">>`, and the seven
  `dim_*` constants are gone. A base dimension is its name, so a
  `base_dimension<"length">` of yours is the SI one.

  | Before | Now |
  |---|---|
  | `dim_length`, `dim_mass`, `dim_time` | `base_dimension<"length">`, `<"mass">`, `<"time">` |
  | `dim_electric_current`, `dim_thermodynamic_temperature` | `base_dimension<"electric_current">`, `<"thermodynamic_temperature">` |
  | `dim_amount_of_substance`, `dim_luminous_intensity` | `base_dimension<"amount_of_substance">`, `<"luminous_intensity">` |
  | `d.Exp[i]` (SI), `d.UserDim`, `d.UserExp`, `d.UserSize` | `d.Base`, `d.Exp`, `d.Size`: every base dimension, sorted by name |

  `dim_one` is unchanged.
- An inside has no `operator double` any more: `double(x)` and
  `static_cast<double>(x)` become `x.to<double>()` (or `to<double>(x)` in
  generic code), the one spelling that names its rounding. The value is the
  same, rounded once. `static_cast<double>(x)` now fails with a message that
  names `to<double>()`.

### Changed

- No formatter or lint hook runs any more: `.clang-format`, the pre-commit
  configuration (clang-format, gersemi, codespell, whitespace fixers),
  `.codespellrc` and the Lint workflow are gone. Code is formatted by hand.
- The examples name their types: an alias at first use, named for its role
  (`oven_dial`, `mass_ratio`) or, for a quantity, its unit (`kilograms`,
  `km_per_s`). They are laid out by hand: Allman braces, two-space
  indentation, declarations that form a table aligned in columns,
  brace-initialized locals, short headers, and comments broken at clause
  boundaries. Their outputs are unchanged, except for a few labels that spell
  a renamed type.
- The headers in `include/` (and so `single_include/`) are laid out the same
  way: Allman braces, two-space indentation with namespace bodies indented,
  tables and runs of assignments aligned, brace-initialized locals, and
  shorter comments broken at clause boundaries, without the `//---` banners.
  Only layout, comments and initializer spelling change: the code's tokens
  are the same but for `T x = e;` becoming `T x{e};` where `e` has type `T`,
  and every diagnostic reads as before.
- Grid numbers are held inline while they fit the 64-bit rational, so every
  `inside` type spells shorter: `inside<{{0, 1}, per<100>}, round_half_away>`
  prints in 221 characters instead of 609 and mangles in 145 instead of 203,
  and a quantity in m prints in 2371 instead of 2856. Compile time drops too
  (200 `inside` expressions on distinct grids: 6% fewer instructions, 200
  quantity expressions: 5%). A grid number made from a 64-bit rational not in
  lowest terms (2/4) is now the same template argument as the reduced one
  (1/2).
- `div(a, b, mode)` rounds by its mode on every dividend with a notch: off
  the integer and shared-notch paths it rounds the exact quotient once onto
  the multiples of `a`'s notch (it returned the exact quotient there and
  ignored the mode). `div(dec2, u8, round_floor)` is a `dec2`-notched value,
  in one integer division (10 ns to 2 ns). `x /= b` on a type that rounds is
  unchanged: off those paths it divides exactly and rounds once onto `x`.
- `uniform<B>(rng)` draws an index by Lemire's multiply (the high word of
  w·count, about one generator word per value where the mask took 1.7):
  5–9 ns to 2.6 ns. A seeded engine yields different values than in 0.9.0,
  and again the same ones on every standard library.
- `sin` and `cos` of an angle with a factor of π (degrees, turns) reduce it
  exactly in int64 and take the double tier's kernels with a proved bound,
  the exact engine deciding what that bound leaves open (a degree angle onto
  2⁻²⁰: 92 ns to 5 ns); `value_cast` across π decides in double the same
  way (31 ns to 1.5 ns). Results are unchanged.
- Faster at the boundaries, with the same results:
  - An integer stored onto a notch that is not 1/K (seconds into whole
    minutes, `minutes::try_make(n, si::second)`, a notch of 60 or 7/2) takes
    one division by a constant: about 1 ns where it took 22.
  - `x.to<int, round_half_away>()` and its other modes on a 1/K notch divide
    by the constant K (1.0 ns from 2.1), and `x.to<T>()` of an integer grid
    past `T` is two compares.
  - `T::try_make(v)` keeps its error in a register: no stack protector and no
    call on the path that succeeds, and a loop of `try_make` vectorizes.
  - A wrapping `+=`, `-=`, `++` or `--` whose operand is at most one period
    long folds with one add or subtract.
- Faster wherever a store or a quotient took 64-bit fractions, with the same
  results (measured against hand-written integer code for every operation,
  grid shape and policy; `tools/perf_gate/perfmap.py`):
  - A store past the target's limits under `clamp` or `wrap`, from an
    integer or another inside, rounds the slot in integers and stores the
    endpoint or folds it (`store_inside dec2 → dec3` under `wrap`: 170 ns to
    1 ns; `x *= y` on decimal grids under `clamp | round_floor`: 105 ns to
    1.5 ns). An `on_clamp` hook gets its overshoot from inside arithmetic
    (60 ns to 1.4 ns).
  - An integer onto any lattice (an unanchored one too) takes one division
    by a constant; `exact_cast` tries the exact store first (30 ns to under
    1.2 ns), and `conversion_overflows` / `conversion_rounds` of an integer
    compare integers.
  - A `double` onto a decimal, coarse or unanchored notch is rounded once
    from the exact product v·K (an fma, or Dekker's product): 13–55 ns to
    3–4 ns.
  - `T::from_step(n)` of a builtin compares and stores the slot (77 ns to
    1.4 ns); `to<T>`, `double(x)`, `to<float>`, `numerator()` and
    `denominator()` read lattices off the notch's constants.
  - `divmod` on lattices divides builtin integers (95–139 ns to about 2 ns);
    `mul<Out>` and `div<Out>` between lattices round one integer quotient
    (45 ns to 1–2 ns; decimal `div<Out>` 20–35 ns to about 5 ns).
  - A product of two 64-bit values stored back under `clamp` takes the
    endpoint (90 ns to 5 ns).
  - `to_string` of an integer or decimal grid prints with `std::to_chars`
    (52 ns to 6 ns; `per<100>`: 120 ns to 13 ns), and `parse` reads plain
    decimal text in one pass (about 2.5× faster).
  - Grids past 64 bits: decimal text divides by 10^19 through its
    reciprocal (two multiplications per limb) into a stack buffer, and an
    integer grid prints its value without the fraction printer (100 bits:
    169 ns to 49 ns, 1000 bits: 606 ns to 89 ns, at GMP's `mpz_get_str`);
    long division takes the divisor's reciprocal once, and an integer
    quotient is stored as its index without a second division (100 bits:
    47 ns to 28 ns).
  - `dot`, `matrix_vector_product` and `matrix_product` sum the products of
    integer-raw lattices in int64 and round each element once, inline
    (Q2.14: an 8-element `matrix_vector_product` 63 ns to 25 ns, an 8×8
    `matrix_product` 300 ns to 205 ns); short raws keep the vectorized sum.
  - A binary notch 1/2^k prints from the raw (a shift, and the fraction's
    decimals by one multiplication: Q8.8 27 ns to 15 ns, Q2.14 39 ns to
    23 ns), and `operator<<` and `std::format` write integer, decimal and
    binary notches from a stack buffer instead of a `std::string`. `parse`
    of plain decimals stores n/10^d without a gcd and keeps the full grammar
    out of line (decimal grids 27 ns to 12 ns).
  - `sum` and the matrix products add 64-bit unit counts in int64 blocks and
    store the total onto a lattice with one rounded division.
  - A rounded or wrapped store onto an unanchored lattice (Lower off the
    notch's multiples) rounds its slot in integers, past the limits too, and
    so does a rounding wrap of an integer onto a coarse notch: `x *= y` on
    `{{1/2, 201/2}, 1}` under `wrap | round_half_even` 147 ns to 3.6 ns, an
    integer onto a notch of 7/2 under the same policy 38 ns to 1.8 ns. A
    Q16.16 product stored back takes the integer path too (190 ns to 2.5 ns).
  - `div<Out>` and `mul<Out>` between lattices report an overflow from the
    integer quotient, keep their general store out of line, and take the
    integer path for integer notches too: every `div<Out>` row of the
    perfmap at its hand-written twin (decimal grids 5.4 ns to 2.1 ns).
  - A `double` stored onto limits that are doubles passes in range with one
    test (NaN, ±∞ and |v| ≥ 2^64 fail it too), and its cold paths no longer
    take the address of `try_make`'s error: no frame or stack protector on
    the path that succeeds (about 1 ns less per store). `to<float>` decides a
    tie on the double's bits (3.1 ns to 1.2 ns on a decimal grid).
  - A product of two 64-bit values stored back under `wrap` folds its
    128-bit slot by one-limb divisions (105 ns to 5 ns), and the 128-bit
    range checks inline (`clamp`: 5.3 ns to 1.4 ns).
- A dimension is one sorted list of base dimensions, the SI ones among them,
  with no second path for SI. A unit's dimension is interned once, not once
  per factor, and a named unit's is the one it holds. Compile time: the
  catalog interns its dimensions, so including `units.hpp` costs about
  0.1 s more (1.00 s to 1.10 s); a TU of quantity code costs −3 % to +8 %
  (instructions), and `geoalg.test.cpp` compiles in 46 s (was 67 s).
- A quantity that does not convert to another says why: its number would fall
  off the target's grid (store it with `Q{q, round_half_away}` or
  `Q{q, clamp}`, or check it with `exact_cast<Q>(q)`), another dimension, a
  factor of π (`value_cast`), or another kind (`kind_cast`). Before, the
  compiler only reported that no conversion exists, after kilobytes of type.
  It costs about 0.3 % more compile time on quantity code.
- Units compile faster: a quantity's test for its own reference and its
  plain-number test return before the costlier terms, which formed for every
  quantity type. 200 quantity expressions on distinct derived units compile
  in 26 % fewer instructions (71.4 G to 52.9 G, GCC 16, -O0).
- The three papers in `docs/proposal/` name every entity of their synopses
  (no exposition-only placeholders), follow the headers, and carry what SG6
  expects of an R0: revision history, a before/after table, alternatives,
  related papers, proposed polls. Their links point at this release.

### Fixed

- A unit's power of π wrapped at 8 bits: `pow<127>(si::degree) *
  pow<127>(si::arcminute)` held π⁻² instead of π²⁵⁴, silently, at compile
  time. A power of π past ±127 is now a compile error, as a dimension
  exponent past 127 is.

## 0.9.0 — 2026-11-15

The API review: one word and one function per idea, and no old spelling
kept. Nothing throws: a store that can fail names where its failure goes
before it runs. A number enters and leaves a quantity with its unit named, a
unit of your own is one declaration, and `/` is always the exact quotient. An
index goes into `std::mdspan` and the containers as it is, every math
function has one call shape, and the units carry geometric algebra.

### Upgrading from 0.8.0

- Nothing throws. A store either clamps, wraps, takes an alternative value,
  reports, or does not compile: a store the grids cannot prove names its
  channel before it runs (a flag, `x.policy(ec)`, `x.on_error(f)`,
  `T::try_make`, `unsafe`). A constant is checked while compiling. Functions
  that store into an output they name return `std::expected` exactly where
  the result can miss it.

  | Before | Now |
  |---|---|
  | `T x{n}`, `x = n` for a run-time `n` the grids cannot prove (an `int` past the interval, any `double`) | `T::try_make(n)`, `T{n, clamp}`, `x.policy(ec) = n`; a constant `T x{50}` is unchanged |
  | `T x{d, clamp}` for a run-time `double` | `T::try_make<clamp>(d)` or `T{d, make_policy<clamp>(ec)}` (NaN fits no clamp) |
  | `narrow = wide;`, `T x{wide}` | `T::try_make(wide)`, `T{wide, clamp}`, `x.policy(ec) = wide` |
  | `acc += x`, `x *= y`, `++i` where the result may leave the grid | `acc.policy(ec) += x` (one `error` for a loop), a `clamp`/`wrap` type, or `x.on_error(f) += y` |
  | `x /= d`, `x %= d` with `d`'s grid holding 0 | `x.policy(ec) /= d`, or a divisor grid without 0 |
  | `checked_cast<B>(v)` returned `B` | `exact_cast<B>(v)`: `B` where proven, else `std::expected<B, error>` |
  | `mul<Out>`, `div<Out>`, `sum<T>`, `value_cast`, `quantity`'s `sum`, `T::from_index(i)` (now `from_step`), `math::fn_into<Out>(x)` (now `math::fn<Out>(x)`) returned `Out` | `Out` where proven (or under `clamp`/`wrap`), else `std::expected<Out, error>` |
  | `matrix_product`, `matrix_vector_product`, `transform_into` returned `void` | `void` where proven, else `std::expected<void, error>` |
  | `catch (inside_error&)` | the channels above; `inside_error` is only the compile-time diagnostic |
  | the default handler threw `inside_error` | it prints `beman::inside: <message>` and aborts (traps freestanding); preconditions only reach it: a cursor past its end, a raw read off the grid |
  | `std::accumulate(…, T{0})` into a checked `T` | `sum<T>(r)`, or an accumulator type with `clamp` |
  | `math::pow<C>(b, e)` with a base grid reaching 0 into a checked `C` | `C` with `clamp` or `wrap` (no range is bounded there) |

  `x.policy<round_floor>() = 3.7` and a hook's `= 12.25` still take a
  constant. Without exceptions a failed check in a constant expression now
  names its text (it was a bare "call to non-constexpr function").

- A number goes into and out of a quantity with its unit named, where it
  happens. Every form that took a bare number in Q's unit names the unit, or
  takes a quantity:

  | Before | Now |
  |---|---|
  | `Q{42}`, `Q q{v}` | `Q{42, si::metre}`, or `just<42> * si::metre` |
  | `Q{v, clamp}` | `Q{v, si::metre, clamp}`; `Q{q, clamp}` of a quantity is unchanged |
  | `q.numerical_value()` | `q.numerical_value_in(si::metre)` |
  | `Q::try_make(v)` | `Q::try_make(v, si::metre)` |
  | `checked_cast<Q>(v)` | `exact_cast<Q>(q)` of a quantity, or `Q::try_make(v, si::metre)` |
  | `conversion_overflows<Q>(v)`, `conversion_rounds`, `conversion_loses` | `conversion_overflows<Q>(v, si::metre)` |
  | `multivector<I, quantity<i, I>>{3, 4}` | `{3, just<4> * i}`: a blade's part is a quantity |

  Unit one is no exception (`{42, one}`). A number in another unit of the quantity
  is scaled: `minutes{120, si::second}` is 2 min. An inside converts exactly
  first; a plain number is stored once onto Q's grid in the unit named, by
  the rules of every store (`minutes{90, si::second, round_floor}` is 1 min,
  `minutes::try_make(n, si::second)` for a run-time `n`). Each old form is a deleted overload whose
  message names the new one.

- `a / b` and `a % b` no longer depend on the operands' policies: `/` is
  always the exact quotient and `%` the remainder of the truncated quotient.
  A rounded division names its mode where it happens.

  | Before | Now |
  |---|---|
  | `down{7} / d` rounded, because `down` has `round_floor` | `div(down{7}, d, round_floor)`, or a store into a type that rounds: `x /= d`, `down{a / d}` |
  | `a % b` followed the operands' rounding mode | `mod(a, b, round_floor)` |
  | `div(a, b)`, `mod(a, b)`, `divmod(a, b)` took the operands' mode | the mode is the call's: `divmod(a, b, round_floor)`; none means exact `/`, truncated `%` |

- A unit, kind, origin or dimension of your own is one declaration. The
  two-object forms and their types are gone.

  | Before | Now |
  |---|---|
  | `inline constexpr named_unit ftm_def{"ftm", mag<…> * si::metre};` and `unit_c<ftm_def>` | `inline constexpr auto fathom = unit<"ftm", 1.8288_ins * si::metre>;` |
  | `named_unit{"Hz", one / si::second, isq::frequency}` | `unit<"Hz", one / si::second, {.kind = isq::frequency}>` |
  | `quantity_spec depth_def{"depth", isq::length};` and `spec_c<depth_def>` | `kind<"depth", isq::length>` |
  | `quantity_spec{…, is_kind}` | `kind<…, {.distinct = true}>` |
  | `base_dimension d{"currency"}; quantity_spec …; named_unit …;` | `base_unit<"EUR", "currency">`, or `base_dimension<"currency">` with `kind` and `unit` |
  | `point_origin` and `origin_c<o>` | `origin<"ice point", si::absolute_zero + 273.15_ins * si::kelvin>` |
  | `basis_vector e1_def{"e₁", +1};` and `unit_c<e1_def>` | `basis_vector<"e₁", +1>` |
  | `mag<N> * u`, `mag_pi` | the quantity itself, `just<N> * u`; `pi` |
  | `q.quantity_spec`, `quantity_cast<isq::height>(q)` | `q.kind`, `kind_cast<isq::height>(q)` |
  | `isq_defs::…`, `si_defs::…` and the other `*_defs` namespaces | gone: the tags are the entries |

- `rational` and the `_r` literal are no longer part of the API: an exact
  value is an inside. (`detail::rational` remains the library's own 64-bit
  fraction.)

  | Before | Now |
  |---|---|
  | `a < 1.5_r`, `x == 0.1_r` | `a < 1.5_ins`, `x == 0.1_ins` |
  | `inside<{{0, 1}, 1e-18_r}>` | `inside<{{0, 1}, 1e-18_ins}>` |
  | `T{rational{1, 3}}` | `T{just<1, 3>}`; at run time `T{a / b}` with insides `a`, `b` |
  | `rational r = x;` | `x.numerator()`, `x.denominator()` |
  | `mag<rational{1, 100}> * EUR` | `just<1, 100> * EUR` |

- One function where there were two.

  | Before | Now |
  |---|---|
  | `x.as<T>()`, `as<T>(x)` | `x.to<T>()`: a plain `T` where the grid proves the conversion total, else a `std::expected` |
  | `double(x)` and `x.as<double>()` needed a rounding mode | `double(x)` and `x.to<double>()` on every inside, rounded once |
  | `T::try_from_index(i)` | `T::from_step(i)`: a `std::expected` where `i` may miss |
  | `try_value_cast<Q>(q)`, `try_value_cast<Q, F>(q)` | `value_cast<Q>(q)`: a `std::expected` where the store may fail; for flags, cast into a type that has them |
  | `x.to<unsigned>()` of a negative value: `domain_error` | `error::overflow`: it does not fit |

- Renamed, to give each idea one word. No old spelling is kept.

  | Before | Now | Why |
  |---|---|---|
  | `errc`, `errc_message` | `error`, `error_message` | `errc` collided with `std::errc` under two using-directives |
  | `x.index()`, `T::from_index(i)`, `index_t<T>` | `x.step()`, `T::from_step(i)`, `step_t<T>` | an index is now a container index, by its value; the count of notches is a step, as in `step_count_of` |
  | `flags_of<T>` | `policy_of<T>` | it is the policy |
  | `checked_cast<T>(v)` | `exact_cast<T>(v)` | it reports any loss; `checked` is the policy that asks for a channel |
  | `round_nearest` | `round_half_away` | it says where a tie goes, like `round_half_even` |
  | `q4_4`, `q8_8`, `q16_16` | `uq4_4`, `uq8_8`, `uq16_16` | they are unsigned |
  | `math::inv_sqrt_pi` | `math::inv_sqrtpi` | as `std::numbers` |
  | `uint8` … `int64`, `unorm8` …, the counters in `beman::inside` | the same names in `beman::inside::formats` | `using namespace beman::inside::formats;` brings them in on request |
  | `T::from_raw(r)` | `T::from_raw(r, unsafe)` | it is unchecked, and now says so |
  | `dot(ax, ay, bx, by)`, `cross(ax, ay, bx, by)` | `ax * bx + ay * by`, `ax * by - ay * bx` | the operators widen the same way; `dot` is the mdspan one |
  | `beman::inside::inside_error` | `beman::inside::detail::inside_error` | it only names a failed check in a constant expression |

- `inside_mdspan` is gone: a `std::mdspan` takes inside indices itself,
  through the new implicit conversion of an index (below).

  | Before | Now |
  |---|---|
  | `inside_mdspan<T, E, L, A>`, `inside_mdspan{m}` | `std::mdspan<T, E, L, A>`, `m` |
  | `m[r + dr, c + dc]`, held to the extent by the policy of `r + dr` | `m[row{r + dr}, col{c + dc}]`: stored into the index type, by its policy (`clamp` pads, `wrap` is periodic) |
  | an inside index past a dynamic extent reported `error::overflow` to the handler | `std::mdspan`'s precondition (libstdc++ checks it with `_GLIBCXX_ASSERTIONS`) |
  | `v[x.as<std::size_t>()]` | `v[x]` |
  | `b ? x : 0` for an inside `x` on non-negative integers | `b ? x : 0_ins`: the plain form is ambiguous now |

- Every math function has one call shape, and no `_into` name is left. The
  output is deduced unless the call names what it chooses:

  | Before | Now |
  |---|---|
  | `math::fn_into<Out>(x)` | `math::fn<Out>(x)` |
  | `math::pow_base_into<Out, B>(x)` | `math::pow_base<B, Out>(x)` |
  | `math::fn<round_floor>(x)` | the same; flags combine: `math::fn<round_floor, clamp>(x)` |
  | `math::sin_into<math::unit_amplitude<K>>(x)` | also `math::sin<per<K>>(x)`: only the notch named, the range deduced |
  | `units::fn(q)`, `units::fn_into<L>(q)` | `math::fn(q)`, `math::fn<L>(q)`: the unit follows (`math::sqrt<L>(area)` is a length on `L`) |
  | `mul_into<Out>(a, b)`, `mul_into<Out, F>(a, b)` | `mul<Out>(a, b)`, `mul<Out>(a, b, F)`; `div<Out>` likewise |

  `math::fn<C, D>(x)` converts x to `D` first. `math::asin`, `acos` and
  `atan` of a plain inside give a plain inside, as in `<cmath>`; of a
  dimensionless quantity, an angle in rad (`units::asin(x)` gave rad for both).
  `mul<Out>(a, b, F)`'s flag replaces `Out`'s rounding mode, as a call's flag
  does elsewhere (`mul_into<Out, F>` added its bits to `Out`'s).
  `math::abs<Out>(x)` with an `Out` that misses the smallest |x| compiles: a
  result outside `Out` goes through `Out`'s policy, as any store.

### Added

- A point inside (`just<5>`, `1.8288_ins`), a quantity of one and a point of
  one are structural types: they are template arguments.
- An index converts implicitly: an inside whose every value is a
  non-negative integer converts to each builtin integer type that holds its
  whole grid, so `std::mdspan` (indexing, `submdspan` slices, extents),
  `std::array`, `std::span`, `std::vector` and builtin arrays take it as it
  is (`a[i]`, `m[i, j]`, `int n = i`). Nothing narrows, and nothing converts
  to `bool`, a character or a floating type. No builtin operator takes an
  index except the subscript and pointer arithmetic: the bit and shift
  operators and a compound assignment into a builtin number are deleted. A
  grid with a negative or fractional value, and a cursor, do not convert.
- `q *= n` scales a quantity by a builtin integer, and a multivector compares
  with one (`squared_norm(z) == 25`).
- `x += n`, `x -= n`, `x *= n` take a builtin integer, a literal or a
  variable (`brightness += 10`), also through `x.policy(...)` and the hooks.
  The integer counts as an inside on the range of its type; the store back
  follows the rules of every compound assignment.
- `index_for<I, E, r>`: the index type I lies within the static extent of E
  at rank r, as a concept for a `static_assert` or a function's constraint.
  `extents_of<I...>` takes any index type; an extent is the index's Upper + 1.
- `T::from_raw(x, unsafe)` of an inside `x` is a deleted overload with a reason: an
  inside is no raw.
- Geometric algebra on the units (opt-in `<beman/inside/units/geoalg.hpp>`).
  A `basis_vector` is a base dimension of your own and its unit; you state its
  square (+1, -1 or 0), and two different ones anticommute, so G(p, q, r) of
  any signature follows. A product of units carries its sign in the
  magnitude (`e2 * e1` is -1 times e1 e2) and a product of quantities moves
  it to the number; `i * i` is -1 for i := e1 e2, and a product that vanishes
  is the zero `multivector<>`. A sum of different blades is a `multivector`
  whose parts keep their own insides, so every part's range is proved; the
  geometric product, `wedge`, `left_contraction`, `right_contraction`,
  `scalar_product`, `reverse`, `involute`, `conjugate`, `grade<K>`,
  `part(x, u)`, `x.in(u)`, `squared_norm`, `inverse` and `/` (when x times
  its reverse or conjugate is a scalar for every value of its type), `dual`,
  `complement` and `regressive` work on them, and `units/io.hpp` prints
  them. Examples `complex.cpp`, `quaternions.cpp` and
  `geometric_algebra.cpp`; `docs/advanced/geometric-algebra.md`.

- Output specs on every math function: `math::exp<per<(1 << 20)>>(x)` names
  only the output's notch, the range computed on it (tighter than rounding
  the deduced one outward); policy flags (`round_floor`, `clamp`, `wrap`) in
  any order, `math::sin<per<1000>, round_floor>(x)`. A call on a quantity
  names the result's number alone (`math::sqrt<L>(area)`) or the whole
  quantity, whose unit must be the result's.

- `math::exp(x)` of a multivector (or a quantity of one blade) whose
  non-scalar parts anticommute: the closed form
  e^a·(cos λ + y·sin λ/λ), its hyperbolic and nilpotent cases, and their
  mixtures, with every part of CoDomain correctly rounded, as the scalar
  functions are (double, double-double and integer tiers; constant
  evaluation). Complex numbers, quaternion rotors, boosts and dual numbers
  alike: a rotor onto a 2^-20 grid costs about what `std::sqrt`, `std::sin`,
  `std::cos` and three products cost in `double`. The deduced output bounds
  every part at compile time (`math::exp<per<(1 << 20)>>(bivector)` is a
  rotor), and `math::exp<C>(x)` takes a multivector or one number for every
  part. An argument without the closed form (e1 e2 + e3 e4 in 4-D) is a
  deleted overload with the reason.

### Changed

- A sum, comparison or remainder of quantities whose dimensions differ only
  in basis vectors has its own reason, and a dimension holds a basis vector's
  exponent mod 2.

- A dimension holds any number of base dimensions of your own (it held at
  most 4): a unit of gold·HP·MP·stamina·XP·px·packets·tokens is one
  dimension. The list is interned with `std::define_static_array`, as big
  grid numbers are; SI-only dimensions intern nothing. `dimension`'s
  `User`/`UserSize` members became `UserDim`, `UserExp` and `UserSize`.

## 0.8.0 — 2026-11-07

The API freeze review: one spelling per flag, implementation names out of the
public namespaces, and result types that hold exactly the values an operation
can produce. No 64-bit limit is left, at run time or in a spelling, and the
`imax`/`umax` names went with them; a run-time error is a zero divisor, a store
that does not fit, or input text; `std::mdspan` support and counting and number
theory in `math`.

### Upgrading from 0.7.0

- `snap` is gone: write `round_toward_zero`, its other name. The flag and its
  bit are unchanged, so `inside<G, snap>` becomes `inside<G, round_toward_zero>`
  and `x.policy<snap>()` becomes `x.policy<round_toward_zero>()`; diagnostics
  name `policy<round_toward_zero>()`.
- `none` is gone: write `checked`, the default policy (both were 0).
- Moved into `detail`, as implementation: `math::adaptive` (the math functions
  stay in `math`), `math::fmod_nonzero` (call `math::fmod_into`), the free hook
  factories `on_clamp`, `on_wrap`, `on_error` with `on_clamp_t`, `on_wrap_t`,
  `on_error_t` and `no_action` (the members `x.on_clamp(f)`, `x.on_wrap(f)`,
  `x.on_error(f)` stay), `is_inside_v` (use `insidable`), `numeric`,
  `builtin_arithmetic`, `grid_number_like`, `has_any_flag`, `is_checked`,
  `range_handled` and `inside_assignable_why` (use `explain_assignable`).
- In `units`, moved into `units::detail`: `is_quantity_v` (use
  `quantity_like`), `is_quantity_point_v`, `is_reference_tag_v`,
  `is_unit_tag_v`, `spec_operand` and `expr_of`.
- `x.numerator()` and `x.denominator()` return insides on the integers
  (`numerator_grid`, `denominator_grid`) instead of `imax` or a wide integer;
  on an integer grid the numerator is the value itself. `.as<std::int64_t>()` reads
  the old value; comparisons with integers are unchanged.
- Grid-number arithmetic is `consteval`: the operators of `grid_number`, the
  grid and interval operators, and `grid::step_count()`, `slot_bits()`,
  `value_unit()`. `N - 1` with a constant `N` is evaluated while compiling
  wherever it appears; with a run-time operand it no longer compiles (it
  could only fail at run time past 64 bits). Count at run time with insides:
  `step_count_of<T>`, `x.index()`, `T::from_index(i)`.
- `grid::max_index()` and `grid::max_index_representable()` moved into
  `detail` (they read 0 past 2⁶⁴): use `step_count_of<T>`.
- A run-time error is now a zero divisor, a store that does not fit, or input
  from outside the type system (an `int`, a `double`, text); the rest moved
  to compile time:
  - `rational`'s arithmetic is `consteval`, like a grid number's: `+ − * /`
    and its compound assignments. An overflow is a compile error, so the
    result is a plain `rational` (it was an `expected` that could hold no
    error): drop the `*` or `.value()` on `p / q`. The conversion from an
    `expected<rational, errc>`, the comparisons with one and `+ − * /` on
    `expected<rational, errc>` operands are gone. At run time an exact value
    is an inside. `add_unchecked`,
    `mul_unchecked`, `div_unchecked`, `inv_unchecked` and `inv` are no
    longer members of `rational` (they are library-internal).
  - An inside's compound assignment takes no `rational`: write
    `x += 0.5_ins` or `x += just<1, 2>`, as the binary operators already
    required.
  - `math::sqrt` and `sqrt_into` of a grid that reaches below 0 do not
    compile (take `abs(x)`, or store `x` into a non-negative grid first);
    neither does `math::pow` with a base grid below 0 (`pown<E>` takes a
    negative base) or `math::tan` of an interval that holds a pole.
  - `math::tan` returns a plain inside, its range over the input's branch
    (was an `expected` on [−1024, 1024]); `math::pow` returns an `expected`
    only when 0 to a negative power is possible. `tan_into<Out>` and
    `pow_into<Out>` report a result past `Out` through `Out`'s policy, as
    every `_into` form does (the default throws `inside_error`).
  - `wrap` onto a one-point grid does not compile: a point has no period.
- `to<T>()` returns a plain `T` where it cannot fail (every value of the grid
  is an integer within `T`'s limits, or the call names a rounding; every
  floating-point `T`): drop the `.value()` or `*` there.
- A zero denominator is `errc::division_by_zero` everywhere (`rational{1, 0}`
  was `domain_error`); a denominator of `INT64_MIN` is `overflow`.
- `grid::try_make` is removed: a grid is a compile-time value (an inside's
  template argument, never built at run time), and a malformed grid is a
  compile error that names the broken rule.

- The mathematical constants (`math::pi`, `math::e`, … 18 of them) are no
  longer points on 64-bit rationals but `math::constant` objects, computed
  while compiling at the precision each use needs: `Out o = math::pi` rounds
  π correctly onto `Out` (which needs a rounding mode), `x * math::pi` takes
  π to `x`'s resolution, `x < math::pi` compares exactly, and
  `math::pi.within<eps>` is the point within `eps`. `rational{math::pi}`
  and `decltype(math::pi)` as a grid no longer compile: store the constant
  into an inside.
- The `int64` alias is `std::int64_t`'s whole range, [−2⁶³, 2⁶³ − 1] (it
  stopped at −(2⁶³ − 1)); its negation's type reaches 2⁶³ and stores a wider
  raw.
- The on_wrap carry is exact: its grid spans every carry of the source kind
  (a double's whole range divided by the period: an inside past 64 bits), so
  its type may be wider than before; nothing saturates at int64.
- `imax` and `umax` are gone: write `std::int64_t` and `std::uint64_t`,
  which they were. The iterators of `values<T>` and `inside_range` and a
  cursor's `difference_type` are `std::ptrdiff_t` (the same type on 64-bit
  targets), and `inside_range::slot_count` is a `std::size_t`.
- `trunc`, `floor`, `ceil` and `round` of a `rational` raise
  `errc::overflow` when the result passes int64 (they wrapped), and
  `rational(num, den)` takes any two integers, raising `overflow` for a
  `den` past int64.

### Changed

Result types are narrower where the old ones held values the operation can
never produce; the values are unchanged, and the new types convert to the old
ones implicitly.

- `a % b` and `divmod`'s remainder: bounded by the dividend too, with the sign
  the rounding mode allows. `inside<{0, 3}> % inside<{1, 100}>` is
  `inside<{0, 3}>` (was `{0, 99}`); under `round_floor` with a positive
  divisor the remainder is never negative.
- `min(a, b)` and `max(a, b)` of two grids: `[min of the lowers, min of the
  uppers]` and `[max of the lowers, max of the uppers]` instead of the hull.
  `std::common_type` is still the hull.
- `math::abs` of a grid without 0 starts at the least magnitude
  (`abs` of `[5, 10]` is `[5, 10]`, was `[0, 10]`); an even `math::pown`
  is never below 0 (`pown<2>` of `[−10, 10]` is `[0, 100]`, was `[−100, 100]`).
- `lerp(a, b, t)` with `t` in [0, 1]: the hull of `a`'s and `b`'s ranges
  (was the interval of `a + (b − a)·t`, wider on both sides). On quantities
  it runs in the common unit, like `min` and `max`.

- The deduced math functions round to nearest when the input names no
  rounding mode (they did not compile); the output type carries the mode.

- No 64-bit limit is left at run time or in a spelling (only `rational` and
  `_r`, a 64-bit fraction by definition, stay 64-bit):
  - `per<D>` and `just<N, D>` take a grid-number `D` of any size; `_g` reads
    the whole literal grammar (`0x1p-70_g`, `0b1010_g`, `0x1.8p3_g`), and
    `_ins` is its point (`18446744073709551616_ins`).
  - `pow_base<Base>` takes a grid-number base of any size (one past 64 bits
    takes the integer engine); `clamp_counter`, `wrap_counter` and
    `unit_amplitude` take any limit.
  - `factorial`, `binomial`, `falling_factorial`, `rising_factorial` and
    `multinomial` take counts of any size (the 16384-bit result cap stays).
  - `values<T>` over a grid of more than 2⁶³ values (`uint64`, `int64`, a
    grid past 64 bits) is a bidirectional range without a size.
  - The integer format types (`{:x}`, `{:#b}`, `{:o}`, `{:d}`) work on
    integer grids past `int64`.
  - `raw_accessor` views `uint64` raws and wide raws.
  - `pow` detects exact results of any root degree, sized from the output
    (`(2^128)^(1/128)` is 2 exactly, decided, not a capped guess).

### Added

- `%`, `mod` and `divmod` on fractional grids: on two lattices the
  remainder lies on the lattice of the gcd of their steps, exactly, under
  every rounding mode (`7.5 % (4/3)` is 5/6). `math::gcd` and `math::lcm` on
  fractional lattices too (`gcd(3/2, 4/3)` is 1/6, `lcm` 12). Continuous
  grids stay rejected.
- `std::mdspan` support (opt-in `<beman/inside/inside/mdspan.hpp>` and
  `<beman/inside/units/mdspan.hpp>`): `inside_mdspan`, a `std::mdspan` that
  takes inside indices (no check when the index type lies within a static
  extent, else the index's policy: `clamp` pads, `wrap` is periodic);
  `extents_of<I...>`, `extent_index_t` and `indices(m)`; `value_accessor`
  and `raw_accessor`, views of plain or raw buffers; exact `sum`, `dot`,
  `matrix_vector_product`, `matrix_product` and `transform_into`, each output
  stored once by its policy; quantities and `units::view_in`. Examples
  `image.cpp` and `matrix.cpp`. The single header guards them with
  `BEMAN_INSIDE_NO_MDSPAN`.
- Counting and number theory in `math` (`<beman/inside/math/integer.hpp>`):
  `factorial`, `binomial`, `falling_factorial`, `rising_factorial`,
  `multinomial`, `gcd` and `lcm`, each with an `_into<Out>` form. Results are
  exact, and each result type is the range the inputs can produce
  (`factorial` of `inside<{0, 20}>` is `inside<{1, 20!}>`), past 64 bits too;
  a result past 16384 bits does not compile. `examples/combinatorics.cpp`
  uses them instead of its hand-written factorial and binomial.
- Run-time counting on any grid, past 2⁶⁴ points too: `x.index()` gives the
  notch index as an `index_t<T>` = `inside<{0, step_count}>` (T's raw type,
  a copy); `T::from_index(i)`, `from_index(i, policy)` and
  `try_from_index(i)` go back; `step_count_of<T>` is the step count as a
  point inside.
- The literals `_ins`, `_r` and `_g` live in the inline namespace
  `beman::inside::literals`, so `using namespace beman::inside::literals;`
  brings only them; `using namespace beman::inside;` still brings them too.

### Tests

- The suite is organized by topic: 21 GTest executables instead of 78
  (grid, storage, assignment, policies, arithmetic, division, conversions,
  text, ranges, big_grids, internals, math_engine, math, units, mdspan, …).
  The cases of the former audit and bug-hunt files live with the topic
  they test, named after the behaviour they pin.
- The compile-fail cases run the compiler directly and in parallel, and
  the exhaustive sweeps (the math kernels' proved bounds, wide_int's
  exhaustive division, the Q-format compound sweeps) run in optimized
  builds only: a Debug `ctest` takes about 9 s instead of 88 s.
- `find_grids` (the examples' certified pairs) needs an unoptimized build
  and about 20 s: it runs with `-DBEMAN_INSIDE_SLOW_TESTS=ON`, in the
  weekly CI run.
- Run-time oracles compute with `test::exact` (tests/beman/inside/exact.hpp),
  fractions of 2048-bit integers that do not overflow, so two fuzz properties
  no longer skip cases where the old 64-bit oracle overflowed.
- The certified `tan` pairs moved to two branch grids, and the `sqrt` pair
  over a grid that crosses 0 went: 58 certified pairs (every other hash is
  unchanged).
- A reachability audit (run-time coverage over the suite, and a probe of
  which `if constexpr` arms any test instantiates) removed the arms no input
  can reach and added a test for each reachable arm no test reached
  (`reached_arms_tests` in the topic files, and compile-fail cases for each
  literal error).

### Fixed

- A store that rounds a value just past Upper onto a 64-bit-raw grid whose
  span passes 2⁶⁴ threw `std::bad_expected_access`.
- `sum<Target>` of continuous elements reported overflow when a partial
  sum's denominator passed 64 bits, however small the total; it adds exactly
  now, over lcm(1..D) for the elements' bound D (at most 4096 bits; a larger
  bound does not compile).
- `x += rational{1, 3}` on a fine grid reported overflow where the exact sum
  rounds onto the grid (now removed, see above).
- `conversion_rounds`, `conversion_overflows` and `parse_exact` on a
  continuous grid whose bound passes 64 bits but whose limits do not
  (`{{0, 1}, max_denominator{2^70}}`) terminated: the 64-bit path read the
  bound as a 64-bit rational inside a `noexcept` function. Such a grid takes
  the exact path.
- Writing through a `value_accessor<N, double>` (or any floating-point
  element) did not compile.

- A builtin integer past 64 bits (`__int128` under the GNU dialects, where
  it is `std::integral`) was truncated: `inside<{0, 100}>{2^70 + 5}` stored
  5, `inside{5} == 2^70 + 5` held, and `to<__int128>()` of a negative value
  failed. Stores, comparisons, `to`/`as`, `from_index` and grid numbers take
  it exactly; `rational` reports it as overflow; `uniform` takes a
  generator wider than 64 bits.
- The on_wrap carry saturated at int64: wrapping 2⁷⁰ into `{0, 9}` reported
  2⁶³ − 1 (see Upgrading).
- A cursor over an index raw whose grid numbers pass 64 bits did not
  compile.

- Values past 64 bits held in one 64-bit word (an audit of every
  `imax`/`umax` use):
  - `sum<Target>` over a narrow raw far from 0 (`{2^70, 2^70 + 100}`, a
    `uint8` raw) lost `n·2^70`; over an unanchored grid with a notch past 64
    bits it lost every notch.
  - `conversion_overflows`/`conversion_rounds` on a grid of more than 2⁶⁴
    slots took a value that rounds onto Upper for an overflow.
  - A store that rounds onto an anchored grid whose Lower/Notch passes int64
    rounded ties up, toward zero down and half_even to odd indices; onto an
    unanchored one whose −Lower/Notch is no 64-bit rational it did not
    compile.
  - `math::abs` and `math::copysign` of a `uint64` value past 2⁶³ were wrong
    (`abs(2⁶⁴ − 1)` was 1), and `copysign(INT64_MIN, s)` with an `s` never
    negative overflowed.
  - `pow_base<Base>` with a builtin `Base` past int64 did not compile with
    the double tiers on; an `__int128` `Base` got the bit width of its low
    limb.
  - The math table tier overflowed (signed) on an input straddling 2⁶³.
  - `tan` with |tan x| past 2³¹ (an output range past ±2³¹, x near a pole)
    took a slot up to 13 off: its error bound saturated at 64 bits. It
    moves to a coarser scale now; checked against exact values near the
    pole.
  - `trunc(rational{2⁶⁴ − 1})` was −1 and `rational(1, 2⁶⁴ − 1)` was −1
    (see Upgrading).
  - `sin`/`cos` of a quantity in a π unit whose factor passes a 64-bit
    rational did not compile.

## 0.7.0 — 2026-11-03

Safer defaults (every store checked unless `unsafe`, a defined default value,
no implicit narrowing), the headers in three components (`inside`, `math`,
`units`), constraints that answer honestly, quantities on a par with insides,
faster division and math kernels, and the docs in three levels.

### Upgrading from 0.6.0

- The headers live in three components: `inside.hpp` and `inside/`,
  `math.hpp` and `math/`, `units.hpp` and `units/`. The umbrellas
  `<beman/inside/inside.hpp>` and `<beman/inside/units.hpp>` are unchanged;
  other includes move:

  | Before | Now |
  |---|---|
  | `beman/inside/cmath.hpp` | `beman/inside/math.hpp` |
  | `beman/inside/io.hpp`, `random.hpp`, `formats.hpp` | `beman/inside/inside/io.hpp`, `inside/random.hpp`, `inside/formats.hpp` |
  | `beman/inside/grid.hpp`, `interval.hpp`, `casts.hpp`, … | `beman/inside/inside/grid.hpp`, … |
  | `beman/inside/units_io.hpp`, `units_math.hpp` | `beman/inside/units/io.hpp`, `units/math.hpp` |
  | `beman/inside/constants.hpp` | `beman/inside/units/constants.hpp` (physical) and `beman/inside/math/constants.hpp` (`math::pi` & co., without units) |
  | `beman/inside/detail/…` | `beman/inside/inside/detail/…`, `beman/inside/math/detail/…` (internal) |
  | `beman/inside/core.hpp`, `numbers.hpp`, `policy.hpp` | internal: `inside/detail/core.hpp`, `numbers.hpp`, `call_policy.hpp` |
  | `beman/inside/detail/compare.hpp` | `beman/inside/inside/compare.hpp` (public) |

  `units.hpp` is now `units/core.hpp` (the machinery) plus `units/systems.hpp`
  (the ISQ and SI catalog); units of your own need only `units/core.hpp`.

- A default-constructed inside is no longer uninitialized: `T x;` and `T{}`
  are 0, or Lower on a grid without 0, and no inside is trivially
  default-constructible.
- `rational{}` and `rational r;` are 0 (0/1), and `==` / `<=>` compare
  values, so a `rational` written through `Num`/`Den` compares by its value.
- An inside no longer converts to `imax` implicitly. Read an integer with
  `as<T>()` (no check is left where `T` holds the grid) or `to<T>()`:
  `int i = b;` becomes `int i = b.as<int>();`, `vec[b]` becomes
  `vec[b.as<std::size_t>()]`, `static_cast<imax>(b)` becomes `b.as<imax>()`.
  A hook parameter typed `imax` takes `auto` and reads it with `as<imax>(c)`.
- `ignore_range` and `ignore_zero` are gone: write `unsafe`, the one opt-out
  of the runtime checks, or give a divisor a grid without 0.
- `checked` has no bits: `inside<G>`, `inside<G, none>` and
  `inside<G, checked>` are one type, so mangled names change and a policy
  prints as `0` instead of `17179869184`.
- An inside rejects a policy with bits no flag names or with two rounding
  modes (`round_floor | round_ceil`); build policies from the flags.
- `add_overflow`, `sub_overflow` and `mul_overflow` are internal
  (`beman::inside::detail`); use `std::ckd_add` & co. or the builtins.
- The class `policy<F, E>` is `detail::call_policy<F, E>`: write
  `make_policy<F>()` / `make_policy<F>(ec)`, or pass a flag.
- Fewer ways to store a value. The removed spellings and their replacements:

  | Before | Now |
  |---|---|
  | `x.with_clamp()`, `x.with_wrap()` | `x.policy<clamp>()`, `x.policy<wrap>()` |
  | `x.with_snap<M>()`, `x.with_snap()` | `x.policy<M>()`, `x.policy<snap>()` |
  | `clamp_cast<T>(v)`, `clamp_cast<T, R>(v)` | `T{v, clamp}`, `T{v, clamp \| R}` |
  | `wrap_cast<T>(v)` | `T{v, wrap}` |
  | `unchecked_cast<T>(v)` | `T{v, unsafe}` |
  | `clamp_cast<Q>(x)`, `wrap_cast<Q>(x)` (quantities) | `Q{x, clamp}`, `Q{x, wrap}` |
  | `T x = a / b;`, `x = a / b;`, `x += a / b;` (an `expected`) | `T::try_make(a / b)`, or check it and store `*e` |
  | `div(a, b, rounded_floor)`, `B{v, clamped}` & co. | `div(a, b, round_floor)`, `B{v, clamp}` |

  The flags of the constructor `T{v, F}` replace `T`'s own of the same kind
  (a rounding mode, clamp or wrap). `checked_cast<T>(v)` stays.
- The CMake option `BEMAN_INSIDE_STRICT_SFINAE` is gone: its behaviour, honest
  traits, is now the only one. An impossible store's message names the
  failing clause; `explain_assignable<To, From>` prints the grids' numbers.

### Changed

- Default construction stores a value of the grid: 0 when the grid holds 0,
  else Lower. Before, `T x;` left the raw uninitialized and `T{}` zero-filled
  it, which on `{5, 100}` read as 0, on a Q1.14 sample as −1, and on a
  continuous grid as the fraction 0/0. A failed error-code construction,
  `T x(v, make_policy(ec))`, now keeps that default value.
- An inside no longer stores a `std::expected`: `T x = a / b;`, `x = a / b;`,
  `x += a / b;` and `x.policy(ec) = a / b;` are deleted overloads (they threw
  `std::bad_expected_access` before). Check the `expected` and store `*e`, or
  call `T::try_make(a / b)`, which passes the error on. `rational`'s sinks
  (the converting constructor, `+= -= *= /=`, `<=>` against an `expected`)
  raise through the error handler instead of `std::bad_expected_access`.
- The error handler is atomic, with default visibility: one thread may install
  a handler while others raise, and shared libraries share it.
- An inside no longer compares with a floating-point value (`x == 0.1`,
  `x < 1.5`): 0.1 is not 1/10 in binary, so an inside holding 1/10 compared
  unequal to 0.1. Compare with `0.1_r`, `just<1, 10>` or an inside.
- An inside (or an `expected` of one) combined with a `rational` by `+ - * / %`
  is a deleted overload: through `operator rational()` it silently became an
  `expected<rational, errc>` without a grid. Write the constant as
  `just<1, 2>` or `0.5_ins`; `x += 0.5_r` still stores into `x`'s grid.
- A quantity's `on_clamp` hook gets the overshoot as a quantity in its unit
  and kind (it was the bare number): `f(q, over)` with `over` printing as
  "-163 HP". `on_wrap`'s carry stays a count of periods.
- A result of an operator keeps the policy its operands share (a point with
  the default policy, such as `2_ins`, counts as neutral; different policies
  give the default). Before, `+ - *` returned the default policy, so with
  `inside<{0, 10}, round_floor> a{7}`, `a / 2_ins` was 3 but
  `(a + 0_ins) / 2_ins` was 7/2; both are 3 now.
- The `on_clamp` overshoot is an inside for every source kind, as the
  `on_wrap` carry already was, and exact: the source minus the limit. Before,
  it was an `imax` from an integer (saturated), a `double` from a `double`
  (computed in floating point), a `rational` from a `rational` (0 when the
  difference left 64 bits), and an inside only from an inside. Its grid holds
  every value of the source kind minus either limit; from a `double` that is
  an inside of about 2100 bits. ±∞ reports the end of that grid. A hook typed
  `imax` reads it with `as<imax>(over)`.
- A store, operator or free function that cannot compile is a deleted
  overload with the reason, everywhere: an impossible store (a disjoint
  interval, an off-notch source), an inside with a raw scalar (`x + 1`), and
  a hook given to `add` … `divmod`. `std::is_constructible`,
  `std::convertible_to` and `requires` probes now answer `false` for them; a
  `static_assert` body made them answer `true` and fail on use.
- `unsafe` is the one opt-out of the runtime checks, and it wins over
  `checked` wherever it appears (`unsafe` is now `unsafe_marker | snap`).
  `unsafe | checked` was documented to turn the checks back on, but the range
  check stayed off.

### Added

- `beman::inside::grid_number`, the type of a grid's limits, notch and bound,
  of `_g` and of `lower_of<T>`: it was reachable only as
  `detail::grid_rational`.

- Quantities catch up with insides: `q.policy<F>()` and `q.policy(ec)` (their
  handles, and the hooks', take `*=` and `/=` too), `checked_cast<Q>(x)`,
  `min`, `max` and `midpoint` in the common unit, `q.as<T>()` / `q.to<T>()`
  and the free `as<T>(q)` / `to<T>(q)` for a dimensionless quantity, and
  `uniform<Q>(rng)` in the new opt-in `<beman/inside/units/random.hpp>`. A
  test lists every inside function by reflection, so a new one needs a
  quantity form or a reason.
- `add`, `sub`, `mul`, `div` and `mod` take quantities, with a per-call
  policy, a flag or an `errc&` as on insides: `div(d, t, round_floor)`. Sums
  run in the common unit; products and quotients multiply the units, and a
  number scales. A hook is a deleted overload with the reason.
- `cursor<Q, Step>`, `values<Q>` and `end(t)` take quantities: they step over
  the number's grid and yield quantities, Step a number in Q's unit
  (`for (cursor<db_t, 3> n; n != end(n); ++n)`). One trait,
  `detail::stepping`, serves both kinds, so no twin in `units::` collides
  under two using-directives.
- `std::hash<Q>` and `std::numeric_limits<Q>` for quantities: the number's,
  with `min()`, `max()`, `lowest()`, `epsilon()` and `round_error()` as
  quantities in Q's unit.

- `on_clamp` and `on_wrap` work on a continuous grid past 64 bits and for a
  source past 64 bits (such as a wide inside) into a continuous inside; both
  were a `static_assert`. The `on_wrap` carry grid is computed on grid
  numbers, so a notched grid past 64 bits takes `on_wrap` too (it did not
  compile).
- `+`, `-` and `*` of an operand past 64 bits whose result is a continuous
  grid within 64 bits (`{2^64, 2^64 + 4}` plus a continuous
  `{-2^64, -2^64 + 4}`): it was a deleted overload, now the wide kernels
  compute it.

- A flag is also a call's policy: each flag is a constant of its own type
  that converts to `policy_flag`, so `round_floor` is a template argument
  (`inside<G, round_floor>`), combines with `|`, and is the last argument of
  `add` … `divmod` or a constructor's second argument.

### Performance

- A store that rounds a rational onto a notch divides once (it divided
  twice): a Q8.8 store from a rational takes 2.1 ns instead of 4.1.
- `div_into` onto a Q-format grid needs no gcd and one division:
  `div_into<1/16>` of two integers 90 → 30 ins/op (8.3 → 2.1 ns), its
  `std::expected` form 197 → 34.
- `x += r` and `x -= r` with a `rational` on a binary Q format divide no
  more (two divisions became shifts): 2.0 → 1.3 ns on Q8.8.
- Products and quotients of dyadic rationals cancel by shifts, without a
  gcd: rational `*` 195 → 78 ins/op, a continuous-grid product 9.2 → 2.2 ns,
  a quotient 19.4 → 9.7 ns. A rational comparison is one 128-bit
  cross-multiplication, with no division against an integer.
- `sum` adds 32-bit raws in 32-bit lanes and `inside_range` counts in 32
  bits where they fit: both run at native speed (`sum<checked>` 2.47 → 1.22
  instructions per element).
- `asin` and `acos` have their own double kernel, a minimax polynomial
  with no division (one sqrt past ½) instead of atan with up to three
  divisions: `asin` 8.9 → 4.0 ns, `acos` 8.7 → 3.3 ns on 2^-14 grids.
  `atan` and `atan2` reduce with at most one division (`atan2` 7.7 → 6.7 ns).
- `exp`, `log` and `atan` in the double tier (and what builds on them:
  `exp2`, `pow`, `cbrt`, the hyperbolics, `log2`, `log10`, `atan2`) evaluate
  minimax polynomials instead of Taylor series: 2–5 fewer terms (exp 11 → 9
  at 39 bits, 15 → 13 at full size), 3–13% faster.
- The double tier's minimax fits are generated by
  `tests/beman/inside/minimax/gen.py` with Sollya, which certifies each fit's
  error bound (`supnorm`); the generated header is plain C++, and nothing
  else needs Sollya.
- The fast paths of the math functions, of rational stores and of `+=` with
  a rational keep their inputs in registers: no stack canary under
  `-fstack-protector-strong` (the default of Ubuntu's GCC), 1–5 fewer
  instructions on every math function.
- `x += r` and `x -= r` with a `rational` on a Q-format grid: 12 fewer
  instructions per call (`+= rational{k, 256}` on Q8.8: 41.8 → 28.8 ins/op).
  The notch count came back as an `optional<imax>`, which GCC 16 kept in
  memory; it is now a bool and an out-parameter, with a branchless sign.

### Removed

- The named policies `rounded_toward_zero`, `rounded_nearest`, `rounded_floor`,
  `rounded_ceil`, `rounded_half_even`, `clamped` and `wrapped`: they repeated
  the flags under a second name.
- The option `BEMAN_INSIDE_STRICT_SFINAE` and its CI cells.
- The flags `ignore_range` and `ignore_zero`: each turned a runtime check off
  without saying `unsafe`. They compiled to the same code as `unsafe`.
- The macros `BEMAN_INSIDE_MAX_FRACTION_BITS` and
  `BEMAN_INSIDE_MATH_TABLE_SLOTS`: the limits are fixed at 1024 bits and 256
  slots, so translation units built with different values can no longer form
  different types and tables in one program. An instrumented build
  (`BEMAN_INSIDE_MATH_INSTRUMENT`) has no table path, so its counters, and
  the certify tool, see every call.
- The implicit `operator imax()`. It narrowed silently into smaller built-ins:
  `int i = b;` on a grid past `int` truncated, and `unsigned char c = b;` on
  `{-5, 5}` read −1 as 255, with no warning under `-Wall -Wextra`.

### Fixed

- The docs said a quantity's `++` adds one unit; it steps one notch of the
  number, as on an inside, and now say so.
- An inside had no unary `+`, so `+q` on a quantity did not compile (its
  `operator+()` was ill-formed for every number). `+x` is now `x`, for both.
- `++` and `--` on a grid without a notch were a `static_assert` body, so a
  `requires` probe said they existed. They are deleted overloads with the
  reason now. A new test instantiates the class templates explicitly, which
  compiles every member whose constraints hold, as some compilers do while
  reflecting on a class.
- A `double` past the magnitude of a grid past 64 bits stood in as a value
  just past the grid, which a wrap then folded: `inside<{-0x1p70, 0x1p70},
  wrap>{-0x1p72}` was 4 instead of 2. A wrap, and an `on_clamp` overshoot, now
  use the double's exact value.

### Documentation

- The docs are rewritten in three levels: [Getting started](docs/getting-started.md),
  seven short guides in `docs/guide/`, and the details in `docs/advanced/`.
  [docs/README.md](docs/README.md) maps every page, header and example. The
  README and CONTRIBUTING.md no longer follow the Beman exemplar template.
- The [Compiler Explorer example](https://godbolt.org/z/MafnPMMxh) uses the
  number, the math and the units together, with the single header from `main`.
- Pages that moved:

  | Before | Now |
  |---|---|
  | `docs/tutorial.md` | `docs/getting-started.md` |
  | `docs/policies.md` | `docs/guide/policies.md`, `docs/advanced/hooks-and-errors.md` |
  | `docs/arithmetic.md` | `docs/guide/arithmetic.md`, `docs/advanced/exact-arithmetic.md` |
  | `docs/conversions.md` | `docs/guide/conversions.md`, `docs/advanced/text.md` |
  | `docs/storage.md` | `docs/guide/grids.md`, `docs/guide/ranges.md`, `docs/advanced/storage.md` |
  | `docs/units.md` | `docs/guide/units.md`, `docs/advanced/units-model.md` |
  | `docs/math.md` | `docs/guide/math.md`, `docs/advanced/math-engine.md` |
  | `docs/constants.md`, `fixed-point.md`, `determinism.md`, `certify.md`, `freestanding.md`, `diagnostics.md`, `single-header.md` | the same names in `docs/advanced/` |

- Corrected: quantities have `std::hash` and `std::numeric_limits`; a quotient
  never reports `errc::overflow` (past 1024 bits it has no type); `%` on a
  grid of non-integers and a compound assignment from a `std::expected` are
  deleted overloads; `divmod` takes values past `imax`; a hook reads its carry
  with `as<imax>(c)`; `BEMAN_INSIDE_NO_STRING` drops only the text headers;
  the double tier's minimax coefficients are generated offline (Sollya); the
  fine-grid math speeds are measured again.

## 0.6.0 — 2026-10-30

The first C++26-only release: it needs static reflection (GCC 16 with
`-freflection`). 0.5.0 stays the release for C++23 compilers; the tag
`preCPP26` is the last C++23 state of main.

### Upgrading from 0.5.0

- Build with GCC 16 and `-std=c++26 -freflection` (the CMake target adds the
  flag). Clang, AppleClang, MSVC and C++23 builds stay on 0.5.0.
- A continuous grid names its denominator bound:
  `inside<{{0, 1}, max_denominator{1000}}>`, not `inside<{{0, 1}, 0}>`.
- `to<int>()` and `as<int>()` of a fractional value need a rounding:
  `to<int, round_floor>()`, or a rounding policy on the type.
- `on_overflow` and `x.with(...)` are gone: `+ - * /` cannot overflow, and a
  store takes one hook (`x.on_clamp(f)`, `x.on_wrap(f)`, `x.on_error(f)`).
- Code that prints a quantity includes `<beman/inside/units_io.hpp>`.
- `rational`'s `Numerator` / `Denominator` are `Num` / `Den`, and
  `grid::slot_count()` is `grid::step_count()`.

### Changed

- Requires C++26 with static reflection: GCC 16 with `-freflection` (the
  CMake target adds it; configuring fails without it). C++23, Clang,
  AppleClang and MSVC are no longer supported, and `-ffreestanding` waits
  for a freestanding `<meta>` ([freestanding.md](docs/advanced/freestanding.md)).
- Grid numbers have any size, always: the 64-bit grid fallback,
  `BEMAN_INSIDE_BIG_GRIDS` and `BEMAN_INSIDE_REFLECTION` are gone, and so
  are the diagnostics for results past the 64-bit grid numbers.
- `grid` and `interval` `+ - *` and `hull` return plain values (they cannot
  fail); `/` still returns `std::expected`. `common_inside_t` and
  `std::common_type` always have a type.
- The `small_grids_v2` / `big_grids_v2` ABI namespaces are gone.
- `inside(value, errc&)` is a deleted constructor with the reason.
- `grid::slot_count()` is `grid::step_count()`: it returns (Upper − Lower)/Notch,
  the number of steps, one less than the number of values (255 for `uint8`).
- `rational`'s members are `Num` and `Den` (were `Numerator` and
  `Denominator`), as in every other fraction type of the library and in
  `std::ratio`.
- Quantity text is in the new `units_io.hpp` (`to_string`, `<<`,
  `std::format`, `unit_symbol`, `parse<Q>`), as `io.hpp` is for insides:
  `units.hpp` no longer includes `io.hpp`, `<format>` or `<ostream>`, so it
  parses in 0.72 s instead of 1.13 s, and `BEMAN_INSIDE_NO_STRING` keeps the
  units. Code that prints a quantity includes `units_io.hpp`.
- The umbrella `inside.hpp` includes `numeric_limits.hpp`: without it a TU
  silently got the primary `std::numeric_limits` for an inside, and an ODR
  violation beside a TU that had the specialization.
- `on_overflow` is removed: arithmetic on insides cannot overflow (continuous
  grids have a bound, and a quotient always fits its result type). A zero
  divisor in the free `div`, `mod` and `divmod` stays in the returned
  `expected`, as for `/`; the free functions take a policy or an `errc&`, no
  hook. A compound op's failure (a zero divisor in `/=`, a `rational`
  right-hand side past 64 bits) goes to `on_error`, else the policy. `/` by a
  zero-free divisor is never `expected`: `just<1e30_g> / just<3>` is a plain
  point.
- `x.with(hooks...)` is removed: a store takes one hook, so it repeated
  `x.on_clamp(f)`, `x.on_wrap(f)` and `x.on_error(f)`.
- `std::common_type` (and `common_inside_t`, `min`, `max`) of two insides
  keeps the policy they share; only different policies give `checked`.
- `as<T>()` reports a value that does not convert like a failed checked
  store (`inside_error`, or the installed handler), not as
  `std::bad_expected_access`.
- `to<T>()` / `as<T>()` into an integer `T` no longer truncate a fractional
  value silently: they round by the call's mode (`to<int, round_floor>()`, also
  on the free forms), else by the type's rounding mode, and with neither report
  `errc::rounding_error`. A `round_nearest` type now rounds to nearest here.
- `std::numeric_limits` of an inside: `digits` / `digits10` come from the grid
  (the narrowest integer that numbers every value, less a sign bit for a grid
  with negatives), not the storage; `epsilon()` and `round_error()` are 0 and
  exist only when 0 is a value of the grid (they returned an ad-hoc stand-in
  otherwise).
- A continuous inside needs a denominator bound:
  `inside<{{0, 1}, max_denominator{1000}}>`. `inside<{{0, 1}, 0}>` no longer
  compiles, and its message names the fix. `+`, `-` and `*` are therefore
  total and never return `std::expected`, and neither does a division by a
  divisor whose grid excludes 0. An exact result whose fractions would pass
  `BEMAN_INSIDE_MAX_FRACTION_BITS` has no type: the operator is deleted, and
  its message names the fix (it was unbounded, with checked operations).
  `grid::try_make(interval, 0)` on two limits is a `domain_error`; the new
  `grid::try_make(interval, max_denominator)` makes a continuous grid.

### Added

- A checked store that fails in a constant expression says why and how to
  fix it, through C++26 constexpr exceptions: `constexpr inside<{0, 10}> x{11};`
  stops with "a checked store in a constant expression is outside the grid's
  interval - widen the interval, or store with clamp or wrap".
- `math::fn<mode>(x)` beside every deduced math form (`pow_base<B, mode>`,
  `atan2<mode>`, and the `units::` forms): the rounding mode on the call, so
  the input's type need not carry one.
- `divmod` on integer grids past imax: uint64 grids and big grids,
  with quotient and remainder from one exact division.
- Grid numbers take built-in integers in `+ - * /`: `N - 1` was
  ambiguous and had to be spelled `N - 1_g`.
- Big grids: an inside takes a grid number at run time (constructor,
  `=`, `try_make`), checked like any store: `residue r = top;` for a
  `constexpr` big `top`. Before, only `just<top>` worked.
- Example [`rsa.cpp`](examples/rsa.cpp): textbook RSA-1024 on big
  grids (extended Euclid, square-and-multiply, CRT, signatures).
- [docs/adoption.md](docs/adoption.md): why safer number types are hard to
  adopt (Mooers' Law), what arithmetic bugs have cost, and how to make
  knowing cheap. The paper gains a matching section.
- Three WG21 drafts replace the single one in `docs/proposal`: the number
  (`inside.md`), quantities (`quantity.md`) and the math functions
  (`math.md`). ctest (label `proposal`) checks their listings against
  compiled programs.

### Removed

- The compiler shims in `detail/config.hpp` (MSVC warnings, `_umul128`,
  portable overflow checks, `BEMAN_INSIDE_DELETE`, the valued-diagnostic and
  `std::format` detection).
- `<beman/inside/lift.hpp>`: it held only `detail::` names and is
  `detail/lift.hpp`.

### Fixed

- Big grids: an integer division under a rounding policy
  (`div(a, b, rounded_floor)`, or `snap`) returned the exact quotient
  (7 / 2 gave 3.5). Now it rounds onto the integers, as on 64-bit grids.

## 0.5.0 — 2026-10-25

### Upgrading from 0.4.0

- `just<N>.per<D>` is gone: it miscompiled on MSVC. Write `just<N, D>`
  (`just<1>.per<3>` is `just<1, 3>`; in dependent code,
  `just<N>.template per<D>` is `just<N, D>`).
- `uniform<B>(rng)` draws a different sequence for the same seed: it now
  draws from the generator's raw outputs by its own recipe, so the sequence
  is the same on every standard library. Re-record seeded samples.
- A build with excess floating-point precision (`__FLT_EVAL_METHOD__` not
  0: 32-bit x86 on the x87 unit, or 32-bit MSVC below `/arch:SSE2`) stops
  with an `#error`. Compile for SSE2 (`-msse2 -mfpmath=sse`).

### Added

- The certify tool ([certify.md](docs/advanced/certify.md)): for an In → Out pair of
  a math function it computes every input as a run-time call and on the
  integer path alone, fails on any difference or any result left undecided
  at the precision cap, and hashes every result. `find_grids.py` finds the
  pairs a build uses in its symbols and certifies them, with progress and a
  time estimate. [certified.md](docs/certified.md) lists the library's
  certified pairs and their hashes, which CI must reproduce.
- [certified.md](docs/certified.md) also certifies the math pairs the
  examples use: 20 pairs, among them `atan2` and `hypot` over two 2⁻¹⁴-grid
  inputs (1.07 G inputs each). Five more, of up to 10¹⁹ inputs, are listed
  as too large to compute. A debug build's test scans the examples' symbols
  and fails when one of their pairs has no row. The certify tool's
  `--require-all` makes that check, and `runner::section` groups the pairs
  under headings.
- `BEMAN_INSIDE_CERTIFY_FULL=ON` checks every certified pair. By default
  the certify test checks the pairs up to 2²⁰ inputs, which takes seconds,
  also under sanitizers. The weekly CI run sets it on GCC, Clang with
  libc++, AppleClang and MSVC.
- `BEMAN_INSIDE_MATH_INSTRUMENT=1`: `math::driver` counts the integer path's
  calls, deep steps and guesses, and `IntegerOnly` sends every call to the
  integer path. Off by default, at no cost.
- `tests/beman/inside/math_exact.test.cpp` puts every kind of rational math
  result (`2^−1`, `sqrt(9/4)`, `8^(2/3)`, `hypot(3/2, 2)`, sin 30°, …) on a
  tie or a grid point, under every rounding mode, at compile time and at run
  time.

### Changed

- The math docs say exactly what holds. Results are the same in every build
  and correctly rounded wherever the engine decides them. A result still
  undecided at the precision cap (within about 2^−4W of a rounding boundary)
  is a deterministic guess ([math.md](docs/advanced/math-engine.md#what-is-guaranteed),
  [determinism.md](docs/advanced/determinism.md#when-is-a-result-decided)). Before,
  they claimed correct rounding always.
- The math tables tier skips an input whose result is a guess, so the
  run-time counters see it. The results are unchanged.
- [determinism.md](docs/advanced/determinism.md) covers `float`, `long double`,
  text, random sampling, hashing, MSVC's `/fp` modes and how the guarantee
  is tested.

## 0.4.0 — 2026-10-19

### Upgrading from 0.3.0

- The named policy `snapped` is now `rounded_toward_zero`: replace
  `div(a, b, snapped)` with `div(a, b, rounded_toward_zero)`. The flag
  `snap` and `with_snap<Mode>()` are unchanged.

### Added

- inside's algorithms on quantities ([units.md](docs/advanced/units-model.md#nums-algorithms-on-quantities)):
  the hooks `q.on_wrap/on_clamp/on_error/on_overflow` (stores take
  quantities, the hook gets the quantity), `++`/`--` by one unit,
  `Q::try_make`, `mul_into`/`div_into` into a quantity type (the unit
  factor folds into the one rounding), `add_all`, `mul_all`, `sum<Q>`,
  `divmod` in the common unit, `parse<Q>`/`parse_exact<Q>`, the conversion
  predicates, `clamp_cast`/`wrap_cast` into a quantity type, and
  `dot`/`cross`/`lerp`. An expected quantity chains through the
  expected-lift operators.
- `units::sin_into`/`cos_into` take an angle in any unit with a factor of
  π (°, a turn, 2π/65536 rad): it is reduced exactly by quarter turns, so
  sin 30° is exactly 1/2 under any rounding.
- `units::exp_into`, `log10_into`, `pow_base_into`, `pow_into` and the
  other number functions take a dimensionless quantity: 10^(L / 20 dB).
- `units::percent` (%) and `units::per_mille` (‰).
- 25 more examples on units, half of them with units of their own: ETH,
  gwei, wei, gas and USD (`wei`), USD and ¢ (`money`, `json_io`), HP
  (`game_hp`), rounds (`rifle`), months and weeks (`clock`), px
  (`torus_map`, `geometry`), a phase slot (`oscillator`), packets
  (`sequence_number`, `jitter_buffer`), dB (`decibels`, `audio_mixer`).
- Under C++26 the grid and assignment diagnostics print the values that
  failed (P2741 static_assert messages): `grid: the notch must divide
  Upper − Lower evenly (notch 3, Upper − Lower 10)`, the two notches of an
  incompatible assignment, the two intervals of a disjoint one
  ([diagnostics.md](docs/advanced/diagnostics.md)).
- MSVC 19.51 (Visual Studio 2026) and later is supported, /W4 clean, with
  three CI cells. `just<N, D>` spells the ratio `just<N>.per<D>`; on MSVC
  only `just<N, D>` works, because of a compiler bug.
- Example [`adc_calibration.cpp`](examples/adc_calibration.cpp): ADC counts
  as a base dimension of their own, and a two-point calibration whose gain
  is checked once, after which no division can fail.
- `<beman/inside/constants.hpp>` ([constants.md](docs/advanced/constants.md)):
  mathematical constants in `math::` (π, e, √2, ln 2, φ, γ, Catalan's G,
  ζ(3), … as point insides within 2^-57), and physical constants in
  `units::constants::` as quantities of their ISQ kind. The SI 2019 defining
  constants and what follows from them (ħ, R, F, K_J, R_K, G₀, Φ₀, σ, c₁, c₂)
  are exact, along with the standard atmosphere and the CODATA 2022 measured
  values (G, α, R_∞, μ₀, Z₀, and under C++26 big grids the particle masses,
  a₀, ε₀).
- `value_cast` across a factor of π takes a factor past 64 bits under C++26
  big grids, so ħ converts to J s.
- `round_toward_zero`, the rounding flag that names truncation toward zero
  (the `snap` bit alone), and its named policy `rounded_toward_zero`.

### Changed

- `si::dalton` uses the CODATA 2022 value, 1.66053906892e-27 kg (was 2018's
  1.66053906660e-27 kg).
- **Breaking:** the named policy `snapped` is now `rounded_toward_zero`,
  next to `rounded_nearest`, `rounded_floor`, `rounded_ceil` and
  `rounded_half_even`. Every mode snaps onto the grid, so the old name did
  not say which way. `snap` stays the flag that permits rounding, and
  `with_snap<Mode>()` is unchanged. Replace `div(a, b, snapped)` with
  `div(a, b, rounded_toward_zero)`.

### Performance

- `mul_into` / `div_into` compute natively when the numbers fit: the exact
  product as an inside, or the product or quotient as a 64-bit rational,
  rounded once as before. The wide rational path remains the fallback.
  ins/op: `mul_into` 974 → 10, `div_into` 1212 → 92 (u8 grids).
- The exp-family kernels (exp, exp2, pow10, sinh, cosh, tanh) scale by a
  power of two built from its bits instead of a branchy `ldexp`: 15–21
  fewer instructions and about 20–25% fewer cycles per call, the same bits.

### Fixed

- Two units error messages said "detail::recipe" instead of "recipe".
- The single header's banner and the drift-check error name the real
  regenerate target, `beman.inside.amalgamate`.

### Testing

- A differential oracle (`tests/beman/inside/differential`): random cases of
  arithmetic, `%`/`divmod`, rounding stores, bounded continuous grids,
  `to<float>`/`to<double>` and π conversions, each recomputed exactly in
  Python. ctest runs a fixed seed; a scheduled CI run takes a random seed
  and twenty times the cases.
- The property fuzzer and the math accuracy sweep run in every build as
  tests (`beman.inside.tests.fuzz`, `beman.inside.tests.accuracy`).

## 0.3.0 — 2026-10-17

### Upgrading from 0.2.0

- `inside_range::strided(n)` and `indexed()` are gone: pipe
  `std::views::stride(n)` / `std::views::enumerate` (C++23), or step with a
  `cursor<T, Step>`. `enumerate` yields a `ptrdiff_t` position, not `size_t`.
- `grid` has a third member, `MaxDenominator` (0 except on a bounded
  continuous grid): a structured binding of a grid takes three names. The
  grid ABI namespaces are now `small_grids_v2` / `big_grids_v2`.
- Result types change where they gained precision: `x / just<c>` is on x's
  lattice scaled by `1/|c|` (it was continuous), and every continuous
  quotient carries a denominator bound. Code that names those types, or
  unwraps a result that is now plain, needs updating.
- `frac<N, D>` is gone: an exact ratio is the point `just<N>.per<D>`
  (`just<frac<1, 2>>` is `just<1>.per<2>`; as a grid limit or step,
  `{{just<-6>.per<5>, just<3>.per<5>}, per<40>}`).
- `zero` and `one` are gone (`units::one` is the dimensionless unit): write
  `just<0>` / `just<1>`, or `0_ins` / `1_ins`.
- Renamed:

  | Before | After |
  |---|---|
  | `clamp_floor<B>(v)` / `clamp_ceil<B>(v)` / `clamp_round<B>(v)` | `clamp_cast<B, round_floor>(v)` / `round_ceil` / `round_nearest` |
  | `byte` `word` `dword` `qword` | `uint8` `uint16` `uint32` `uint64` |
  | `sbyte` `sword` `sdword` `sqword` | `int8` `int16` `int32` `int64` |
  | `counter<Max>` / `ring_counter<Max>` | `clamp_counter<Max>` / `wrap_counter<Max>` |
  | `from_chars<B>` / `from_chars_exact<B>` | `parse<B>` / `parse_exact<B>` |
  | `policy_of<B>` | `flags_of<B>` (also takes a `policy<F, E>`) |
  | `inside<G, P>::negative` | `inside<G, P>::negated_type` |
  | `math::amp<K>` | `math::unit_amplitude<K>` |
  | `why_assignable` | `explain_assignable` |
  | `conversion_is_lossy` | `conversion_loses` |
  | `<beman/inside/math.hpp>` | `<beman/inside/numbers.hpp>` |

### Added

- `<beman/inside/units.hpp>`: physical quantities with an inside as the
  number — the main features of mp-units, without depending on it
  ([docs/units.md](docs/guide/units.md)). Units, dimensions, ISQ quantity kinds
  and references are compile-time values: `quantity<si::metre, inside<…>>`,
  `isq::height[si::metre]`. A unit conversion rescales the grid and keeps
  the raw (km → mm is a `mov`), and a sum of mixed units runs in their
  common unit, exactly. `quantity_point` with absolute and relative origins
  (K, ℃, ℉ are exact grid shifts). Kinds convert as in mp-units: up the
  tree and by recipe implicitly, `quantity_cast` down; `is_kind` and
  separate roots never mix (Hz vs Bq). The catalog covers `isq`, `si` (with
  prefixes; quecto–quetta, eV and Da under C++26 big grids), `si2019`
  constants and `international` units. `std::format` and `to_string`
  print `"5 km"`. `<beman/inside/units_math.hpp>` adds `value_cast` across
  a factor of π (degree → radian, rounded once by the correctly rounded
  engine), `sqrt`/`cbrt` of the unit, trigonometry and `hypot`.
  `examples/units.cpp`, `circuit.cpp`, `moon_rocket.cpp` and `kitchen.cpp`
  show them. A dimensionless quantity converts to an inside (its value in
  unit one); `mag_pi * q` (and `mag_pi * just<2> * si::second`) keeps π
  in the unit until one rounding; `sqrt_into<Out>`, `atan2_into<Out>`, …
  take checked arithmetic results; `p.point_in(u)` and `value_cast` work on
  points; `try_value_cast<u, Rep2, F>(q)` converts and stores into an
  expected, and `value_cast<Q>(q)` / `try_value_cast<Q, F>(q)` into a
  quantity type. A sum of two units that divide neither way runs in the
  smaller unit scaled (ft + m and m + ft are `[1/381 ft]`), and two
  spellings of one size in the shorter one (J + N·m is in J).
  `q.quantity_spec == isq::length` queries a spec; `unit * mag`,
  `p.quantity_from_zero()`. Every quantity operator, conversion and cast is
  constrained on the number operation it runs, and every unit mismatch is a
  constraint failure with a message (a deleted overload per reason), so
  `requires { m + s; }` and `requires { q * 2; }` are false.
- Units of your own: a `named_unit` with `unit_options` (an ASCII symbol, a
  kind, an origin, no space before the symbol), specs and origins, each
  with a tag (`unit_c<obj>`, `spec_c<obj>`, `origin_c<obj>`), and up to
  four `base_dimension`s beside the seven SI ones (currency, information).
  `examples/own_units.cpp` shows a unit, a temperature scale and two base
  dimensions.
- `to_string(errc)` and `operator<<` for `errc` print the error message.
- Open grid limits as a spelling: `inside<{0, 360, bounds::half_open}, wrap>`
  is `inside<{0, 359}, wrap>` (period 360), and `{{0, 64}, per<16>,
  bounds::half_open}` is `{{0, 63.9375}, per<16>}`. `bounds::open` moves both
  limits in. The grid is stored closed, so both spellings are one type;
  `grid::try_make` takes the bound too.
- `values<T>`: every value of an inside type as a random-access sized range,
  `for (T x : values<T>)`, `std::ranges::find(values<T>, x)`.
- A cursor is a bidirectional iterator with `end(t)` as its sentinel: `*t`
  gives its value (converting into `T` exactly), so
  `std::ranges::subrange(t, end(t))`, `std::views::iota(t, end(t))` and the
  iterator-pair algorithms take it. Plain insides stay non-iterators.
- `inside_range` is a view (`view_interface`: `values<T>[i]`, `front()`,
  `back()`, `empty()`) and a borrowed range.
- `%` and `divmod` on integer grids without `snap`: truncating like C++ `%`,
  or rounding by the policy's mode. `/` stays exact without `snap`.
- Bounded continuous grids: a continuous grid can carry a denominator bound,
  `inside<{{0, 1}, max_denominator{1000}}>`, and every exact quotient gets one
  (`inside<{0, 100}> / inside<{1, 7}>` has denominators ≤ 7). `+`, `−`, `×`,
  `÷`, `abs`, `copysign` and `fmod` propagate it; when it sizes the result's
  fraction the op returns a plain value instead of `std::expected`. In C++26 a
  bound past 64 bits stores a fraction sized from it (up to
  `BEMAN_INSIDE_MAX_FRACTION_BITS`); in C++23 such a bound is dropped. A store
  past the bound reports `rounding_error`.

### Changed

- Division by a point keeps the dividend's lattice, so `c * 9_ins / 5_ins +
  32_ins` is plain and exact.

### Fixed

- `wrap` folds a value whose 64-bit rational steps overflow exactly instead
  of reporting `errc::overflow`: a double of 2^63 or more (`1e30` into
  `{0, 9}` is 6), a full-int64 value into a fine grid, a far value on a
  2^-62 grid. A wrap action's carry saturates there, as on the wide paths.
- A point grid (`inside<{3}>`) range-checks an inside stored into it: any
  inside used to store as the point (4 into `{3}` was 3). A wide or fine
  source into a point grid, and `wrap` onto one, terminated (a division by
  the zero notch); they report `errc::overflow`.
- `mul_into`, `div_into` and wide `sum` totals range-check before the notch,
  as every other store: an off-notch value past a limit clamps under `clamp`
  and reports `overflow` (it reported `rounding_error`).
- Signed overflow on the way to a value index whose raw passes 2^63 (a grid
  of more than 2^63 slots below a negative base).
- A named policy (`clamped`, `rounded_floor`, a const `policy(ec)`) works as a
  constructor's one-shot policy.
- `clamp_cast`/`wrap_cast`/`clamp_floor`/`clamp_ceil`/`clamp_round`/
  `checked_cast`/`unchecked_cast`, `math::abs_into` and `math::pown` are
  constrained like the stores and products they make; the product test no
  longer stops the build when a notch product passes the 64-bit rational.
- The arithmetic operators, `add`/`sub`/`mul`/`div`/`mod`/`divmod`, the
  compound assignments and `try_make` are constrained on whether the
  operation has a result, so `requires { a / b; }` and `if constexpr`
  probes are false where it cannot compile (a zero or unbounded continuous
  divisor grid spanning 0, a grid past the 64-bit grid numbers, `%` of a
  fractional grid, a store `try_make` rejects). An impossible operator is a
  deleted overload carrying the old message (`= delete("…")`, GCC 15+ /
  Clang 19+), so an integer inside no longer falls back on its `imax`
  conversion and the built-in operator. The `grid` operators take only
  grids: an inside no longer converts to a point grid for them.
- A `long double` with bits past the double's is exact everywhere, not only
  in stores: `rational{long double}`, comparisons of a `rational` or an
  inside with it, `includes(interval, …)` and `grid::representable(…)` read
  it as a double (`rational{0} == 1e-30L` was true). `to<long double>()`
  rounds the exact value once to the long double's digits instead of going
  through a double (1 + 2^-60 came back as 1).
- `rational` compares with a double of magnitude 2^64 or more by its sign
  (it threw).
- An `on_error` action no longer overrides the type's `clamp` or `wrap`: the
  store saturates or folds, and `on_error` fires only where the store would
  fail.
- A point inside (`just<1/2>`, `5_ins`) stores into a grid whose raws map
  neither by an integer nor by a 64-bit multiply-add (a 2^-62 notch,
  `uint64`); it did not compile.
- C++26 big grids: `grid::representable`, `includes` and grid-number
  comparisons work at runtime when a value or limit passes 64 bits (they
  terminated): a fine double on a 64-bit grid, any double on a grid past
  2^64.
- `to<float>()` rounds once: a value whose double is a tie between two
  floats rounded to even from the double, not from the value.

## 0.2.0 — 2026-10-10

### Upgrading from 0.1.0

- Drop the storage flags `exact`, `direct`, `indexed`, `i8`…`u64`, `f64` and
  `f32`: storage now follows from the grid, and values, rounding and errors
  are unchanged. Where a wire format needs a fixed integer width, store
  `x.as<std::uint16_t>()`, or `x.to<std::uint16_t>()` for a
  `std::expected`.
- `++` / `--` move one notch, not 1: on `per<1024>` write `x += 1_ins` to add 1.
- Text: a value with no finite decimal prints as `N/D` (was a mixed number
  such as `2 1/3`). Off-grid text that no 64-bit rational holds reports
  `rounding_error` (was `overflow`).

### Added

- `cursor<T, Step>`: an inside stepping through `T`'s range by `Step` and one
  step past its Upper, for `for (cursor<T, per<4>> t; t != end(t); ++t)`.
  It starts at `T`'s Lower by default; `end(t)` is its past-the-end value.
- Grids whose Lower is not a multiple of the notch: `inside<{{0.5, 255.5}, 1}>`
  holds 0.5, 1.5, …, 255.5 in a `uint8_t`. Every operation works on them —
  rounding stores (in value space, every mode), conversions, `+ − × /`,
  comparison, clamp and wrap, text, ranges, `sum`, `numeric_limits`, random
  and the math engine, correctly rounded onto such an output too (`wrap`
  outputs excepted). Result grids track the lattice: a product of two
  half-offset grids has notch 1/2, `hull` refines by the offset between two
  lattices, and `abs` the lattice of ±x. `grid::anchored()` and
  `grid::value_unit()` describe a grid; `grid::try_make` no longer rejects
  such a Lower. Grids that were valid before behave and compile as before.
- The implicit `operator imax()` exists when the policy may round (`snap`,
  `round_*`), rounding the value by that mode; without a rounding flag it
  still needs integer values.
- `mul_into<Out, F>(a, b)` and `div_into<Out, F>(a, b)`: the exact product or
  quotient, rounded once onto `Out` by its policy, without forming the
  product or quotient grid — for products whose grid would need numbers past
  64 bits under C++23, and quotients with no 64-bit fraction. `div_into`
  returns `std::expected<Out, errc>` when the divisor's grid holds zero.
- `from_chars<B, F>(text)` adds per-call policy flags; `from_chars_exact<B>`
  accepts only a value `B` holds exactly (off the grid `rounding_error`, out
  of range `overflow`, whatever `B`'s policy).
- `B::try_make<F>(value)` adds per-call flags, and `B::try_make` takes a
  `std::expected` and passes its error on.
- `beman::inside::rational` is public (was `detail::rational`).
- `divmod(a, b)`: the rounded quotient and its remainder from one division,
  `auto [q, r] = divmod(a, b, snapped);`. The halves have the types of `a / b`
  and `a % b`. It has the same requirements as `%` (integer grids and a
  rounding policy), and every value must fit `imax`. It returns
  `std::expected` only when the divisor's grid holds zero.

### Changed

- `++` / `--` move one notch on every grid (was ±1): on `per<1024>` they add
  1/1024. A grid without a notch has no `++`. Breaking for code that relied on
  `++` adding 1 on a fine grid (`std::iota` over such a type steps by the notch).
- **Storage follows from the grid alone** (breaking): `exact`, `direct`,
  `indexed` and the width flags `i8`…`u64` are gone. They only picked a raw
  layout; values never changed. A notched grid's index is already exact (a
  wide index past 2^64 slots); a whole-number grid stores its value wherever
  that is no wider than the index (`inside<{5, 100}>` holds 5..100 in a
  `uint8_t`, was the index 0..95; `{200, 300}` keeps the index), so `direct`
  is the default where it is free. For a fixed wire layout, write
  `to<std::uint16_t>()` into the field. Arithmetic results are plain checked
  insides.
- **Removed `f64` and `f32` storage** (breaking). The flags only picked a
  double/float raw, and every result already equalled the flag-free type's;
  drop the flag and the type stores an integer index with the same values,
  rounding, errors and printing. Spell rounding as before (`round_nearest`).
  `math::amp<K>` is `round_nearest` on integer storage for every K. The math
  engine's double and dd tiers are unchanged.
- Examples: `wei`, `huge_angles`, `planck_to_cosmos`, `solar_system`,
  `expected_pipeline` and `json_io` drop their workarounds — exact decimal
  output, `sum`, `mul_into` / `div_into`, `just<…_g>` and the exact big-grid
  ratio, a million `+=` steps, and `from_chars_exact`.
- `errc_message(errc::rounding_error)` reads "value is not on the grid" (was
  "notch incompatibility").
- `to_string`, `operator<<` and `std::format("{}")` print the exact value,
  its form chosen by the grid: a decimal notch (`per<100>`, `0.05`,
  `1e-18_g`) prints its decimals for every value (`19.90`, `2.00`); any other
  grid prints the value's shortest exact form — its decimal however many
  digits (a 2^-52 grid, a wide value, a C++26 grid number), else `N/D` (was a
  mixed number such as `2 1/3`). Every form reads back with `from_chars`.
  Documented in conversions.md, "Writing text".
- Format specs other than an integer grid's (`{:.2f}`, `{:e}`, `{:g}`, with
  fill, align, sign, `#`, `0`, width) round the exact value once, by the
  type's rounding policy (`round_floor`, `round_ceil`, `round_nearest`,
  `round_half_even`, `snap`; ties to even without one, and for `rational`),
  for every inside (was through `double`: wrong digits past 2^53 and for big
  grids).
- `from_chars` parses a number past the 64-bit rational (a long decimal)
  exactly for every grid, not only wide ones: off-grid text reports
  `rounding_error` (was `overflow`), and a rounding policy rounds it.

### Performance

- Integer raws skip the rational detours: comparisons of any two integer
  grids are one integer compare (counts of a common unit); `/` into an exact
  quotient builds one fraction from the value indices; signed fixed-point
  `/` under `snap` (e.g. Q15) stays on its notch like the unsigned one;
  `+=`/`-=` of a rational on a Q-format grid is a raw add (248 → 36
  instructions); floor/ceil/round on a 2^-k notch are shifts (native
  parity); `copysign`'s and a wider `fmod`'s integer paths. Power-of-two
  fractions reduce without a gcd (rational add 130 → 71 instructions).

- Integer storage reads and writes doubles directly: storing a `double` into
  a double-exact grid with a power-of-two notch rounds `v / Notch` in double
  (about 2 ns, was 5–9 with a rational detour), and reading an index raw as a
  `double` is one convert and one multiply or divide. `math::floor`, `ceil`,
  `round`, `trunc` and `abs` work on the value index; comparing with a
  `double` on such a grid compares in double, exactly. Dyadic division
  reduces its operands by trailing zeros instead of a gcd (24 → 12 ns).

- `+=` and `-=` of same-notch insides with an offset (Lower ≠ 0) are a raw
  add for every grid, and a same-notch assignment of a wide value is a raw
  shift: a wide-index `x += step` takes about 1 ns instead of 150.
- Math at full `double` resolution: the dd tier tries lean `sin`, `cos`,
  `exp`, `exp2`, `log`, `log2` and `log10` kernels first (about 2^-70, with
  proved bounds), and lean compositions of them for `tan`, the hyperbolics
  and their inverses, `atan`, `atan2`, `asin`, `acos`, `pow` and `Base^x`
  (1.4–2.2× faster onto outputs past the double tier). `sin` onto a 2^-52 grid takes 14.6 ns instead of 36.0,
  `exp` onto 2^-40 12.5 instead of 21.1, `log` onto 2^-48 17.4 instead of
  30.1; correct rounding at `double` resolution now costs 4–9× `<cmath>`
  (was 8–13×).
- `sinh`, `asinh` and `acosh` stay in the double tier up to 47-bit outputs
  (was 46), through sharper forms used only past 46 bits.

### Fixed

- Continuous grids: `/` and `%` truncated their operands under `snap`
  (7/2 ÷ 3/2 gave 3); wrapping a continuous source folded its numerator;
  clamping into a continuous target stored truncated endpoints; a notched
  source into a continuous target needed `snap`; `std::hash` of a point or
  an exact-fraction raw did not compile; and (C++26) `-x` of a big
  continuous value divided by zero.
- `min`/`max`/`common_type` with a constant (`max(x, just<0>)`) went to a
  continuous, rational-raw type; the hull of a point keeps the lattice.
- (C++26) A same-notch store between unanchored wide grids landed one notch
  off.

- A continuous inside plus a notched one took the notched grid's notch
  (gcd(0, n) = n, a point's rule): `3/10 + 5` stored a nonsense index. The
  sum is continuous now, as `hull` already was.

- `snap` alone (truncate toward zero) floored a negative off-notch value
  whose exact signed index passed 64 bits — a double, or a rational with a
  fine denominator, on a fine signed grid — instead of truncating it.

- Storing a continuous inside (an exact quotient) into a checked notched
  inside rounded it silently when it fell between notches; it reports
  `rounding_error` now, and a rounding policy rounds it.
- C++26 grids past 64 bits: `just<V>` takes any grid number (`just<5_g>`,
  `just<1.616255e-35_g>`); a big point stores into a grid, adds as a
  constant, converts to `double` and prints. A continuous grid whose limits
  pass 64 bits — a quotient of big-grid values among them — stores an exact
  fraction of fixed-width integers sized from the limits, so `a / b` keeps
  and prints its exact value (it did not compile); `+`, `×` and `/` report
  `overflow` when a fraction outgrows the raw. Comparing a big-grid value with
  a `double` uses the double's exact value (doubles past 2^64 compared wrong).
- `numerator()` / `denominator()` work for every inside: a wide integer when
  the grid's values pass `imax` (they did not compile).
- `sum<Target>` sums wide-index elements and totals past 64 bits exactly (it
  did not compile, or threw `bad_expected_access`); a continuous total past
  the 64-bit rational is reported through `Target`'s policy.
- `std::format` of an inside on a C++26 grid with numbers past 64 bits
  failed to compile.
- `sinh` and `cosh` onto outputs past about 2^60, and `log`-based functions of
  arguments past 2^64, shifted an error bound by 64 bits or more in the
  integer path: undefined behaviour, and a compile error in constant
  evaluation.

## 0.1.0 — 2026-10-07

First release. The library is under development and its API may change
between versions.

### The type

- `inside<grid, policy>`: a number whose range (interval) and step size
  (notch, an exact rational) are part of its type. Storage is picked from the
  grid: the narrowest integer that numbers every point, an exact fraction for
  a continuous grid, `f64`/`f32` on request for grids exact in them.
- Arithmetic widens its result grid at compile time, so `+ - *` cannot
  overflow. Division is exact by default; rounding modes (`snapped`,
  `rounded_nearest`, `rounded_floor`, `rounded_ceil`, `rounded_half_even`) are
  named per call or in the type.
- Policies decide what happens when a value is stored into a narrower grid:
  checked (the default for every policy unless `unsafe`), `clamp`, `wrap`,
  error codes, and callbacks (`on_clamp`, `on_wrap`, `on_overflow`).
- `std::expected<inside, errc>` only where an operation can fail at runtime:
  division by a divisor whose grid holds zero, `try_make`, `to<T>()`, and the
  math functions with poles. A zero-free divisor whose exact quotient the grids
  prove fits gives a plain value.
- Grids past 64 bits under C++26 static reflection (GCC 16 `-freflection`):
  limits and notches of any size, raw storage sized from the grid.

### Math

- `beman::inside::math`: `sqrt`, `cbrt`, `hypot`, `exp`, `exp2`, `log`, `log2`,
  `log10`, `pow`, the trigonometric, inverse trigonometric, hyperbolic and
  inverse hyperbolic functions, plus `abs`, rounding and `fmod`.
- Every result is the correctly rounded point of its output grid, the same at
  compile time and at runtime, on every platform, with or without an FPU.
  Cheap tiers (compile-time tables, `double` and double-`double` kernels with
  proved error bounds) answer most calls; an integer path answers the rest.
- `BEMAN_INSIDE_MATH_NO_FP` (automatic under `-ffreestanding`) compiles the
  floating-point tiers out; results do not change. `-ffast-math` builds are
  rejected.

### Packaging

- Header-only; C++23 (GCC 14+, Clang 19+, Clang 18 with libc++).
- A committed single header, `single_include/beman/inside/inside.hpp`.
- CMake package `beman.inside` (target `beman::inside`) and vcpkg port
  templates in `port/`.
- Documentation in `docs/`, and the paper
  [*int considered harmful*](docs/int-considered-harmful.tex) with its
  runnable programs.
