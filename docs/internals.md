# Internals

This page explains *why* the library is shaped the way it is, for
contributors: adding an operator, debugging a storage edge case, reasoning
about performance or about the units layer. For the user's view start with
[Getting started](getting-started.md).

The exact-fraction type is `q::detail::rational`: no part of the
user API, where an exact value is a num. It is the raw of continuous grids and
the type of the 64-bit fast paths; grids themselves use `grid_number`
(§2a). "Rational" below always means this type.

Contents: [1 grid invariants](#1-grid-invariants) ·
[2 storage encoding](#2-storage-encoding) ·
[2a grid numbers, wide raws, exact paths](#2a-grid-numbers-wide-raws-and-the-exact-paths) ·
[3 the integer path of a lattice](#3-the-integer-path-of-a-lattice) ·
[4 the policy cascade](#4-the-policy-cascade) ·
[5 conversions](#5-conversions) ·
[6 value extraction](#6-as_rational-raw_int64-and-to_value) ·
[7 error vocabulary](#7-error-vocabulary) ·
[8 header layout](#8-header-layout) ·
[9 the units layer](#9-the-units-layer) ·
[10 the math engine](#10-the-math-engine)

---

## 1. Grid invariants

Every `id<key{G, P}>` carries a `grid G` value. `grid::validate` (`grid.hpp`)
checks these when the type is instantiated:

- **Lower ≤ Upper**.
- **The notch divides the interval** (`interval().divides_evenly(Notch)`): a
  whole number of notches lies between Lower and Upper. The count is
  `max_index_of<B>` (`id/detail/storage.hpp`).
- **Notch 0 is legal** and means any fraction in the interval whose
  denominator is at most the grid's bound, `MaxDenominator`
  (`{{0, 1}, max_denominator{1000}}`); the storage changes accordingly (§2).
  A num needs the bound: it sizes every exact result's fraction, so
  `+ − ×` are total. A grid *value* may lack it (`grid{{0, 1}, 0}`, or a
  result whose fractions would pass 1024 bits), and
  `id<key{G}>` then does not compile.
- **Notch ≥ 0.** Decoding is Lower + raw·Notch, so a negative notch would
  count downward; `per<D>` is positive by construction, and any other negative
  notch is rejected.
- **Lower need not be a multiple of the notch.** The values are Lower,
  Lower + Notch, …, Upper, so `{{0.5, 10.5}, 1}` holds 0.5, 1.5, …, 10.5. A
  grid whose lattice passes through 0 (Lower/Notch an integer) is *anchored*
  (`grid::anchored()`), and every value is a whole number of notches, its
  value index. On an unanchored grid every value is a whole number of its
  *value unit* gcd(Notch, Lower) (`grid::value_unit()`, the notch when
  anchored).

These invariants let the library compute result grids at compile time with no
runtime check on the grid arithmetic itself: every value of `a + b` for
`a : A, b : B` lies in `grid_of<A> + grid_of<B>` by construction.

**Two-limit grids.** `grid{lo, hi}` derives Notch = gcd(1, Lower, Upper) (the
gcd of the numerators over the lcm of the denominators): the coarsest 1/k that
keeps every integer and both limits on the lattice. Integer limits give 1.
The exact gcd is kept, however large its denominator. A floating-point limit is its exact
binary value, so a `double` that would need a notch finer than 1/1024 (0.1 is
3602879701896397/2⁵⁵) is rejected in favour of `0.1_q` or an explicit notch.

**Open limits.** `grid{lo, hi, bounds::half_open}` (or `bounds::open`, or with
a notch) moves each open limit in by one notch at construction. The grid is
stored closed, so it is the same value, and type, as the closed spelling. A
continuous grid has no next point, and an open grid must keep at least one;
both are compile errors.

**No run-time grids.** A grid exists while compiling: it is a num's
template argument, and its numbers past 64 bits are interned. A malformed
grid (Lower above Upper, a negative notch, a notch that does not divide the
interval, a continuous grid without a bound) is a compile error naming the
rule.

**Point operands.** A point (`std::cw<c>`, `1_q`: Lower == Upper, notch 0) in a
product scales the other operand's lattice: `grid × point{c}` has notch N·|c|
rather than 0, so the product keeps integer storage, and
`detail::point_scale` reuses the operand's offset as the result's
(counted from the far end for c < 0): no multiply at all.

**Unanchored operands.** A sum lies on (La + Lb) + gcd(Na, Nb)·ℤ, so `+` keeps
the gcd notch whatever the anchors. A product (La + i·Na)(Lb + j·Nb) differs
from La·Lb by multiples of Na·Nb, Na·Lb and Nb·La; the product notch is their
gcd, and an anchored operand's term is already a multiple of Na·Nb
(`detail::product_notch`). `hull` refines the notch gcd by the offset Lb − La
when two lattices do not line up. The integer paths of `+` and `×` count each
operand in its value unit (`value_in_units`) and the result in the matching
unit (`from_value_in_units`); on anchored grids those units are the notches.

**Rounding on an unanchored grid** follows the same value-space rule as
everywhere: toward zero is down at or above 0 and up below it, a tie of
`nearest` goes away from zero (up at 0 itself), and `half_even` picks the
point with an even index counted from the anchor. `rounds_up`
(`id/detail/rounding.hpp`) is the floor-based form of that decision;
`round_quotient`, `try_round_to_lattice` and `exact_index` use it.

---

## 2. Storage encoding

Storage is a function of the grid alone: `raw_for_t<G>` (`grid.hpp`). No
policy flag changes it, so two nums on one grid share their encoding:

```text
  Lower == Upper (a point)          ───▶  empty raw      (the value is in the type;
                                                          reads as index 0, value = Lower)
  Notch == 0                        ───▶  rational raw   (continuous; wide_rational sized
                                                          from the bound past 64 bits)
  more than 2⁶⁴ indices             ───▶  wide_int raw   (the index in 64-bit limbs,
                                                          exact paths in id/detail/wide_value.hpp)
  deduces_value<G>: Notch 1, integer
    limits, and signed within int64,
    or from 0, or above 0 no wider
    than the index                  ───▶  integer raw    (the raw IS the value)
  otherwise                         ───▶  unsigned raw   (the 0-based notch index)
```

`raw_for_t<G>` picks the smallest integer type that holds every index, using
each type's full range ([Storage](advanced/storage.md)).

The storage **concepts** in `id/detail/storage.hpp` partition every num by what
its raw holds. The leaves are disjoint; the raw type alone decides all but the
integer pair, which the grid decides (`integer_raw_holds_value` is
`deduces_value<G>`). The groups are disjunctions of leaves, so they subsume
them in `requires` clauses:

| Concept | Raw | Meaning |
|---|---|---|
| `value_storage<B>` | | the raw is the value: one of the next three |
| ├ `rational_storage<B>` | `rational` | an exact 64-bit fraction |
| ├ `fraction_storage<B>` | `wide_rational<K>` | a continuous grid whose bound passes 64 bits |
| └ `integer_value_storage<B>` | a builtin integer | the plain value |
| `index_storage<B>` | | the raw is a 0-based index; value = Lower + raw·Notch |
| ├ `point_storage<B>` | `point_slot` | a point's empty raw, read as index 0 |
| ├ `integer_index_storage<B>` | a builtin integer | |
| └ `wide_index_storage<B>` | `wide_int` | more than 2⁶⁴ indices |
| `integer_storage<B>` | | `index_storage` or `integer_value_storage` |

Decoding dispatches on the **storage, not on the raw type's signedness**: a
whole-number grid above 0 has an *unsigned* value raw. `detail::as_double` is
the storage-aware raw → `double` decoder.

Beside them sit grid-shape traits: `notched<B>` (Notch ≠ 0; a point may still
have notch 0), `point_grid<B>` (Lower == Upper), and `wide_valued<B>` (values
past 64 bits: a wide index, or grid numbers past 64 bits; these take the exact
paths of §2a). Two predicates classify the integer-ness of the grid,
independent of the encoding, and gate different fast paths:

- `integer_limits<B>`: Lower and Upper are integers (the notch may be
  fractional);
- `integer_lattice<B>`: the notch and Lower are integers, which implies
  `integer_limits` but not the other way round.

---

## 2a. Grid numbers, wide raws and the exact paths

**Grid numbers.** `id/detail/grid_rational.hpp` names the vocabulary:
`grid_number` (the type of a grid's limits and notch, and of `lower_of`,
`upper_of`, `notch_of`), `grid_int` (exact integers for index counts),
`grid_numerator`, `grid_denominator`, `grid_divides_evenly`,
`grid_same_lattice`, and `fits_rational` / `to_rational` for the 64-bit fast
paths. A `grid_number` is laid out like `rational`: `Num` the numerator's
magnitude, `Den` the denominator with the sign. Zero is all zero bits
(`{0, 0, null}`), which a mangled name leaves out. A value past that range has
`Num == 1`, `Den == 0` and `Big` pointing at an interned `big_rational`
(`id/detail/big_rational.hpp`, `std::define_static_object`; its `big_int`s
intern their limbs past one with `std::define_static_array`). One form per
value, reduced and inline whenever it fits, so equal values are equal
template arguments. `+ − × /`, `abs` and `gcd` are `grid_number`'s own.
Interning is `consteval`: a big value exists only at compile time, and
runtime code reads big grid numbers through constants.

The integer fast paths work in 64 bits and read `detail::lower64`, `upper64`
and `notch64`, which fail the build for a grid number past 64 bits instead of
truncating it. The math engine and the grid operations read `lower_of`,
`upper_of`, `notch_of` and exact values, so they take any size. Naming such a
view instantiates it even in a short-circuited `&&`, so predicates that every
num instantiates compare grid numbers, or hide the view behind
`if constexpr`.

**Wide raws.** `int_for_bits_t<Bits, Signed>` (`id/detail/wide_int.hpp`) is
the one width rule: a builtin integer up to 64 bits, else a `wide_int`
(`id/detail/wide_int.hpp`: Knuth's algorithm D, the only `__int128` site). A grid
with more than 2⁶⁴ indices gets a `wide_int` index; a grid number past 64 bits
makes `wide_grid_numbers<B>`. Either makes `wide_valued<B>`, which routes every
operation to the exact paths of `id/detail/wide_value.hpp`.

**Value indices.** On a valid grid m = Lower/Notch is an integer
(`slot_base<B>`), so every value is (m + raw)·Notch, exactly. The exact paths
carry values as `wide_rational<K>`, an unreduced fraction of K-limb integers.
`exact_limbs<Bs...>` sizes K from the grids involved, three times the widest
value (the worst case is a product of two values over a third notch). A store
divides by the target notch and rounds by the policy's mode (`exact_index`),
then runs the usual out-of-range cascade (`assign_exact`).

**Integer `+` and `×`** run on value indices for every integer-raw grid:
J_L·(N_L/N) + J_R·(N_R/N) and J_L·J_R. The work type is `std::int64_t` when
compile-time bounds prove no value index can overflow, so the compiler keeps
the value ranges; otherwise an unsigned type as wide as the result raw, whose
wrapping arithmetic still yields the exact raw (`index_work_t`). Compound
`+=`/`-=` size one signed work type from the raw and delta ranges
(`raw_work_t`), and clamp/wrap onto unit grids use `unit_fold`; both are
`std::int64_t` for every grid within int64.

---

## 3. The integer path of a lattice

On a notched grid whose values fit int64, every value is n/K with
n = slot·S + M: K is the common denominator of the notch and Lower, the notch
is S/K and Lower is M/K. A **Q format** (an integer Lower and a notch 1/K, such as
1/256 or 1/65536) has S = 1 and M = Lower·K; a notch of 60 or 5/100, or an
unanchored Lower, has other S and M. The conversion between value and raw is
then integer arithmetic. The descriptor is `lattice_codec<B>`
(`id/detail/storage.hpp`):

```cpp
values_fit_int64<B> && notched<B>            // a 64-bit lattice
&& K, S, |M| within int64
&& max_index·S and Upper·K = M + max_index·S within int64   // so every n
```

| Helper | Direction | Used by |
|---|---|---|
| `lattice_numerator(b)` | raw → n | `to<T>()`, `lattice_value`, `as_double` |
| `lattice_value(b)` | raw → reduced rational | `id::operator detail::rational()` |
| `q_format_encode<B>(std::int64_t)` | integer → raw (S = 1) | `from_value`, `assignment::store` |

The n-in-int64 clause matters because the result of a Q-format product can reach
past it (Q16.16 × Q16.16 has `max_index_of` ≈ 2⁶⁴), where the integer codec
would wrap. When the descriptor is not Ok, control falls through to the exact
rational path.

**A fractional source takes the same shortcut.** `store_checked`
(`id/detail/assignment.hpp`) stores a rational or `double` onto a lattice
without two gcd-reducing operations: the offset ((num/aden) − Lower)/Notch is
(num·K − M·aden)/(aden·S), one division, then `round_quotient` on the rest.
`round_quotient` does not change under reduction, so the point chosen is the
rational path's. `MaxDen` bounds the source denominator so that every product
stays within int64; larger denominators take the rational path.

---

## 4. The policy cascade

When a value is stored into a num, an out-of-range value meets a
four-level cascade:

```text
┌──────────────────────────────────────────────────────────────────┐
│ 1. a hook on this store          x.on_clamp(f), x.on_wrap(f), …  │
│                                       │ no hook                  │
│                                       ▼                          │
│ 2. a policy for this store       x.with<clamp>() = …             │
│                                  x.with<F>() = …                 │
│                                       │ none                     │
│                                       ▼                          │
│ 3. the type's policy             id<"[0..9] clamp">              │
│                                       │ P does not handle it     │
│                                       ▼                          │
│ 4. no channel                    a compile error (or a constant) │
└──────────────────────────────────────────────────────────────────┘
```

A store that reaches step 4 at run time does not compile: the constructors
and assignments are gated by `detail::store_proven` (`id/generic.hpp`),
so a store the grids cannot prove names a channel, or its source is a
constant checked while compiling (a `consteval` constructor). Only
preconditions (a cursor past its end, a raw read off the grid)
reach the replaceable error handler
([Hooks and errors](advanced/hooks-and-errors.md#the-error-handler)), which
prints and aborts by default, or traps freestanding. Nothing throws at run
time; there is no `<system_error>` dependency.

The flags are in `policy_flag.hpp`, each a `detail::flag<V>` constant that
converts to its bits: `round_toward_zero` (the rounding bit `detail::snap`
alone), `round_half_away`, `round_floor`, `round_ceil`, `round_half_even`
(each a mode bit plus `detail::snap`), `clamp`, `wrap`, `checked` (no bits),
`unsafe` (= `detail::unsafe_marker | detail::snap`), and the internal
`detail::none` (no bits, the default of a parameter that adds flags) and
`detail::cursor_marker`. A num accepts only `detail::known_bits` and one
rounding mode. `detail::is_checked(P)`
decides whether step 4 runs, and whether a zero divisor is checked: true
unless P carries `unsafe_marker`, so every policy is checked unless it says
`unsafe`. A call's policy is a `detail::call_policy<F, E>` (id/detail/call_policy.hpp), from
a flag or `make_policy<F>(ec)`. The bit
values are those of `id/policy_flag.hpp`.

The cascade lives in `id/detail/assignment.hpp` and `id/detail/assign_exact.hpp`:
`dispatch_out_of_range` (shared by every source kind), `clamp_or_fail` (a
num source), `handle_out_of_range` (an integral source), and `apply_clamp`
and `apply_wrap`. The `is_*_action<A>` traits in `policy_flag.hpp` decide
which step takes a given set of hooks. A quantity's hooks wrap the num's
(§9).

---

## 5. Conversions

The user-facing rules (an implicit conversion to a built-in integer for an
index only: `to<T>()` reads any other, a `double` too) are in
[Conversions](guide/conversions.md). `rational` is `detail::rational`, the
library's own exact 64-bit fraction (the raw of a bounded continuous grid, the
fast path of exact arithmetic, the tests' oracle); it is no part of the user
API. On `rational` itself every `operator T()` is
explicit and truncates toward zero; `r.to<T>()` is the typed-error form, and
`trunc`, `floor`, `ceil` and `round` name the integer reductions.

---

## 6. `as_rational`, `raw_int64` and `to_value`

Three helpers (`id/detail/introspection.hpp`, `id/detail/storage.hpp`), one per
intent:

| Helper | Returns | Use when |
|---|---|---|
| `detail::as_rational(x)` | `rational`, lossless | you want exact fraction arithmetic on `x` |
| `raw_int64(b)` | the raw, widened to `std::int64_t` | you want the **raw** as a signed integer |
| `to_value(b)` | the value, truncated to `std::int64_t` | you want the **value** as an integer |

Under `value_storage<B>` the raw is the value, so `raw_int64(b) == to_value(b)`.
For index storage they differ: `to_value` multiplies by the notch and adds
Lower. That is one multiply-add on a whole-number grid and one truncating
divide on a Q-format grid; only other grids go through `rational`.
`from_value` is the inverse.

---

## 7. Error vocabulary

Two shapes, by role:

| Shape | Role | Why |
|---|---|---|
| the policy cascade (`error&`, clamp, wrap, hooks; else a compile error) | **storing** a value into a num: construction, assignment, compound assignment | the caller chose the failure behaviour on the type or the store |
| `std::expected<T, error>` | every fallible **result**: arithmetic (`/`, `%` by a grid holding 0), queries (`to<T>()`, `try_make`, `parse`) and math (`pow` where 0 to a negative power is possible, `fmod` by a grid holding 0, a named output the result can leave) | the caller tests the result and can read the cause; it chains through the lift operators |

`std::expected<num, error>` is larger than a num (a flag and an `error`),
so it appears only as a **parameter or return value**, never as stored state
(a member, a container element, iterator state), and only where the operation
can fail: a result the grids prove total stays a plain num.

| Operation | Shape | Causes |
|---|---|---|
| `a + b`, `a − b`, `a × b` on integer raws | num | total: the result grid holds every value |
| the same with a continuous result | num | total: the bound sizes the raw (`exact_fits`, `exact_path_fits`, `id/detail/op_result.hpp`) |
| `a / b`, `a % b`, divisor grid without 0 | num | total |
| `a / b`, `a % b`, divisor grid with 0 | expected | `division_by_zero` |
| `math::sin`, `cos`, `exp`, `log`, … | num | total over the asserted domain |
| `math::tan` into a named `Out` | expected | `overflow` (past `Out`); a pole in the input interval does not compile |
| `math::pow` | expected where 0 to a negative power is possible | `division_by_zero`, `overflow` (past a named `Out`); a base grid below 0 does not compile |
| `math::fmod(x, y)`, `y`'s grid holding 0 | expected | `division_by_zero` |
| `math::sqrt` | num | total: a grid reaching below 0 does not compile |
| `to<T>()` | `T` where the grid proves it total, else expected | `overflow`, `rounding_error` |
| `try_make`, `parse` | expected | `overflow`, `rounding_error`, `invalid_format` (text) |
| construction, assignment | the cascade | by the channel: `overflow`, `rounding_error`, `not_finite` |
| `sum<Target>` | expected (`Target` under clamp, wrap or unsafe) | `overflow`, `rounding_error`, once for the total |
| `mul<Out>`, `div<Out>`, `exact_cast<T>`, `f<Out>(x)`, `value_cast` | `Out`, or expected where it can miss | `overflow`, `rounding_error` |
| a quantity's `/`, `div<C>`, `value_cast`, `parse<Q>`, `Q::try_make` | as the num's | the num's causes, with the quantity as the value |

Chaining (`id/detail/lift.hpp`, `arithmetic.hpp`): the expected-lift operators keep an
`expected` chain intact, so `a / b * gain + offset` stays an
`expected<num, error>` end to end. The first (left) error wins and keeps its
cause; an operation that fails inside the chain reports its own.
`detail::lift_operand_v<T>` decides which types the lift operators take:
nums, and quantities (units.hpp specializes it).

---

## 8. Header layout

Three components, each an umbrella header at the top of `q/` and a
folder of the same name: `id.hpp` and `id/` (the number),
`math.hpp` and `math/` (the correctly rounded math), `units.hpp` and
`units/` (quantities). Each folder's `detail/` holds its implementation,
included through the public headers.

The umbrella `id.hpp` includes the core (`id/detail/core.hpp`, then
the comparisons, casts, arithmetic, range and cursor layers, which need the
complete type)
and the `std::numeric_limits` and `std::hash` specializations. The **opt-in**
headers are included only on demand, which keeps the core free of
`<ostream>`, `<format>` and `<cmath>`, and of `<string>` with exceptions off
(with them on, `<stdexcept>` brings it, for `error_exception`, the compile-time
diagnostic). The units follow
the same split: `units.hpp` holds no text, `units/io.hpp` prints,
`units/math.hpp` holds the math.

**Public headers**

| Header | Holds |
|---|---|
| `fwd.hpp` | the forward declarations (below): names the types, defines none |
| `id.hpp` | the umbrella of the number: the core and `id/compare.hpp`, `casts.hpp`, `arithmetic.hpp`, `range.hpp`, `cursor.hpp`, `numeric_limits.hpp` |
| `id/key.hpp` | `key` (a type's grid, policy and unit as text or values) and the declaration of `id<key>`: what `fwd.hpp` names (part of the umbrella) |
| `id/compare.hpp` | `<=>` and `==` across grids and against integers and `rational` (a floating point is a deleted overload) |
| `id/grid.hpp` | `grid`, `bounds`, `max_denominator`, `raw_for`, the grid operators |
| `id/interval.hpp` | `interval`, its operators, `includes`/`excludes`/`overlaps` |
| `id/policy_flag.hpp` | the flags (each a `detail::flag<V>`), `has_flag` (and `detail::is_checked`, `detail::has_any_flag`), the policy validation bits, the rounding precedence, the internal `on_*` factories and `is_*_action` traits |
| `id/casts.hpp` | `exact_cast` (the other one-shot stores are the flag constructor, `B{v, clamp}`) |
| `id/arithmetic.hpp` | `add`, `sub`, `mul`, `div`, `mod`, `divmod`, `mul<Out>`, `div<Out>`, `add_all`, `mul_all`, `sum`, `min`/`max`/`midpoint`, `lerp`, `common_num_t`, the operators and the expected-lift overloads |
| `id/range.hpp` | `num_range<T>`, `values<T>` |
| `id/cursor.hpp` | `cursor<T, Step>`, `end(t)` |
| `id/predicates.hpp` | `conversion_overflows`, `conversion_rounds`, `conversion_loses` |
| `id/generic.hpp` | the `num_assignable` concept, `explain_assignable` (and `detail::num_assignable_why` behind it) |
| `id/numeric_limits.hpp` | `std::numeric_limits` and `std::hash` for nums (part of the umbrella) |
| `id/formats.hpp` | the native aliases `uint8` … `uq16_16`, `clamp_counter`, `wrap_counter` (opt-in) |
| `id/io.hpp` | the text of nums: `to_string`, `to_string_debug`, `<<`, `>>`, `parse(string_view)`, `std::formatter`, `type_name_of`. Opt-in; with `units/io.hpp` the only headers that bring `<ostream>` and `<format>` |
| `id/random.hpp` | `uniform<B>(rng)` (opt-in, `<random>`) |
| `id/mdspan.hpp` | `std::mdspan` with nums (opt-in): `extents_of`, `index_for`, `indices`, value and raw accessors, exact `sum`, `dot`, matrix products, `transform_into` |
| `math.hpp` | `q::math`: the grid operations, `unit_amplitude<K>`, the transcendentals ([Math](guide/math.md)); includes `math/constants.hpp` and `math/integer.hpp` |
| `math/constants.hpp` | the 18 math constants, computed while compiling to the precision each use needs (correctly rounded onto an output, or the simplest fraction within 2⁻³² of an operand's resolution) |
| `math/integer.hpp` | `factorial`, `binomial`, `falling_factorial`, `rising_factorial`, `multinomial`, `gcd`, `lcm`: exact, on integer grids |
| `units.hpp` | the umbrella of the units: `units/core.hpp` and `units/systems.hpp` |
| `units/core.hpp` | the machinery without the catalog: `units/detail/algebra.hpp`, `define.hpp`, `quantity.hpp`, `point.hpp`; enough for units of your own |
| `units/systems.hpp` | the catalog: `isq`, `si`, `si2019`, `international`, `percent`, `per_mille` |
| `units/io.hpp` | the text of quantities: `unit_symbol`, `to_string`, `<<`, `std::formatter`, `parse<Q>` (opt-in, through `id/io.hpp`) |
| `units/math.hpp` | math on quantities: roots, trig (with π-scaled angles), `atan2`, `hypot`, the number functions, `value_cast` across π |
| `units/geoalg.hpp` | geometric algebra on units: multivectors (sums of different blades), `wedge`, the contractions, `reverse`, `grade<K>`, `inverse`, `dual`, `regressive` |
| `units/polynomial.hpp` | polynomials in variables of your own: `substitute`, `derivative`, `antiderivative`, `divmod` |
| `units/mdspan.hpp` | `std::mdspan` with quantities (opt-in, through `id/mdspan.hpp`) |
| `units/random.hpp` | `uniform<Q>(rng)` for quantities (opt-in, through `id/random.hpp`) |
| `units/constants.hpp` | `q::constants::`, the physical constants |

**Implementation headers** (each folder's `detail/`)

| Header | Holds |
|---|---|
| `id/detail/config.hpp` | the build options and platform features (`__int128`, FMA, exceptions); the C++26-reflection `#error`; included first everywhere |
| `id/detail/core.hpp` | `id<key{G, P}>`: construction, compound assignment, `++`/`--`, `to<T>`, `parse(first, last)`, hooks, `detail::point_v`, `_q` |
| `id/detail/numbers.hpp` | the internal `add_overflow`/`sub_overflow`/`mul_overflow`, `plain_number`/`fractional`, `wide_builtin`, `safe_abs` |
| `id/detail/call_policy.hpp` | `call_policy<F, E>`, `make_policy`, `with_flags<O>(pol)` (a flag as a call's policy) |
| `id/detail/error.hpp` | `error`, `error_message`, `error_exception` (compile time only), the error handler, `raise`, `constexpr_error` |
| `id/detail/introspection.hpp` | `grid_of`, `policy_of`, `interval_of`, `lower_of`, `upper_of`, `notch_of`, the `num_like` concept (and `detail::numeric`), `raw_t`, `as_rational` |
| `id/detail/storage.hpp` | the storage concepts, `as_double`, `to_value`/`from_value`, `raw_int64`, the lattice codec (`lattice_codec`, a Q format its S = 1 case), `max_index_of`, `round_quotient` |
| `id/detail/policy_ref.hpp` | `policy_ref`, `policy_buffer`: what `b.with<F>()`, `b.on_error(ec)` and `on_*()` return |
| `id/detail/lift.hpp` | `lift`, the combinator behind the lift operators; `is_expected_v`, `unwrap_t` |
| `id/detail/op_result.hpp` | what the result of `+`, `×` or `÷` needs: `exact_fits`, `exact_path_fits` (an exact wide path where the 64-bit kernels' intermediates could overflow), `point_scale` |
| `id/detail/rounding.hpp` | `classify_remainder`, `rounds_up`, `rounds_away`: the one rounding decision every integer path shares |
| `id/detail/assignment.hpp`, `assign_exact.hpp` | stores for integral, fractional and num sources; the exact and wide store, the out-of-range cascade, the `on_wrap` carry grid |
| `id/detail/addition.hpp`, `multiplication.hpp`, `division.hpp` | `addition<L, R>`, `multiplication<L, R>`, `division<L, R, F>`, `modulo<L, R, F>`, `divmod_result` |
| `id/detail/diag_text.hpp` | `diag_text`: `static_assert` messages with values |
| `id/detail/rational.hpp` | `rational` and its checked and unchecked arithmetic |
| `id/detail/number_text.hpp` | the number grammar of the literals and of text |
| `id/detail/id_text.hpp` | the grammar of a type's text (`"[0..10) 1/4 clamp"`) and its canonical text |
| `id/detail/constant.hpp` | `std::cw<V>` as the point V in the operators, comparisons and stores |
| `id/detail/float_bits.hpp` | floating points from their IEEE-754 bits: `frexp`, `ldexp`, `is_finite`, `abs_fraction` |
| `id/detail/grid_rational.hpp` | the grid-number vocabulary (§2a) |
| `id/detail/big_rational.hpp` | `big_int`, `big_rational`: the values of grid numbers past 64 bits, interned |
| `id/detail/limb_algorithms.hpp` | the limb kernels behind `wide_int` and `big_int`: carries, schoolbook multiply, Knuth's division, shifts, `euclid_gcd` |
| `id/detail/wide_int.hpp`, `wide_value.hpp` | `wide_int<N, Signed>` and the width rule `int_for_bits_t`; exact values and wide value-index arithmetic |
| `math/detail/adaptive.hpp` | the engine's foundation: the decision step, the Ziv driver, the stores, π / ln 2 / ln 10 at any precision, the series kernels |
| `math/detail/cores.hpp` | the integer path: one core per function |
| `math/detail/fp.hpp`, `dd.hpp` | the `double` and double-double kernels and their proved bounds; compiled out under `LIBQ_MATH_NO_FP` |
| `math/detail/minimax.hpp` | the double tier's minimax polynomials and their certified error bounds; generated by `tools/minimax/gen.py` (Sollya), not edited by hand |
| `math/detail/tiers.hpp` | the `double` and double-double tiers: which kernel applies, the per-call error bound, the decision |
| `math/detail/entry.hpp` | the engine's functions as tags in `math::detail::entry` (`exp_fn`, …): each one's domain, deduced output and evaluation onto a named output; the table, the unanchored grids |
| `math/detail/functions.hpp` | the call forms of every math function (`f(x)`, `f<Spec…>(x)`, `f<C>(x)`, `f<C, D…>(x)`): output specs, the kinds of arguments (nums here, quantities in `units/math.hpp`, multivectors in `units/detail/geoalg_exp.hpp`), and the macro that declares a function's public templates |
| `units/detail/algebra.hpp` | dimensions, magnitudes, kinds, origins, units, their definition objects, references, the exact unit conversion |
| `units/detail/define.hpp` | the declarations of your own: `unit`, `kind`, `base_dimension`, `base_unit`, `origin`, `basis_vector`, `pi` |
| `units/detail/quantity.hpp` | `id<quantity_key<R, Rep>>`: construction, arithmetic, casts, num's algorithms on quantities |
| `units/detail/point.hpp` | `id<point_key<R, O, Rep>>`: points from an origin, their shifts and comparisons |
| `units/detail/keys.hpp` | `unit_key`, `reference_key` and the tag types they key (`unit_t`, `reference_t`, `kind_t`, `origin_t`): what `fwd.hpp` names of the units |
| `units/detail/unit_grammar.hpp` | the grammar of a unit's text and the units a text may name (found by reflection in `q::units`) |
| `units/detail/unit_key.hpp` | a quantity's type as text: its unit, kind and origin read where the type is named, written back canonically |
| `units/detail/unit_text.hpp` | a quantity read from text: the unit it names and the exact factor into the quantity's (`units/io.hpp`) |
| `units/detail/geoalg_exp.hpp`, `geoalg_log.hpp` | `math::exp`, `log` and `sqrt` of a multivector, each part rounded once (`units/math.hpp`) |

`fwd.hpp` holds the forward declarations: `id/key.hpp` (a key is a
template argument of class type, so it is complete) and
`units/detail/keys.hpp` (the unit and reference keys, the tag types declared).

---

## 9. The units layer

`units.hpp` builds quantities on top of nums, with no type-list
metaprogramming. Its parts are in `units/`: the algebra, quantities and
points in `units/detail/` (together `units/core.hpp`), and the
catalog in `units/systems.hpp`.

**Values, not type lists.** A dimension (any number of base dimensions,
the SI ones among them, sorted by name and interned with
`std::define_static_array` as big grid numbers are), a magnitude (an exact rational × π^k), a unit (up to six
named-unit atoms, each with a decimal prefix and an exponent, plus a
magnitude), a kind and a reference are all structural values,
combined by `consteval` functions. The names users write are tags. A unit's
type is its canonical text (`unit_t<unit_key{"km/h"}>`), read back into its
value where it is first used and checked where it is formed; a named unit's
tag object also holds its definition, which is how a text finds a unit of
your own. A reference tag's type is its text too (`reference_t<reference_key{"[m]{height}"}>`).
A kind's and an origin's type carries a pointer to its definition
(`kind_t<P>`, `origin_t<P>`). So `si::metre * si::second / si::second` is
computed, not sorted, and m·s equals s·m. Identity is by content: a unit by its symbols, dimension, magnitude, kind
and origin; a kind by its name, dimension, recipe, kind boundary and parent
chain. A kind or origin reference inside these values is a plain pointer that
is never null: none is the named object `kind_def::none` or `origin_def::none`, told by its
empty name, because under GCC's `-fsanitize=undefined` `&obj == nullptr` (and
under `-fsanitize=pointer-compare` `&a == &b`) is no constant expression. A reference is its kind, unit, whether the kind is the unit's
own, and the kinds of a product; a quantity's type spells it as the text of
its key, so the reference itself prints only where it is a template argument.

**A conversion is a rescale.** `conversion_factor<From, To>` is the ratio of
the two magnitudes. `detail::rescale<M>(v)` multiplies a num by the
rational M as `v * std::cw<M>`, which scales the grid and keeps the raw (§1, point
operands), then re-wraps it in v's policy. So km → mm on `id<"[0..10]">` is
the same `uint8_t`. A factor with π has no exact grid; `in()` refuses it, and
`value_cast` across π goes through `engine::pi_scale_core`, which multiplies by π
at the bits the output needs.

**The common unit.** `+`, `-`, `%` and the comparisons convert both operands
to `sum_reference<A, B>()`, whose magnitude is the gcd of the two, then run
num's operator. The common kind is the nearest common ancestor in the ISQ
tree. `*` and `/` combine units and kinds with `product_reference<A, B, ±1>()`.

**Kinds.** `implicit_v<From, To>` decides implicit conversion: up the tree, from
a matching recipe, never across a distinct kind's boundary.

**Operations as constraints.** Every operator is constrained on the number
operation it runs (`number_op`, `summable`), so `requires` probes are honest.
Each reason a units operation can be wrong is a deleted overload with a
message (`= delete("…")`).

**num's algorithms on quantities** (`mul<C>`, `div<C>`, `sum`, `divmod`,
`parse`, the predicates, the casts, `lerp`) all follow one
pattern: convert the operands exactly into the target's unit with `rescale`,
call the num function on the numbers, and wrap the result
(`detail::wrap_out`, `make_quantity`). `mul<C>` and `div<C>` fold the
factor between the product's unit and `Out`'s into the dividend's grid, so
the one rounding stays one. The hooks (`q.on_wrap(f)` …) return a
`quantity_action_ref` around the num's `policy_ref`; its stores take
quantities, and `on_quantity` wraps `f` so that it sees the quantity.

**Trig of π-scaled angles.** `units/math.hpp`'s `engine::pi_trig_core` takes an
angle x in a unit of magnitude r·π. t = x·r half turns is exact, so
k = round(2t) quarter turns is exact, and only r' = π·(t − k/2), at most π/4,
is approximated, at the bits the output needs. The core's `exact()` returns
Niven's rational values (6t an integer: 0, ±1/2, ±1) exactly, so they round
correctly under directed modes too. The quadrant k mod 4 picks sin or cos of
r' and the sign.

**Text.** `to_string` and the `std::formatter` print the number and then the
unit symbol.

---

## 10. The math engine

[The math engine](advanced/math-engine.md#how-it-works) describes it from the user's side:
the four paths, the precision that follows the output grid, Ziv's strategy.
This section has the details of the floating-point tiers and the guards that
keep them equal to the integer path.

### The double and double-double tiers

The double tier's kernels are polynomials sized to the output: each gets the
fewest terms whose approximation error stays 10 bits below the output's notch.
`sin`, `cos`, `tan` and `sinh` evaluate Taylor series, whose first omitted term
bounds that error. `exp`, `log` (its atanh series), `atan` and `asin` evaluate
minimax polynomials, which need 2–5 fewer terms: `math/detail/minimax.hpp`
holds a fit for each number of terms, generated by
`tools/minimax/gen.py` with Sollya, whose `supnorm` certifies an
upper bound of each fit's relative error. That bound takes the place of the
first omitted term; Sollya is needed only to regenerate the header.
`math_engine.test.cpp` samples every fit against the dd tier's functions: its
error stays within the bound and reaches at least half of it. `sin` onto a
2^-20 grid evaluates 6 terms where the full kernel has 9; `exp` onto 10^-6
evaluates 9 of 13. Every kernel carries a bound proved at compile time from
its own coefficients and argument range: the approximation error, the rounding
of each Horner step, the coefficients' and constants' roundings, and the range
reduction's. The full kernels prove about 2^-51 of the result (`log` 2^-50.4,
`asin` 2^-50.0).

`asin` and `acos` divide nowhere: on |x| ≤ ½, asin x = x·q(x²); above,
π/2 − 2·asin √u with u = (1 − x)/2 exact, and acos is π/2 − asin x, 2·asin √u
or π − 2·asin √u. `atan` and `atan2` reduce with one division at most: the
swap to |t| ≤ 1 and the π/6 step fold into one quotient,
(n − c·d)/(d + c·n). The bounds are tight: measured against `__float128`, the
kernels' worst errors reach up to 0.99 of them. An input that is not a double
exactly adds its rounding times the function's slope. A kernel takes outputs
up to the bits where its full-size bound still decides about 3 results in 4
at the output's largest values: 48 for `sin`, `cos` and `exp`, 47 for `log`,
`atan`, `pow`, `cbrt`, `sinh`, `asinh` and `acosh`, 46 for `asin`, `acos` and
`tan`. Past 46 bits `sinh`,
`asinh` and `acosh` take sharper forms that cost 15–40% more: `sinh` the odd
series below ln 2 (no cancellation) and (e − 1/e)/2 above it; `asinh` and
`acosh` ln(1 + u) with u as an exact sum of two doubles, through the log's
two-double result. `pow` and `cbrt` multiply the log's error by
|y| = |e·ln b|, so past 42 bits they take the log as a sum of two doubles
(within 2^-56 relative) and their limit holds up to |y| = 16. Whenever
the bound does not place the result in a single slot, the dd tier or the
integer path decides. Tests check every kernel against its bound and that the
tiers agree slot for slot.

The dd tier works the same way with values carried as a sum of two doubles. Its
kernels use table-driven reductions: 2^(i/64)·2^(j/4096) for `exp`, sin(jπ/128)
for `sin`, `cos`, `asin` and `acos`, the angles B ± atan(j/32) with B = 0, π/2
or π for `atan` and `atan2`, ln(j/128) for `log`, and 128 cube roots for `cbrt`;
`sqrt` is a Newton step from the `double` root. A quotient goes into the
reduction unevaluated: `atan2(y, x)` reduces to (y − c·x)/(x + c·y), and `atanh`
likewise, so each divides once in double-double, not twice. `asin` takes its
table step from the smaller of |x| and √(1 − x²) and needs no double-double
quotient. Every table and coefficient comes at compile time from the integer
path's series, computed only in translation units that use the tier.

What a call costs around its kernel is kept to a few operations: the bound
follows from the input and the value, so a kernel returns two doubles in
registers; the roundings of the decision's own arithmetic are one constant per
output; a directed mode takes a floor, not a branch on the remainder's sign; and
a function that cannot leave the output's range (`sin` onto [−1, 1]) has no
range check.

There are two sets of kernels, full and lean, each with bounds proved like the
double tier's. The full ones carry every term in double-double but a series'
last few, which lie below 2^-53 of the sum. The lean ones have the same tables
and reductions, but only the table values, the reduced argument and the leading
products (all error-free) in double-double, and the rest in double.

| Bound | Full | Lean |
|---|---|---|
| `sin`, `cos` (absolute, plus 2^-104.4·max(1, \|x\|) from the reduction) | 2^-98.2 | 2^-70.3 |
| `exp` (relative) | 2^-101.7, plus 2^-104.4·max(1, \|x\|) | 2^-77.6 |
| `log` (absolute, plus 2^-101 per unit of the binary exponent) | 2^-103.7 | 2^-75.3 |
| `atan`, `atan2` (absolute) | 2^-100.8 | 2^-69.0 |
| `asin`, `acos` (absolute) | 2^-100.5 | 2^-69.5 |
| `cbrt` (relative) | 2^-102.8 | 2^-68.0 |

The others are built from these, once for both sets (`tan` = `sin`/`cos`, the
hyperbolics from `exp`, their inverses from `log`, `pow` from `log` and `exp`),
each bound adding the proved error of the double-double operations in between.
`sqrt` (2^-103) and `hypot` (2^-102) have one kernel each. Tests check every
kernel against its bound, with the integer path at 150 bits.

A lean kernel goes first up to the bits of output where its bound still decides
3 results in 4, 65 for `atan` to 74 for `exp`; past them the full kernel runs
alone. Onto a 2^-52 amplitude grid the lean kernels leave about one result in
60 000 undecided, onto 2^-60 about one in 400; those go to the full ones.

The full bounds decide nearly every result up to 2^94 notches from 0. Up to
2^62 the index is an `int64`; past that it is 128 bits, as is the index of an
input past 63 bits.

### Where correctness comes first

The fast tiers exist only to return the integer path's answer sooner. Wherever
a faster choice could, under some build, input or storage, return a different
grid point, the engine takes the slower one. Each choice below gives up speed
measured on x86-64 with `-mfma`.

| Choice | What it guards against | What it costs |
|---|---|---|
| The double tier's bounds proved, not measured: every rounding of every step counted at its worst, times 1.5 | a kernel error the measurements missed (an input, a compiler, a platform) turning into a wrong slot | the proofs are worst cases, about 2–4 times the error measured, so outputs near a kernel's limit fall back to the dd tier for up to 13% of inputs |
| The dd kernels' bounds proved the same way, times 1.5 | the same, for outputs past the double tier's limits | those take the dd tier, 2–9 times slower than the double tier |
| `-ffast-math`, `-fassociative-math` and `-ffinite-math-only` builds rejected with an `#error` | reassociation adding roundings the proofs did not count and breaking the error-free sums; NaN and infinity tests folded away | such builds do not compile |
| Strict decision tests: a value within the bound of a slot boundary, exact ties and exact grid points under directed rounding go to the integer path | a rounding the double arithmetic cannot settle | the integer path's time for those inputs; rare for irrational results, every time for exact ones such as `sqrt` of a perfect square under `round_floor` |
| `nearbyint` to round the value index, not adding and subtracting 1.5·2^52 | reassociation (an `-fassociative-math` no macro announces) folding the add-subtract away; the tests then pass a non-integer and return a wrong slot | 0.1–0.4 ns per call |
| Range checked in double before the index becomes an integer; no finite checks, since NaN and infinities fail every comparison | a huge or non-finite kernel value converted to an integer (undefined behaviour) | none measured |
| Inputs that are not doubles exactly (decimal notches, rational storage) add their conversion error times the function's slope to the bound | a decimal input's rounding moving a result across a boundary | slightly more fallbacks for those inputs |
| Error-free sums fenced against FMA contraction (`__builtin_assoc_barrier`), the error-free product's rounded part computed as `fma(a, b, +0)` | GCC's default `-ffp-contract=fast` fusing a rounded product into a later sum, which made the dd tier 1–2 notches wrong at `-O2` | about 2% more instructions in the dd tier, no measurable time |
| The dd tier only for value indices below 2^94 | a bound as wide as a notch | finer or wider outputs take the integer path |
| The full dd kernels carry about 100 bits even when the output needs 50, behind a lean kernel | an undersized kernel for some output | a result the lean kernel leaves undecided pays both |
| Every constant and table computed at compile time from the integer path's own series, never written out as literals | a constant that drifts from the series it should equal | compile time only: about 0.1–0.3 s in a translation unit that uses the dd tier, nothing in one that does not |

What the tiers never trade away: they return a result only when it provably
equals the integer path's, and the integer path is the only path at compile
time and without an FPU. A build cannot change a value; it can only change how
fast the value comes.

Speed that can still be won without giving any of this up: tighter proofs
for `cbrt` and `pow`, whose double-tier bounds grow with the input.
