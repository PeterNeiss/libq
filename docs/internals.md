# Internals

How the library works inside, and why, for contributors: adding an operator,
debugging a storage edge case, reasoning about performance or the units. For the
user's view start with [Getting started](getting-started.md).

[1 Grid invariants](#1-grid-invariants) ·
[2 Storage encoding](#2-storage-encoding) ·
[3 Numbers past 64 bits](#3-numbers-past-64-bits) ·
[4 The integer path of a lattice](#4-the-integer-path-of-a-lattice) ·
[5 Stores and policies](#5-stores-and-policies) ·
[6 Errors](#6-errors) ·
[7 The units](#7-the-units) ·
[8 The math engine](#8-the-math-engine) ·
[9 The headers](#9-the-headers)

"Rational" below is `q::detail::rational`, an exact 64-bit fraction. It is the raw
of continuous grids and the type of the 64-bit fast paths, and no part of the user
API.

## 1. Grid invariants

`grid::valid()` checks a num's grid when the type is instantiated. Only for a bad
one does `grid::validate` form the messages, since a check that passes should cost
little:

- **Lower ≤ Upper**, and **the notch is not negative**: decoding is
  Lower + raw·Notch.
- **The notch divides the interval.** Lower itself need not be a multiple of the
  notch. A grid whose lattice passes through 0 is *anchored* (`grid::anchored()`);
  on another one, every value is a whole number of its *value unit*
  gcd(Notch, Lower) (`grid::value_unit()`).
- **Notch 0 means continuous** and needs a denominator bound, which sizes the
  fraction of every exact result. A grid *value* may lack the bound, as the result
  of an operation past 1024 bits does; no num can have that grid.

So the grid arithmetic itself needs no run-time check: every `a + b` lies in
`grid_of<A> + grid_of<B>`.

**Derived notches.** `grid{lo, hi}` takes gcd(1, Lower, Upper). A floating-point
limit is its exact binary value, so one that would need a notch finer than 1/1024
is rejected: 0.1 is 3602879701896397/2⁵⁵, and the author meant `0.1_q`.

**Open limits** move in by one notch at construction. The grid is stored closed, so
it is the same value, and type, as the closed spelling.

**Points in a product** scale the other operand's lattice: `grid × point{c}` has
notch N·|c| rather than 0. `detail::point_scale` then reuses the operand's index as
the result's, counted from the far end for c < 0.

**Unanchored operands.** A sum lies on (La + Lb) + gcd(Na, Nb)·ℤ. A product
(La + i·Na)(Lb + j·Nb) differs from La·Lb by multiples of Na·Nb, Na·Lb and Nb·La, so
its notch is their gcd (`detail::product_notch`). `hull` refines the gcd by the
offset Lb − La where two lattices do not line up.

## 2. Storage encoding

Storage is a function of the grid alone, `raw_for_t<G>` in `grid.hpp`:

```text
  Lower == Upper (a point)          ───▶  empty raw      (reads as index 0)
  Notch == 0                        ───▶  rational raw   (wide_rational where the bound passes 64 bits)
  more than 2⁶⁴ indices             ───▶  wide_int raw   (the index in 64-bit limbs)
  raw_counts_from_zero<G>: whole
    numbers, or values below 0 on a
    lattice through 0, and no wider
    type than the index             ───▶  integer raw    (value/Notch: the value, or a signed Q format's word)
  otherwise                         ───▶  unsigned raw   (the 0-based notch index)
```

The storage **concepts** in `id/detail/storage.hpp` partition every num by what its
raw holds. The groups are disjunctions of the leaves, so they subsume them in
`requires` clauses:

| Concept | Raw | Meaning |
|---|---|---|
| `value_storage<B>` | | the raw is the value: one of the next three |
| ├ `rational_storage<B>` | `rational` | an exact 64-bit fraction |
| ├ `fraction_storage<B>` | `wide_rational<K>` | a continuous grid whose bound passes 64 bits |
| └ `integer_value_storage<B>` | a builtin integer | the plain value |
| `multiple_storage<B>` | a signed builtin integer | value/Notch, for another notch than 1 |
| `index_storage<B>` | | the raw is a 0-based index; value = Lower + raw·Notch |
| ├ `point_storage<B>` | `point_slot` | a point's empty raw, read as index 0 |
| ├ `integer_index_storage<B>` | a builtin integer | |
| └ `wide_index_storage<B>` | `wide_int` | more than 2⁶⁴ indices |
| `integer_storage<B>` | | `index_storage`, `integer_value_storage` or `multiple_storage` |

Dispatch on the **storage concept, not on the raw type's signedness**: a
whole-number grid above 0 has an unsigned raw that is the value. Three helpers read
a num:

| Helper | Gives |
|---|---|
| `detail::as_rational(x)` | the value as a `rational`, lossless |
| `raw_int64(b)` | the **raw**, widened to `std::int64_t` |
| `to_value(b)` | the **value**, truncated to `std::int64_t`; `from_value` is the inverse |

One trait describes the grid rather than the storage: `integer_lattice<B>` (the notch
and Lower are integers, so every value is).

## 3. Numbers past 64 bits

**Grid numbers.** `grid_number` is the type of a grid's limits and notch. It is laid
out like `rational`. A value past that range points at an interned `big_rational`
(`std::define_static_object`). There is one form per value, so equal values are equal
template arguments. Interning is `consteval`: a big value exists only while
compiling, and run-time code reads it through constants.

The integer fast paths read `detail::lower64`, `upper64` and `notch64`, which fail
the build for a number past 64 bits instead of truncating it. Naming such a view
instantiates it even in a short-circuited `&&`, so hide it behind `if constexpr`.

**Wide raws.** `int_for_bits_t<Bits, Signed>` is the one width rule: a builtin integer
up to 64 bits, else a `wide_int`. More than 2⁶⁴ indices, or grid numbers past 64 bits,
make a num `wide_valued<B>`, and every operation on it takes the exact paths in
`id/detail/wide_value.hpp`. Those carry a value as an unreduced `wide_rational<K>`,
with K sized from the grids involved (`exact_limbs<Bs...>`).

**Integer `+` and `×`** run on value indices: J_L·(N_L/N) + J_R·(N_R/N) and J_L·J_R.
The work type is `std::int64_t` where the grids prove that no index overflows, so the
compiler keeps the value ranges. Otherwise it is an unsigned type as wide as the
result, whose wrapping arithmetic still yields the exact raw (`index_work_t`).

## 4. The integer path of a lattice

On a notched grid whose values fit `int64`, every value is n/K with n = slot·S + M:
K is the common denominator of the notch and Lower, the notch is S/K and Lower M/K. A
Q format has S = 1. Converting between value and raw is then integer arithmetic. The
descriptor is `lattice_codec<B>` in `id/detail/storage.hpp`, which also checks that
every n fits `int64`: the product of two Q16.16 can pass that. Where it does not
apply, the rational path does.

| Helper | Direction |
|---|---|
| `lattice_numerator(b)` | raw → n |
| `lattice_value(b)` | raw → reduced rational |

A store from a fraction takes the same shortcut (`store_checked` in
`id/detail/assignment.hpp`): the offset ((num/den) − Lower)/Notch is
(num·K − M·den)/(den·S), one division, and `round_quotient` places it.

**A store from a `double`, an integer or another num is planned**
(`id/detail/store_plan.hpp`). A plain `consteval` function reads the target's grid and
flags, and returns the plan, a struct: K, S and M, the limits as raws, the rounding mode,
the kernel, and `Every`, whether that kernel decides every source. The kernels take the
plan as an argument, so one kernel serves every type, and a constant plan folds into it.
They return the raw and a `store_status`. `finish_store` in `assignment.hpp` is the thin
wrapper that knows the types: it writes the raw, reports a failure and calls a hook. The
exact store is only compiled where the plan does not decide every source.

| Source | Plan | Kernel |
|---|---|---|
| `double`, `float` | `plan_double` | `store_double`: `binary`, `lattice` or `fine`, by the size of the numerators |
| an integer | `plan_integer` | `store_integer`, in 32 bits where everything fits them |
| a num on a lattice | the same, as a count of its unit onto the target's grid in that unit | `store_integer` |
| the total of a sum | the same | `store_total` |

A value on the edge - a tie, or one just past a limit - goes to `nearest_count`, which asks
the error of the product v·K, or to `store_double_exactly` or `store_integer_exactly`, in
128 bits. Each is one function for all types. The kernels test the range without a short
circuit: after `v < Least || v > Most` GCC expects most values outside, whatever a hint says
later, and lays the good path out of line. The predicates
`conversion_overflows` and `conversion_rounds` ask the same kernels.
`tests/fast_paths_plans.test.cpp` compares all of it with the exact store.

**Every num on a lattice is a count** of its unit, and so is a product of two.
`count_onto` in `id/detail/count_slot.hpp` maps such a count n to the target's raw,
⌊(n·Mul + Add + bias)/Den⌋. The bias is the rounding: 0 down, Den − 1 up, half of Den to
the nearest, so nothing looks at a remainder but a tie to even. It works in the narrowest
type that holds the bounds: 32 bits, where a loop then runs in SIMD lanes of that width,
64, a native 128, or up to four limbs. The division by the constant Den is a shift or a
multiplication. A clamp is a minimum and a maximum, and a store that cannot fail returns
no status (`total`).

`quotient_count` does the same for `div<Out>`, with a divisor of one limb. Where dividend
and divisor fit 31 bits it divides two `double`s, which vectorizes; the quotient cut off
is exact, since one just below an integer lies further from it than a `double` rounds.
Only what passes these takes the exact wide fractions.

**A `double`** is compared with the outermost doubles within the limits
(`double_within`), which decides the range for any limits. One past them that wraps
takes the same kernel up to the plan's `Reach`, and the exact function above it.

## 5. Stores and policies

**The flags of one store** are the type's, with the call's in place of those of the
same kind: a mode replaces the mode, `clamp` or `wrap` the range handling.
`store_flags_of<L, F>` in `id/detail/call_policy.hpp` is that rule, and every form of
a store uses it. A result that is computed straight onto a named output goes through
`store_twin<T, F>`: it is computed onto the same grid under those flags, and re-typed
back.

**An out-of-range value** then meets, in this order: a hook of this store, the flags
of this store, and a report channel. `dispatch_out_of_range` in
`id/detail/assign_exact.hpp` and `assignment.hpp` is shared by every source kind.
Without any of them the store does not compile: the constructors and assignments are
gated by `detail::store_proven`. A constant goes through a `consteval` constructor
instead.

**Flags** are constants of type `detail::flag<V>` that convert to their bits
(`id/policy_flag.hpp`). Every rounding mode carries the bit `detail::snap`, the
permission to round; alone it is `round_toward_zero`. `checked` has no bits:
`detail::is_checked(P)` is true for every policy without `unsafe`.

## 6. Errors

Errors have two shapes, each by role:

- **A store** has a policy and a channel, since the caller chose what happens when a
  value does not fit.
- **A result that can fail** is a `std::expected<T, error>`: `/` by a grid that holds
  0, `to<T>()`, `try_make`, `parse`, a named output that may miss. Where the grids
  prove that it cannot fail, it is a plain `T`.

[Policies](guide/policies.md#which-channel-reports-a-failure) lists the operations. A
`std::expected` is larger than a num, so it appears only as a parameter or a return
value, never in a member, a container or an iterator.

The operators take an `expected` operand and pass on the first error
(`id/detail/lift.hpp`), so `a / b * gain + offset` needs no unwrapping.
One operand carries a number (`detail::carrier`, §7).

## 7. The units

**Values, not type lists.** A dimension, a magnitude (an exact rational × π^k), a
unit (up to six named atoms, each with a prefix and an exponent, plus a magnitude), a
kind and a reference are structural values, combined by `consteval` functions. The
names users write are tags:

- A unit's type is its canonical text, `unit_t<unit_key{"km/h"}>`, and a reference's
  too. The text is read back into its value where it is first used.
- A kind's and an origin's type carries a pointer to its definition.
- A kind or origin pointer inside these values is never null: none is the object
  `kind_def::none` or `origin_def::none`, told by its empty name. Under GCC's
  `-fsanitize=undefined`, `&obj == nullptr` is no constant expression.

**Types moved to `q::detail`** lose argument-dependent lookup on `q`'s operators, so
`q::detail` names them with using-declarations (`units/detail/algebra.hpp`).

**A conversion is a rescale.** `detail::rescale<M>(v)` multiplies a num by the rational
M as a point, which scales the grid and keeps the raw (§1). A factor with π has no
exact grid: `in()` refuses it, and `value_cast` goes through `engine::pi_scale_core`.

**The rules are plain functions.** `units/detail/rules.hpp` takes references as values
and says what an operation makes of them, or why it does not exist (`unit_error`):
`conversion_of` two units, `sum_of` and `product_of` two references, `converts`,
`shift_of` two origins. An `id` asks while it compiles, and a variable keeps the answer
for each pair (`sum_v<A, B>`). `dynid` calls the same functions at run time, through
`units/detail/meaning.hpp`. So a rule has one place, and both classes agree.

**The common unit.** `+`, `-`, `%` and the comparisons convert both operands to
`sum_v<A, B>.Ref`, whose magnitude is the gcd of the two and whose kind is the
nearest common ancestor. `*` and `/` use `product_v<A, B, ±1>`.
`implicit_v<From, To>` decides which kinds convert.

**What numbers know of units** is one trait, `detail::carrier<T>`
(`id/detail/introspection.hpp`): the number that T carries, T on another number, and a
value of it. Cursors, limits, the lift operators, a call's flags and the math functions
work with quantities and points through it. No header in `id/` or `math/` includes one of
`units/` (`tests/layers.cmake`).

**num's algorithms on quantities** follow one pattern: convert the operands exactly
into the target's unit, call the num function on the numbers, wrap the result.
`mul<C>` and `div<C>` fold the factor between the units into the operand's grid, so
there is still one rounding. `quantity_action_ref` wraps a num's `policy_ref`, and
`on_quantity` a hook, so that it sees the quantity. A point holds a quantity as a quantity
holds a number, so what the two do alike is written once, in `lifted_members`.

**Trigonometry of degrees.** `engine::pi_trig_core` takes x in a unit of r·π. Then
t = x·r half turns and k = round(2t) quarter turns are exact, and only
π·(t − k/2), at most π/4, is approximated. `exact()` gives Niven's rational values.
The fast tiers do the same reduction in int64, and hand the rest to the radian kernels as
a `double` or as a pair. `tan` divides their sine and cosine. An arc into such a unit is the
radian kernel's result times d/(n·π), and `value_cast` across π one such product, each in
both tiers.

**Constraints.** Every operator is constrained on the number operation it runs, and
each reason that it can be wrong is a deleted overload with a message, so `requires`
probes are honest.

## 8. The math engine

[The math engine](advanced/math-engine.md#how-it-works) has the paths and the
guarantee. Here are the floating-point tiers, and what keeps them equal to the integer
path.

### The kernels

**The `double` tier** evaluates polynomials sized to the output: the fewest terms whose
error stays 10 bits below the output's notch.

- `sin`, `cos`, `tan` and `sinh` use Taylor series, whose first omitted term bounds
  the error. `exp`, `log`, `atan` and `asin` use minimax polynomials with 2–5 fewer
  terms, fitted with Sollya and certified by its `supnorm`
  (`math/detail/minimax.hpp`, generated by `tools/minimax/gen.py`).
- Every kernel carries a bound that is proved while compiling, from its coefficients
  and its argument range. It counts the approximation, each Horner step, the
  constants and the range reduction. The full kernels prove about 2⁻⁵¹ of the result.
- A kernel takes outputs up to the bits where its bound still decides about 3 results
  in 4: 48 for `sin`, `cos` and `exp`, 47 for `log`, `atan`, `pow`, `cbrt`, `sinh`,
  `asinh` and `acosh`, 46 for `asin`, `acos` and `tan`.
- `asin` and `acos` do not divide, and `atan` and `atan2` divide once at most. Near
  their limits `sinh`, `asinh`, `acosh`, `pow` and `cbrt` switch to sharper forms that
  carry the logarithm as a sum of two doubles.

**The double-double tier** has table-driven reductions, with every table computed
while compiling from the integer path's series. It has two sets of kernels. The lean
ones carry only the table values, the reduced argument and the leading products in
double-double. The full ones carry every term but the last few:

| Bound | Full | Lean |
|---|---|---|
| `sin`, `cos` (absolute, plus 2^-104.4·max(1, \|x\|) from the reduction) | 2^-98.2 | 2^-70.3 |
| `exp` (relative) | 2^-101.7, plus 2^-104.4·max(1, \|x\|) | 2^-77.6 |
| `log` (absolute, plus 2^-101 per unit of the binary exponent) | 2^-103.7 | 2^-75.3 |
| `atan`, `atan2` (absolute) | 2^-100.8 | 2^-69.0 |
| `asin`, `acos` (absolute) | 2^-100.5 | 2^-69.5 |
| `cbrt` (relative) | 2^-102.8 | 2^-68.0 |

The other functions are built from these. Of a `double`, `sin`, `cos`, `tan`, `exp`, `exp2`,
`atan`, `log`, `log2`, `log10`, `asin`, `acos`, `asinh`, `acosh`, `atanh` and `pow` have a
third, quick kernel (`quick_sincos_both` and the others), at half the lean one's time or
less. It goes first where its bound is at most about 1/16 of a notch:

| Quick kernel | Bound |
|---|---|
| `sin`, `cos` | 2⁻⁶³·⁸ |
| `tan` | 2⁻⁶²·⁸, times (1 + \|tan x\|)² |
| `exp`, `exp2` (relative) | 2⁻⁶³·⁸ |
| `atan` | 2⁻⁷¹·⁵ |
| `log`; `log2`; `log10` | 2⁻⁶⁶; 2⁻⁶⁵·⁵; 2⁻⁶⁷·² |
| `asin`, `acos` | 2⁻⁶⁹·² |
| `asinh`, `acosh`, `atanh` | 2⁻⁶⁶ |
| `pow` (relative), an exponent up to E | 2⁻⁶³·³ + 2⁻⁶⁶·⁸·E |
| `exp` of a multivector whose blades square to −1 (relative to e^a), λ ≤ 1 | 2⁻⁶²·⁶, with a scalar part 2⁻⁶¹·⁴ |
| `log` of one: the scalar part; a blade | 2⁻⁶⁶·⁸; 2⁻⁶⁹·⁴ |
| `sqrt` of one (relative), N blades | (4(N + 1)² + 64)·2⁻¹⁰⁶ |

It rounds only where a rounding stays below its bound. Onto a 2⁻⁵² grid `sin`, `cos` and `exp`
leave about one result in 800 to the full kernel.

A quick kernel does not finish its sum. It returns P, a `double` near the value, and the
far smaller rest as A·E + R. On a dyadic notch `dd_decide_parts` takes the index of P off
first and adds the last product to what remains. Rounding the sum, scaling it and taking it
apart again would be one long chain of dependent operations, and such a chain, not the
number of operations, is what a short function costs. `atan` finds its point next to |x|
in a table of 450 by the first bits of x, so it divides once. `log` does not divide: it finds
a factor R near 1/x in a table of 256, and x·R − 1 is a `double`. `log2` and `log10` multiply
its parts by a constant, `exp2` shares the tables of `exp`, and `tan` divides `sin` by `cos` once.
`asin` and `acos` find their angle in a table of 385 by the first bits of the smaller of x²
and 1 − x², while the root of 1 − x² is still running. `asinh`, `acosh` and `atanh` are a
logarithm of a sum or a quotient, whose rounding error goes into the logarithm's rest. `pow`
passes the parts of `log` to `exp` without adding them up.

Where the double-double tier leaves `cbrt`, `hypot` or `pow` open, and before the integer path
elsewhere, `double_cbrt`, `double_hypot` and `double_pow` ask whether the result is exact: every
product on the way is checked by its `fma` remainder. An exact result decides nothing under
`round_floor` and the like, however good the kernel is, and `cbrt(8)` and `pow(4, 1.5)` are
such results. The proofs show that the integer path finds the same (`ExactDouble.lean`).

`sqrt` needs no kernel where x is held in 53 bits and the result's index is below 2⁵²
(`exact_sqrt`). The hardware's root is then at most one off the integer sought, and the
remainder, in 64 bits, tells which way. So it decides squares and midpoints too.

Elsewhere a lean kernel goes first where its bound decides 3 results in 4, up to 65 bits
for `atan` and 74 for `exp`. Onto a 2⁻⁵² grid it leaves about one result in 60 000 to the
full kernel. The full ones decide nearly every result up to 2⁹⁴ notches from 0. A result
past an end of the output by more than its error bound is that end under a clamp,
without any rounding.

Tests check every kernel against its bound, and that the tiers agree slot for slot.
The [Lean proofs](../proofs/README.md) prove the bounds.

### Where correctness comes first

A fast tier may only return the integer path's answer sooner. Wherever a faster choice
could return another grid point under some build or input, the engine takes the slower
one:

| Choice | Guards against | Costs |
|---|---|---|
| bounds proved, not measured, and multiplied by 1.5 | a kernel error the measurements missed | the bounds are 2–4 times the error measured, so near a kernel's limit up to 13 % of the inputs fall back |
| `-ffast-math` and its parts rejected with an `#error` | reassociation that breaks the error-free sums, folded NaN tests | such builds do not compile |
| exact ties and exact grid points go to the integer path, unless an exact check in integers or `double`s finds them | a rounding the `double` arithmetic cannot settle | its time for those inputs |
| `nearbyint` to round the index, not adding and subtracting 1.5·2⁵² | reassociation folding that away | 0.1–0.4 ns per call |
| the range checked before the index becomes an integer | a huge or non-finite value converted to an integer | nothing measured |
| the input's conversion error times the function's slope added to the bound, for inputs that are no `double` | a decimal input's rounding that moves a result | a few more fallbacks |
| error-free sums fenced against contraction (`LIBQ_FP_BARRIER`) | GCC's `-ffp-contract=fast` fusing a product into a later sum | about 2 % more instructions in the double-double tier |
| constants and tables computed from the integer path's series | a literal that drifts from the series | 0.1–0.3 s of compile time where the tier is used |

## 9. The headers

There are four components, each a header in `q/` and a folder of the same name:
`id` (the number), `math`, `units`, and `dynid`, which nothing else includes. The public headers are in the [documentation
map](README.md#headers); each folder's `detail/` has the implementation. Text, random
numbers and mdspan are opt-in headers, which keeps `<ostream>`, `<format>` and
`<cmath>` out of the core.

`id.hpp` includes `id/detail/core.hpp` and then the layers that need the complete
type: `id/compare.hpp`, `casts.hpp`, `arithmetic.hpp`, `range.hpp`, `cursor.hpp`,
`numeric_limits.hpp`. `units.hpp` is `units/core.hpp` (the machinery) and
`units/systems.hpp` (the catalog). `fwd.hpp` is `id/key.hpp` and
`units/detail/keys.hpp`: a key is a template argument, so it is complete.

| Header | Holds |
|---|---|
| `id/detail/config.hpp` | the build options and platform features (`__int128`, FMA, exceptions); the C++26-reflection `#error`; included first everywhere |
| `id/detail/core.hpp` | `id<key{G, P}>`: construction, compound assignment, `++`/`--`, `to<T>`, `parse(first, last)`, hooks, `detail::point_v`, `_q` |
| `id/detail/numbers.hpp` | the internal `add_overflow`/`sub_overflow`/`mul_overflow`, `plain_number`/`fractional`, `wide_builtin`, `safe_abs` |
| `id/detail/call_policy.hpp` | `call_policy<F, E>`, `make_policy`, `store_policy<L>(pol)`: the flags of one store over the type's |
| `id/detail/error.hpp` | `error`, `error_message`, `error_exception` (compile time only), the error handler, `raise`, `constexpr_error` |
| `id/detail/introspection.hpp` | `grid_of`, `policy_of`, `interval_of`, `lower_of`, `upper_of`, `notch_of`, the `num_like` concept (and `detail::numeric`), `carrier`, `raw_t`, `as_rational` |
| `id/detail/storage.hpp` | the storage concepts, `as_double`, `to_value`/`from_value`, `raw_int64`, the lattice codec (`lattice_codec`, a Q format its S = 1 case), `max_index_of`, `round_quotient` |
| `id/detail/policy_ref.hpp` | `policy_ref`, `policy_buffer`: what `b.with(F)`, `b.on_error(ec)` and `on_*()` return |
| `id/detail/lift.hpp` | `lift`, the combinator behind the lift operators; `is_expected_v`, `unwrap_t` |
| `id/detail/op_result.hpp` | what the result of `+`, `×` or `÷` needs: `exact_fits`, `exact_path_fits` (an exact wide path where the 64-bit kernels' intermediates could overflow), `point_scale` |
| `id/detail/rounding.hpp` | `classify_remainder`, `rounds_up`, `rounds_away`: the one rounding decision every integer path shares |
| `id/detail/store_plan.hpp` | how a store works, as a value: `plan_lattice`, `plan_double`, `plan_integer`, and the kernels that take a plan (§4) |
| `id/detail/count_slot.hpp` | counts onto a lattice in the narrowest integers, for stores, `mul<Out>` and `div<Out>` |
| `id/detail/assignment.hpp`, `assign_exact.hpp` | stores for integral, fractional and num sources; the exact and wide store, the out-of-range cascade, the `on_wrap` carry grid |
| `id/detail/addition.hpp`, `multiplication.hpp`, `division.hpp` | `addition<L, R>`, `multiplication<L, R>`, `division<L, R, F>`, `modulo<L, R, F>`, `divmod_result` |
| `id/detail/diag_text.hpp` | `diag_text`: `static_assert` messages with values |
| `id/detail/rational.hpp` | `rational` and its checked and unchecked arithmetic |
| `id/detail/number_text.hpp` | the number grammar of the literals and of text |
| `id/detail/id_text.hpp` | the grammar of a type's text (`"[0..10) 1/4 clamp"`) and its canonical text |
| `id/detail/constant.hpp` | `std::cw<V>` as the point V in the operators, comparisons and stores |
| `id/detail/float_bits.hpp` | floating points from their IEEE-754 bits: `frexp`, `ldexp`, `is_finite`, `abs_fraction` |
| `id/detail/grid_rational.hpp` | the grid-number vocabulary (§3) |
| `id/detail/big_rational.hpp` | `big_int`, `big_rational`: the values of grid numbers past 64 bits, interned |
| `id/detail/limb_algorithms.hpp` | the limb kernels behind `wide_int` and `big_int`: carries, schoolbook multiply, long division (one function for all widths past four limbs), shifts, `euclid_gcd` |
| `id/detail/wide_int.hpp`, `wide_value.hpp` | `wide_int<N, Signed>` and the width rule `int_for_bits_t`; exact values and wide value-index arithmetic |
| `math/detail/adaptive.hpp` | the engine's foundation: the decision step, the Ziv driver, the stores, π / ln 2 / ln 10 at any precision, the series kernels |
| `math/detail/cores.hpp` | the integer path: one core per function |
| `math/detail/fp.hpp`, `dd.hpp` | the `double` and double-double kernels and their proved bounds; compiled out under `LIBQ_MATH_NO_FP` |
| `math/detail/minimax.hpp` | the double tier's minimax polynomials and their certified error bounds; generated by `tools/minimax/gen.py` (Sollya), not edited by hand |
| `math/detail/tables.hpp` | the double-double kernels' large tables, written out since computing them is slow; generated by `tools/dd_tables.cpp`, and compared with the computed ones by a test |
| `math/detail/tiers.hpp` | the `double` and double-double tiers: which kernel applies, the per-call error bound, the decision |
| `math/detail/entry.hpp` | the engine's functions as tags in `math::detail::entry` (`exp_fn`, …): each one's domain, deduced output and evaluation onto a named output; the table, the unanchored grids |
| `math/detail/functions.hpp` | the call forms of every math function (`f(x)`, `f<per<K>>(x)`, `f<Out>(x)`, `f<Out, In>(x)`, each with trailing flags), for every kind of argument, and the macro that declares them |
| `units/detail/algebra.hpp` | dimensions, magnitudes, kinds, origins, units, their definition objects, references |
| `units/detail/rules.hpp` | which conversions, sums, products and origin shifts there are, and in what unit: plain functions of references |
| `units/detail/meaning.hpp` | the same for types known only at run time: a number, a quantity or a point as a value |
| `units/detail/define.hpp` | the declarations of your own: `unit`, `kind`, `base_dimension`, `base_unit`, `origin`, `basis_vector`, `pi` |
| `units/detail/quantity.hpp` | `id<quantity_key<R, Rep>>`: the exact unit conversion of a number, construction, arithmetic, casts, num's algorithms on quantities, what a quantity and a point do alike |
| `units/detail/point.hpp` | `id<point_key<R, O, Rep>>`: points from an origin, their shifts and comparisons |
| `units/detail/keys.hpp` | `unit_key`, `detail::reference_key` and the tag types they key (`unit_t`, `reference_t`, `kind_t`, `origin_t`): what `fwd.hpp` names of the units |
| `units/detail/unit_grammar.hpp` | the grammar of a unit's text and the units a text may name (found by reflection in `q::units`) |
| `units/detail/unit_key.hpp` | a quantity's type as text: its unit, kind and origin read where the type is named, written back canonically |
| `units/detail/unit_text.hpp` | a quantity read from text: the unit it names and the exact factor into the quantity's (`units/io.hpp`) |
| `units/detail/geoalg_exp.hpp`, `geoalg_log.hpp` | `math::exp`, `log` and `sqrt` of a multivector, each part rounded once (`units/math.hpp`) |
| `units/detail/geoalg_exp_center.hpp`, `geoalg_log_center.hpp` | the same where parts of the argument commute, over the blade that commutes with every part |
| `units/detail/geoalg_center_num.hpp` | the numbers those two compute with, each with a bound of its error: fixed point at any precision, double-double for the fast path |
| `dynid/detail/dyn_type.hpp` | the table of `dynid`'s types, the word that holds a type and a value, the exact operations |
| `dynid/detail/dyn_plan.hpp` | `dynid`'s fast paths: a plan for each pair of types |
