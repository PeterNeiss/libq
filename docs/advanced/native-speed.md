# How close to native speed

A num is one integer, so much of libq costs what native code costs. Some of it
cannot, however good the library gets. This page says when, and why.
[Writing fast code](../guide/fast-code.md) says what to do about it.

"Native code" is two things, and the page keeps them apart:

- **Native** is what one writes without a thought for range or rounding.
- **Careful** is plain C++ that keeps the promises of the libq version: the same
  result for every input, and no undefined behaviour.

Where careful code is as slow as libq, the *promise* costs the time. That is a
**hard reason**: no library, compiler or trick removes it without dropping the
promise. Where careful code is faster than libq, the library has work left; the
[last section](#what-is-left) says where that is.

The figures are cycles per element, in loops over 1024 random values that fit (x86-64,
GCC 16, `-O3 -mfma`, best of five). `tools/perf_gate/native.py` measures all but
CORE-MATH's.

## Where there is no difference

| | Native | libq |
|---|---|---|
| `a + b` into a type that holds every sum | 0.1 | 0.1 |
| the same through a function that is not inlined | 2.1 | 2.2 |
| a number as a `double` | 2.0 | 2.0 |

The type adds no byte and no instruction: a num passes in a register, and what the
grids prove is not checked. All that follows is about what they cannot prove.

## Hard reasons

### 1. A value that may not fit has to be looked at

*When:* a store the grids do not prove, on any policy but `unsafe`.

| `c = a + b`, both on [0, 100] | Cycles |
|---|---|
| native, no check | 0.1 |
| careful: compare, keep the old value, note the failure | 0.2 |
| libq, into an `error_set` | 0.2 |

Whether 60 + 70 happens is known at run time only. The compare is one instruction, but
in a loop that does nothing else it doubles the work.

**A running total is worse.** If a step that fails leaves the total as it was, each step
depends on the outcome of the last, and nothing can run side by side:

| Sum of 1024 bytes | Cycles |
|---|---|
| native | 0.3 |
| careful, checked at each step | 1.0 |
| libq, checked at each step | 1.1 |
| `sum<Target>(v)`, checked once at the end | 0.3 |

### 2. An exact result needs more bits

*When:* products and long sums, above all past 64 bits.

The product of two 16-bit numbers has 32 bits, and a sum of many needs more. Twice the
width is half the values per SIMD register, and past 64 bits no instruction handles the
number in one step.

| | Native | Careful | libq |
|---|---|---|---|
| dot product of Q15 samples | 0.1, **wrong** | 0.6 | 0.6 |
| sign of a sum of two 64-bit integers | 0.5, **wrong** | 3.5 | 3.7 |
| product of two 52-bit numbers, rounded | 0.3, 53 bits | 4.0 | 4.1 |

The first two native versions overflow, and on these inputs the results are false. The
third uses `double`, which drops the low half of the product.

**There is no exponent to save bits.** A `double` spends 53 bits wherever the value is. A
grid spends them on the whole range: 10⁻⁹ to 10⁹ in steps of 10⁻⁹ takes 60 bits, and a
product of two such numbers 120. In return, the step is the same everywhere.

### 3. The nearest value is not the one a shift gives

*When:* a store onto a coarser notch.

Dropping bits rounds toward −∞. Any other mode has to look at what was dropped, and a
notch such as 1/1000 has no bits to drop: it takes a multiplication.

| A product back onto its own notch | Careful | libq |
|---|---|---|
| 2⁻¹⁵, rounded down and kept in range | 0.6 | 0.5 |
| 2⁻¹⁵, to the nearest | 0.8 | 0.8 |
| 1/1000, to the nearest | 1.3 | 1.3 |
| 1/10000 times 2⁻⁵⁰ onto 2⁻³⁶, past 64 bits | 3.0 | 4.0 |

The shift alone, with no check, takes 0.4.

### 4. An exact quotient is a fraction in lowest terms

*When:* `a / b` without a named result.

One third has no finite binary or decimal form, so the exact quotient keeps a numerator
and a denominator. To keep them small, and equal values alike, they are divided by their
gcd, a loop whose length depends on the numbers.

| Quotient of two 16-bit numbers | Cycles |
|---|---|
| native, `double` | 2.0 |
| careful, reduced by `std::gcd` | 136 |
| libq, `a / b` | 91 |

A quotient rounded onto a grid, `div<Out>(a, b)`, is no such case: 2.0, as native.

### 5. A correctly rounded function has to know more than its result

*When:* math functions, above all onto notches finer than a `double` resolves.

To round sin *x*, one must know on which side of a midpoint it lies, and the true value can
be very close to one. So the function computes extra bits, tests whether they decide, and
starts again with more if not. The C library promises no last digit and stops earlier.

| | `sin` | `exp` | `atan` |
|---|---|---|---|
| `std::`, the last digit not promised | 20 | 12 | 17 |
| [CORE-MATH](https://core-math.gitlabpages.inria.fr/), a `double` correctly rounded | 20–23, by version | 13 | 17 |
| `math::` onto 2⁻²⁰, every result correctly rounded | 17 | 22 | 22 |
| `math::` onto 2⁻⁵², the same | 23 | 19 | 26 |

An angle in turns or degrees is reduced exactly: its sine onto 2⁻⁵⁰ takes 62, its tangent
onto 2⁻⁵² 138. An arcsine into degrees takes 130 there, an arctangent 102.

Without `-mfma` (or `-march=x86-64-v3`, or `-march=native`) every fused multiply-add is a
call into the C library, and a sine onto 2⁻⁵² takes 137. The results are the same.

The test itself is cheap, as CORE-MATH shows for the one format whose closest cases have
been searched. Two costs remain:

- **Past 53 bits there is no native twin.** A result on 2⁻⁶⁰ does not fit a `double`, so
  every step takes a pair of them or more.
- **The rare second try.** On a grid of your own nobody has searched for the closest case,
  so the slow path has to stay, and a real-time budget has to count it.

The same promise rules out `-ffast-math`: reordered operations give other digits.

### 6. A type knows ranges, not relations

*When:* the program guarantees what the operands' types cannot express.

```cpp
id<"[0..200]"> x{57};
auto tens = x - x % 10_q;        // 50. The type says [-9..200].
```

The result is never negative, since the remainder is at most x. But the type of `-` sees
two ranges, [0, 200] and [0, 9], and both ends are possible for *some* pair of values. The
store back into [0, 200] is checked, although it cannot fail. The careful column clamps,
as the libq version does:

| `x - x % 10` | Native | Careful | libq, `clamp` |
|---|---|---|---|
| | 0.3 | 0.7 | 0.6 |

Following such relations through a program is what a theorem prover does, not a type.
Loops are the common case: the range of a sum depends on how often the loop runs, which
no type of an element says. `unsafe` hands the proof to you.

### 7. A failure has to travel

*When:* a function that may fail is not inlined.

| Sum of two bytes, by a call | Cycles |
|---|---|
| native, cannot report | 2.1 |
| careful: a `bool`, the value through a pointer | 4.0 |
| libq: a `std::expected` | 5.0 |

The caller needs two answers, the value and whether there is one, and has to branch on the
second. Inlined, or in a loop over an `error_set`, most of it disappears.

## What is left

Every pair of careful code and libq above is within a tenth of each other, with these
exceptions:

| | Careful | libq | |
|---|---|---|---|
| a call that may fail | 4.0 | 5.0 | a `std::expected` carries an error code, not a `bool` |
| `c = a + b` on [0, 200], into an `error_set` | 0.6 | 0.9 | the sum needs nine bits, and GCC compares it in 32 |
| a product of 1/10000 steps and 2⁻⁵⁰ ones, onto 2⁻³⁶ | 3.0 | 4.0 | the clamp, and an offset for the sign |
| `exp` onto 2⁻⁵² | 13 ² | 19 | a kernel that carries more digits, for every notch down to 2⁻⁵⁸ |
| `atan` onto 2⁻⁵² | 17 ² | 26 | the same, down to 2⁻⁶⁵ |

² CORE-MATH, onto a `double`, to the nearest.

The figures hold where these conditions do:

- **The compiler has to see the loop.** Stores vectorize at `-O3`. At `-O2` GCC takes only
  the simplest loops, for libq and for careful code alike.
- **The bounds pick the lanes.** libq computes in the narrowest integer that holds every
  value the *types* allow. Careful code may know more, and use half the width.
- **Past 64 bits a loop is scalar**, and past 128 the arithmetic runs in limbs. There is no
  careful version of that to compare with in this page.
- **A result on the boundary that decides the rounding** takes the integer path of a math
  function, which costs a few hundred cycles. Under `round_floor`, `round_ceil` and
  `round_toward_zero` that is a result exactly on a grid point, and under a mode to the nearest
  one exactly between two, which is rare. The usual exact results are recognised first: at 0
  and 1, such as `sin(0)` and `log(1)`, a power in `log2(8)`, `log10(100)` and `exp2(3)`,
  multiples of 30° and 45°, and `cbrt(8)`, `hypot(3, 4)` and `pow(4, 1.5)`.

**Checks are no reason to expect slow code.** Of the hard reasons, only the first is about
safety, and it costs a fraction of a cycle. The others are about exactness, and native code
that needs the same digits pays the same.
