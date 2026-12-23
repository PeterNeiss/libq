# Exact arithmetic

How each operation forms its result type, how a division is computed, how every
rounding mode rounds, and how large fractions can get. The everyday view is in
[Arithmetic](../guide/arithmetic.md).

## Result grids

The result grid follows from the operands' grids and holds every value the
operation can produce:

| Operation | Result interval | Result notch |
|---|---|---|
| `a + b`, `a - b` | the sum or difference of the intervals | the gcd of the two notches |
| `a * b` | the extremes of the four corner products | the product of the notches |
| `-a` | the interval mirrored | the same |
| `min(a, b)`, `max(a, b)` | [min of the lowers, min of the uppers], [max of the lowers, max of the uppers] | the gcd |
| `lerp(a, b, t)` | the hull of `a`'s and `b`'s ranges, when `t`'s grid lies in [0, 1] | that of `a + (b − a)·t` |
| `a * c`, `a / c` (c a nonzero point) | scaled by c | N·\|c\|, N/\|c\|: the raw is reused |
| `a / b` | see [division](#division) | |
| `a % b` | \|r\| < max\|b\| and \|r\| ≤ max\|a\|, with the signs the rounding mode allows | the gcd |

**Scaling by a point** costs about one native multiplication. `x * 1.5_q` on
`id<"[0..100]">` has the notch 1.5 and the same raw, so `c * 9_q / 5_q + 32_q`
converts ℃ to ℉ without a fraction.

**Off the multiples.** Where a lower limit is no multiple of the notch, the
result finds its own lattice: the sum of two `id<"[0.5..255.5] 1">` lies on the
integers.

## Result policies

A result keeps the policy its operands share. A point with the default policy
(`2_q`) does not count, and operands with different policies give the default.
The policy acts at the next store, never in the operation: with
`id<"[0..10] round_floor"> a{7}`, both `a / 2_q` and `(a + 0_q) / 2_q` are 3.5.

`std::common_type_t<L, R>` is the hull of both grids with the gcd notch, under the
same rule.

## Division

`a / b` is the exact quotient. `div(a, b, mode)`, and `x /= b` on a type that
rounds, round it. The types decide while compiling how it is computed:

| Division | When | Result grid | Cost |
|---|---|---|---|
| exact | `a / b` | a [continuous grid](#bounded-continuous-grids) | a fraction, reduced by a gcd |
| by a point | `a / c`, c a nonzero point | a's grid scaled by 1/c, notch N/\|c\| | none: the raw is reused |
| on integers | a mode, both on whole numbers | whole numbers | a native division |
| fixed point | a mode, both on one notch 1/N | the same notch | `(a.raw * N) / b.raw`, as in a Q format |
| onto a's notch | a mode, any other notched `a` | a's notch | one integer division where the values fit 64 bits |

```cpp
using fp = id<"[0..255] 1/256">;                           // Q8.8
auto q = div(fp{200}, fp{3}, round_toward_zero);           // 66.6640625, raw 17066
```

The result's interval widens as always: a Q8.8 by a Q8.8 is an
`id<"[0..65280] 1/256">`, since 255 divided by the smallest nonzero divisor,
1/256, is 65280.

**Plain or expected.** A divisor grid without 0 gives a plain num, one with 0 a
`std::expected`. A quotient whose fraction could need more than 1024 bits has no
type, so `/` does not compile; `div<Out>` rounds it onto a type you name.

**The remainder.** `%` and `mod(a, b)` belong to the quotient rounded toward
zero, whatever the operands' types round. A mode at the call changes both, and
(a div b)·b + (a mod b) = a holds for each:

| −8 by 3 | `div` | `mod` |
|---|---|---|
| `round_toward_zero` | −2 | −2 |
| `round_floor` | −3 | 1 |

On fractional grids the quotient is a whole number, and the remainder lies on the
gcd of the two notches. A continuous grid has no remainder.

[`division.cpp`](../../examples/division.cpp) shows exact and integer division
side by side.

## Rounding

A num fits another's grid without rounding when the target's notch divides the
source's: from notch 2 to 1 always, from 1 to 2 not. The types know this, so a
store that may lie between notches names a rounding mode, for one store or for the
type:

```cpp
using coarse = id<"[0..10] 2">;        // 0, 2, 4, …, 10
using finer  = id<"[0..10] 1">;        // 0, 1, 2, …, 10
coarse c{0};
finer  f{3};
// c = f;                              // does not compile: 3 is between notches
c.with(round_toward_zero) = f;         // 2
c.with(round_half_away) = f;           // 4
auto e = exact_cast<coarse>(f);        // an expected: error::rounding_error
```

`(a * a).with(round_toward_zero)` works on a temporary too: it holds the value and
converts to the type it is stored into, so a function can return it.

| Mode | Rounds |
|---|---|
| `round_toward_zero` | toward zero |
| `round_half_away` | to the nearest point; a tie away from zero |
| `round_half_even` | to the nearest point; a tie to the even point, counted from the grid's anchor |
| `round_floor`, `round_ceil` | toward −∞, toward +∞ |

The value is rounded, not the raw, so the modes mean the same on a grid off the
notch's multiples. On `[-10.5..10.5] 1`, 0 itself lies between two points, and
counts as positive: `round_half_away` gives 0.5 and `round_toward_zero` −0.5.
Rounding comes before the range check.

## Bounded continuous grids

A continuous grid carries a **denominator bound** D: every value is n/d with
d ≤ D. The operators compute the bound of the result, so its type knows how large
the fraction can get, and nothing overflows:

| Operation | Denominator bound of the result |
|---|---|
| `x + y`, `x - y`, `x * y` | D(x) · D(y) |
| `x / y` | D(x) · max\|y\| · D(y) |
| `-x`, `abs`, `copysign` | D(x) |
| `fmod(x, y)` | D(x) · D(y) |
| `std::common_type_t` | the larger |

D of a notched grid is its notch's denominator, and D of a point its own.

```cpp
auto q = id<"[0..100]">{50} / id<"[1..7]">{3};       // 50/3, denominators ≤ 7
auto f = q * 7_q / 5_q + 2_q;                        // 76/3, denominators ≤ 35
auto s = q * q - q;                                  // 2350/9, denominators ≤ 343
```

A continuous grid of your own names its bound in angle brackets, or as
`max_denominator{1000}` in a grid value:

```cpp
using thousandths = id<"[0..1] <1000>">;
thousandths t{0.001_q};
auto p = t * t;                          // 0.000001, denominators ≤ 10^6
auto r = exact_cast<thousandths>(p);     // an expected: error::rounding_error
```

- **The limit is 1024 bits** for a numerator and denominator together. An
  operation that could need more does not compile, and its message says what to do:
  store an operand into a coarser type first, or round once with `mul<Out>` or
  `div<Out>`.
- **Rounding** goes to a neighbouring fraction within the bound:
  `id<"[0..1] <1000> round_half_away">{0.1}` holds exactly 1/10, although the
  `double` 0.1 does not.

## The named operations

`div`, `mod` and `divmod` take one last argument, and `mul<Out>` and `div<Out>`
take flags:

| Form | Meaning |
|---|---|
| `div(a, b, round_floor)` | a rounding mode for the quotient |
| `div(a, b, ec)` | an `error&` that receives a zero divisor too |
| `div(a, b, make_policy<round_floor>(ec))` | both |

`divmod(a, b)` returns a `divmod_result` with `Quotient` and `Remainder`, from one
division. They take no hooks: a zero divisor is all that can fail, and it stays in
the result.
