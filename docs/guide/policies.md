# Policies

A type's **policy** says what happens when a value does not fit its grid,
because it is out of range or between two notches. It is the last part of the
type's text:

```cpp
id<"[0..100] clamp">             b{150};     // 100: saturates
id<"[0..359] wrap">              c{370};     // 10: wraps around
id<"[0..10] 2 round_half_away">  d{3.2};     // 4: rounds to the nearest notch
id<"[0..100]">                   a{50};      // 50: a constant, checked while compiling
// id<"[0..100]">                e{150};     // ❌ does not compile: 150 is outside
```

Only a **store** can fail to fit: construction, `=`, `+=` and the other compound
assignments, and casts. [Arithmetic](arithmetic.md) itself never goes out of
range, because its result type is wide enough. Nothing throws.

## The flags

| Flag | When a value does not fit |
|---|---|
| (none) | the default, also spelled `checked`: the store must be proven, or name what happens ([below](#a-store-the-grids-cannot-prove)) |
| `clamp` | out of range: store the nearer limit |
| `wrap` | out of range: fold it back by the period, Upper − Lower + Notch |
| `round_half_away` | between notches: the nearest notch, a tie away from zero |
| `round_half_even` | between notches: the nearest notch, a tie to the even one |
| `round_floor`, `round_ceil` | between notches: toward −∞, toward +∞ |
| `round_toward_zero` | between notches: toward zero |
| `unsafe` | no checks at all: out of range is undefined behaviour, and a value between notches truncates |

Combine a range flag and a rounding mode with `|`. The type
`id<"[0..100] clamp|round_half_away">` takes any number, which suits a boundary
such as an actuator command.

- Every policy without `unsafe` still checks what it does not handle:
  `id<"[0..100] clamp">` does not round, so the constant 3.5 does not compile.
- A policy has at most one rounding mode, and not both `clamp` and `wrap`.
- Rounding comes before the range check: 9.5 into `id<"[0..9] round_floor">`
  stores 9. The compiler counts on it, so a num on `[0..9.5] 1/2` stores there
  without a check.

## One store under other flags

A flag as an argument applies to that store only:

```cpp
using bounded = id<"[0..100]">;
bounded p{150, clamp};             // 100: a new value under clamp
bounded q{3.7, round_half_away};   // 4

bounded x{50};
x.with(clamp) = 150;               // 100: one assignment under clamp
x.with(wrap)  = 103;               // 2
```

It replaces the type's own flag of the same kind: a rounding mode replaces the
type's rounding mode, `clamp` or `wrap` its range handling.

## A store the grids cannot prove

A store is **proven** when every value of the source fits the target: an
`id<"[0..50]">` into an `id<"[0..100]">`, an `int8_t` into
`id<"[-128..127]">`. A constant is checked while compiling. Every other store
names what happens, or does not compile:

```cpp
using bounded   = id<"[0..100]">;
int        n    = 150;                          // read at run time
const auto step = 1_q;
bounded x{50};                                  // a constant
auto    y = bounded::try_make(n);               // a std::expected<bounded, error>, here error::overflow
bounded z{n, clamp};                            // 100: or wrap, or a rounding mode
error ec{};
x.on_error(ec) += step;                         // 51: an error& takes the error
x.on_error([](auto& s, error, auto) { s = 0_q; }) += step;   // 52: a function may store an alternative value
x = bounded::try_make(n).value_or(bounded{0});  // 0: the same, with an expected
bounded u{n, unsafe};                           // the fit is your precondition
// x += step;                                   // ❌ does not compile: x + step may pass 100
```

| Channel | A failed store |
|---|---|
| `T::try_make(v)` | returns the error in a `std::expected<T, error>` |
| `x.on_error(ec) = v` | writes the first error to the `error&`, and `x` keeps its value |
| `x.on_error(errors) = v` | adds the error to an `error_set`: for loops over elements |
| `x.on_error(f) = v` | calls `f(x, error, message)`, which may store an alternative value |

Each takes flags too: `T::try_make(v, clamp)`, `x.on_error(ec, round_floor) = v`.

- **A num on a finer notch**, such as an `id<"[0..100] 1/2">` into `bounded`,
  needs a rounding mode, `bounded{h, round_floor}`, or a channel:
  `bounded::try_make(h)` stores 4 and reports 4.5 as `rounding_error`.
- **A store that can never succeed** does not compile, with a channel either:
  `bounded::try_make(2.5_q)`, a num on [200, 300], one on 0.5, 1.5, 2.5, …
- **A loop that accumulates** names its channel once: `acc.on_error(ec) += x`
  with one `error` read after the loop, or an accumulator type with `clamp`.
  To add up a range, [`sum<T>(range)`](arithmetic.md#sums-of-many-values) checks
  only the total and is faster.
- **A run-time `double`** needs a report channel or `unsafe`, also under
  `clamp`: a NaN fits no range.

## Hooks

A hook runs your code when a store clamps or wraps, and tells it by how much.
On a clock's seconds and minutes:

```cpp
id<"[0..59] [s] wrap">    seconds{0, si::second};
id<"[0..59] [min] clamp"> minutes{0, si::minute};
seconds.on_wrap([&](auto&, auto carry) { minutes += carry * si::minute; }) = 125_q * si::second;
// seconds == 5 s, minutes == 2 min
```

| Hook | Runs when | Called as |
|---|---|---|
| `x.on_clamp(f)` | a value is saturated | `f(x, overshoot)`: how far it was past the limit, in the value's unit |
| `x.on_wrap(f)` | a value is folded back | `f(x, carry)`: the number of periods |

[`clock.cpp`](../../examples/clock.cpp) builds a cascade from seconds to months
this way, and [Hooks and errors](../advanced/hooks-and-errors.md) has the
details.

## Which channel reports a failure

| Operation | A failure goes to |
|---|---|
| a store: construction, `=`, `+=`, …, `++` | the channel it names; with none, a store the grids cannot prove does not compile |
| `try_make`, `parse`, `to<T>()` where it can fail | the returned `std::expected` |
| `/` and `%` by a grid that holds 0 | the returned `std::expected` |
| a named output that can miss: `mul<Out>`, `div<Out>`, `sum<T>`, `exact_cast<T>`, `value_cast`, `from_step`, `math::f<Out>(x)`, the mdspan algorithms | the returned `std::expected` |
| a precondition: a cursor past its end, a raw read off the grid | the [error handler](../advanced/hooks-and-errors.md#the-error-handler), which prints and aborts by default |

The error codes are `overflow` (does not fit), `rounding_error` (between
notches), `division_by_zero`, `domain_error`, `not_finite` (a NaN or ∞) and
`invalid_format` (text); [all of them](../advanced/hooks-and-errors.md#error-codes).

A num never stores a `std::expected`. Check it and store `*e`, or pass it to
`T::try_make(e)`, which passes the error on.

## Policies of results

A result keeps the policy its operands share; a constant such as `2_q` does not
count. The policy acts only when the result is stored, since arithmetic is
exact: with `id<"[0..10] round_floor"> a{7}`, `a / 2_q` is 3.5, and storing it
into `a`'s type gives 3.
