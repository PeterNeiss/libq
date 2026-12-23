# Hooks and errors

The details behind [Policies](../guide/policies.md): what a hook is told, the
error codes, how an error is passed on, and the handler that broken
preconditions reach.

## Hooks

`x.on_wrap(f)`, `x.on_clamp(f)` and `x.on_error(f)` return a handle. Its `=`,
`+=`, `-=`, `*=`, `/=` and `%=` store into `x` and call `f` when the store wraps,
clamps or fails. `on_clamp` and `on_wrap` also add their flag to the store.

| Hook | Runs when | Called as |
|---|---|---|
| `on_clamp(f)` | the value was past a limit and is saturated | `f(x, overshoot)` |
| `on_wrap(f)` | the value was out of range and is folded back | `f(x, carry)` |
| `on_error(f)` | a checked store fails, or `/=` or `%=` by zero | `f(x, error, const char* message)` |

- `f` gets `x` by reference and may change it.
- A store takes one hook. A hook you do not use costs nothing.
- The right-hand side of a compound assignment is a num or a quantity, as always.
- A run-time `double` needs a report channel, so it cannot go through `on_clamp`
  or `on_wrap`: a NaN fits no range.

**The carry** is the number of periods the value was folded by, and **the
overshoot** is the value minus the limit it was clamped to. Both are nums whose
grids hold everything the source can produce, so they are exact, and they add
straight into another num. On a fractional grid the period is the span plus one
notch:

```cpp
using ring = id<"[0..64] 1/16 wrap|round_half_away">;
ring p{0};
int  wraps = 0;
p.on_wrap([&](auto&, auto) { ++wraps; }) += 65.5_q;
// p == 1.4375 (65.5 − 1025/16), wraps == 1

id<"[0..100]"> acc{50};
id<"[0..1000]"> big{900};
acc.on_clamp([&](auto&, auto over) { /* over == 850 */ }) += big;   // acc == 100
```

**On quantities** the hook gets the quantity, and the overshoot carries its unit.
`=`, `+=` and `-=` take a quantity in any unit that converts exactly, `*=` and
`/=` a number:

```cpp
id<"[0..60) [s] wrap"> s{50, si::second};
id<"[0..60) [min] wrap"> m{0, si::minute};
s.on_wrap([&](auto&, auto carry) { m += carry * si::minute; }) += 2_q * si::minute;
// s == 50 s (170 s fold to 50 s), m == 2 min
```

Examples: [`clock.cpp`](../../examples/clock.cpp) (a cascade from seconds to
months), [`game_hp.cpp`](../../examples/game_hp.cpp) (`on_clamp` on hit points),
[`torus_map.cpp`](../../examples/torus_map.cpp) (`on_wrap` on pixels).

## Error codes

An error is a `q::error`. The library does not use `std::error_code`, and nothing
throws.

| Code | Means |
|---|---|
| `overflow` | the value does not fit its destination: a num's range, or a native type in `to<T>()` |
| `rounding_error` | the value is between two notches, and the policy does not round |
| `division_by_zero` | the divisor is 0, or a fraction's denominator is (`parse("1/0")`) |
| `domain_error` | the argument is outside the function's domain where the grids cannot rule it out: `log` or `sqrt` of a multivector, two `std::mdspan` whose run-time extents differ |
| `not_finite` | a NaN or an infinity came in from a `double` |
| `invalid_format` | text that is not a number |
| `missing_unit` | a quantity's text without its unit: `"12.5"` for metres |
| `unknown_unit` | text that names no unit visible at the call |
| `incompatible_unit` | a unit that does not convert exactly to the quantity's: another dimension or kind, a factor of π, another absolute origin |

`error{}` (0) means no error, and `error_message(e)` gives a short static text.

## Collecting errors

An `error&` keeps the first error, and a failed store leaves the old value:

```cpp
error ec{};
id<"[0..100]"> y{50};
y.on_error(ec) = 200;                          // ec == error::overflow; y keeps 50

id<"[0..10] 2"> coarse{0};
id<"[0..10] 1"> fine{3};
coarse.on_error(ec, round_toward_zero) = fine; // 2: rounds, and reports only a range error
```

An `error_set` records each code that occurred. It is the channel for a loop over
elements, since a store records into it without a branch
([Writing fast code](../guide/fast-code.md#checks)):

```cpp
error_set errors;
for (std::size_t i = 0; i < n; ++i)
    out[i].on_error(errors) = a[i] + b[i];   // a failed element keeps its value
const bool all_fit{!errors.contains(error::overflow)};
```

## Passing an error on

`T::try_make(e)` takes a `std::expected` and passes its error on, so one fallible
step feeds the next:

```cpp
using result = id<"[-1..1] 1/1'000'000 round_half_away">;
id<"[-1000..1000]"> x{500}, y{100};
id<"[0..1000]">     d{400};
auto r = result::try_make((x - y) / d);   // 1.000000: or the division's error, or the store's
```

A num never stores a `std::expected`: `T x = a / b;`, `x = a / b;` and
`x += a / b;` are deleted. The library never calls `.value()`, which throws; use
`has_value()` and `error()`, or `value_or`.

For a quantity, `Q::try_make(v, u)` takes a number and its unit, and
`value_cast<Q>(q)` another quantity:

```cpp
using metres = id<"[0..1000] [m]">;
const id<"[0..5] [km]"> leg{2, si::kilo(si::metre)};
auto a = metres::try_make(1200, si::metre);   // error::overflow
auto b = value_cast<metres>(leg);             // error::overflow: 2000 m
```

## Flags held as values

Each flag is a constant of its own type. So the same name works in a type,
`id<key{G, round_floor}>`, in a combination, `clamp | round_floor`, and as an
argument. Generic code that has the flags as a template parameter `F` turns them
into an argument with `make_policy<F>()`; `make_policy<F>(ec)` adds an `error&`:

```cpp
id<"[0..100]"> a{7}, b{2};
error ec{};
auto e = div(a, b, make_policy<round_floor>(ec));    // 3, an expected
```

## The error handler

A broken precondition that no channel can take goes to one handler: a cursor
stepped past its end, or a raw read that is off the grid. By default it writes
`libq: <message>` to `stderr` and calls `std::abort()`. Install your own with
`set_error_handler`:

```cpp
[[noreturn]] void on_libq_error(q::error code, const char* what) noexcept;

q::set_error_handler(&on_libq_error);   // returns the previous handler
// get_error_handler() reads it; set_error_handler(nullptr) restores the default
```

- It must not return: log and reset, `longjmp`, terminate, or throw an exception
  of your own. `what` is a static string.
- There is one handler per program, also across shared libraries. It is atomic, so
  a thread may install one while others run.
- In a constant expression, a failed check is a compile error that names it
  ([Reading compiler errors](diagnostics.md#a-store-that-names-no-channel)).

[Freestanding](freestanding.md) shows a handler on bare metal.
