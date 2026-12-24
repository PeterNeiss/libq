# Grids

A num's type is a **grid**: the values from a lower limit to an upper
limit in steps of a *notch*. This page shows how to write grids and their
values, and the ready-made formats.

```cpp
using integers   = id<"[0..100]">;                      // 0, 1, …, 100
using q14        = id<"[-1..1] 1/16384">;               // −1 … 1 in steps of 1/16384
using halves     = id<"[-40..60] 0.5">;                 // −40 … 60 in steps of 0.5
using hundredths = id<"[0..1'000'000] 1/100">;          // 0 … 1 000 000 in steps of 1/100
```

A grid holds numbers. When they measure something, give them a unit:
`id<"[-40..60] 0.5 [m]">` is a length on that grid, and money to the cent
is `id<"[0..1'000'000] 1/100 [USD]">` with a currency of your own
([Units](units.md)).

## Writing a grid

A grid is written as text, `id<"[0..100] 1/4">`, or as a value,
`id<key{grid{{0, 100}, per<4>}}>`, where the numbers come from a computation.
[Spelling a type as text](id.md) has the grammar.

- **The notch divides Upper − Lower.** A grid that breaks this rule does not
  compile, and the message gives both numbers.
- **Without a notch,** the grid takes the coarsest step 1/k that keeps every
  integer and both limits: 1 for `[0..100]`, 1/2 for `[0.5..10]`, 1/80 for
  `[0.3..0.8125]`.
- **Both limits belong to the grid:** `[0..100]` holds 0 and 100. For a range
  you think of as half-open, write a parenthesis. The open limit moves in by one
  notch.
- **Lower need not be a multiple of the notch:** `[0.5..10.5] 1` holds 0.5, 1.5,
  …, 10.5.

```cpp
using index      = id<"[0..360)">;                                  // id<"[0..359]">
using sixteenths = id<"[0..64) 1/16">;                              // id<"[0..63.9375] 1/16">
using inner      = id<"(0..10)">;                                   // id<"[1..9]">
using heading    = id<"[0..360) [deg]">;                            // an angle: [0°, 359°]
```

`T x;` and `T{}` hold 0, or Lower on a grid without 0: `id<"[5..10]"> x;` holds 5.

## Writing numbers

Every constant in an expression, and every number in a grid, is exact:

| Spelling | Means |
|---|---|
| `5_q`, `0.1_q`, `"2/3"_q` | the integer 5, the exact decimal 1/10, the ratio 2/3 |
| `std::cw<V>` | a value the code computes while compiling, such as a template's `N` |
| `42`, `0.5`, `0x1p-4` | in a grid value: an integer, or a floating-point literal that is exact in binary |
| `per<D>`, `0.1_g` | in a grid value: the step 1/D, the exact decimal 1/10 |

- `5_q` is a **point**, a num of one value. It holds the value in its type and
  takes no storage: `x + 1_q`, `x * 0.75_q`.
- `0.1` is not 1/10 in binary, so a constant that needs 1/10 says `0.1_q`. A
  `double` read at run time is rounded onto the grid where the policy allows
  it: `id<"[0..1] 1/10 round_half_away">{0.1}` holds exactly 1/10.
- `std::cw<V>`, the standard `std::constant_wrapper`, works in the operators, the
  comparisons and the stores: `x * std::cw<N>`, `T{std::cw<N>}`. Pass a function
  such as `max` or `mod` a num. Two wrappers combine by the standard's rules:
  `std::cw<1> / std::cw<3>` is `std::cw<0>`.
- `using namespace q::literals;` brings only `_q` and `_g`.

## Continuous grids

A *continuous* grid has no notch. It holds every fraction in its interval whose
denominator stays within a bound, written `<1000>`:

```cpp
using thousandths = id<"[0..1] <1000>">;
thousandths t{"1/3"_q};                   // exactly 1/3
```

You rarely write one yourself: they come from exact division, where `a / b` has a
[bound that holds every
quotient](../advanced/exact-arithmetic.md#bounded-continuous-grids).

## Predefined formats

`<q/id/formats.hpp>` names grids that fill a native width, in `q::formats`:

| Types | Range, notch | Stored as | Policy |
|---|---|---|---|
| `uint8`, `uint16`, `uint32`, `uint64` | [0, 2ᴺ − 1], 1 | `uintN_t` | checked |
| `int8`, `int16`, `int32`, `int64` | [−2ᴺ⁻¹, 2ᴺ⁻¹ − 1], 1 | `intN_t` | checked |
| `unorm8`, `unorm16`, `unorm32` | [0, 1], 1/(2ᴺ − 1) | `uintN_t` | `round_half_away` |
| `uq4_4`, `uq8_8`, `uq16_16` | [0, 2ᴹ − 2⁻ᴹ], 2⁻ᴹ: every bit pattern | `uint8_t`, `uint16_t`, `uint32_t` | `round_half_away` |
| `clamp_counter<Max>` | `id<key{grid{0, Max}, clamp}>`: `++` stops at Max | the smallest that fits | `clamp` |
| `wrap_counter<Max>` | `id<key{grid{0, Max}, wrap}>`: `++` wraps Max → 0 | the smallest that fits | `wrap` |

```cpp
using namespace q::formats;

uq8_8 gain{1.5};              // stored as 384
wrap_counter<255> counter{255};
++counter;                   // 0
```

## How a grid is stored

A num stores one integer, its *raw*, and nothing else. The grid picks the
smallest native integer that numbers every point: `id<"[0..100]">` is a
`uint8_t`, `id<"[-40..85]">` an `int8_t`, and `id<"[-1..1) 1/32768">` an
`int16_t` with the bits of a Q15. [Storage](../advanced/storage.md) has
the rules, and [Writing fast code](fast-code.md#choosing-a-grid) says which grids
are fast.

A grid has no size limit: `id<"[0..0x1p100]">` and a notch of 10⁻⁴¹ are fine
([grids past 64 bits](../advanced/storage.md#grids-past-64-bits)).

## Asking a type about its grid

| Spelling | Gives |
|---|---|
| `grid_of<T>` | the grid, as a value |
| `lower_of<T>`, `upper_of<T>`, `notch_of<T>` | its numbers, to spell other grids with: `id<key{grid{lower_of<T>, 2 * upper_of<T>}}>`. Of a quantity type they carry the unit |
| `interval_of<T>` | the interval; `includes(a, b)`, `excludes` and `overlaps` compare two |
| `policy_of<T>` | the policy |
| `std::numeric_limits<T>::min()`, `max()` | the limits, as values of `T` |
| `step_count_of<T>` | the number of notches from Lower to Upper, as a point |
| `x.step()`, `T::from_step(i)` | a value's count of notches above Lower, a num of type `step_t<T>`, and back |

The numbers of a grid, of type `grid_number`, exist only while compiling: `N - 1`
with a constant `N` is computed there, wherever it appears. At run time every
count and index is a num.
