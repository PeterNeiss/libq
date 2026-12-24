# Storage

A num stores one private integer, its **raw**. The raw's type follows from the
grid alone. This page has the rules, grids past 64 bits, and access to the raw.

## Which raw a grid gets

The raw is the smallest native integer that numbers every point of the grid:

| Grid | Raw | Example |
|---|---|---|
| whole numbers, notch 1 | the value itself, where that needs no wider type than an index | `id<"[5..100]">`: `uint8_t`; `id<"[-40..85]">`: `int8_t`; `id<"[-255..255]">`: `int16_t` |
| another notch, with values below 0 | value/notch, signed, where that needs no wider type than an index and 0 is on the lattice | `id<"[-1..1) 1/32768">`: `int16_t`, a Q15; `id<"[-40..60] 0.5">`: `int8_t` |
| anything else | an unsigned index: the value is Lower + raw · Notch | `id<"[0..1) 1/256">` and `id<"[200..300]">`: `uint8_t`; `id<"[-10..100] 0.5">`: `uint8_t`, since value/notch needs 16 bits |
| more than 2⁶⁴ points | a `wide_int` of as many 64-bit limbs as needed | `id<"[0..0x1p100]">`: 2 limbs |
| a single point | nothing: the value is in the type | `5_q`: 0 bytes as a `[[no_unique_address]]` member |
| continuous | a fraction of two 64-bit integers, or of wider ones where the bound needs them | `id<"[-10..10] <1000>">`, exact quotients |

There is no flag for the storage, so two nums on one grid always share their
encoding. For a fixed wire layout, write the value into the field with
`b.to<std::uint16_t>()` and read it back with `B::try_make(field)`
([`storage.cpp`](../../examples/storage.cpp)).

```cpp
struct voice {
    [[no_unique_address]] decltype(440_q * si::hertz) pitch;   // 440 Hz, 0 bytes
    std::uint32_t frames;
};
static_assert(sizeof(voice) == 4);
```

**Off the multiples.** Lower need not be a multiple of the notch. Such a grid
holds bin centres, for example:

```cpp
using centres = id<"[0.5..255.5] 1">;
centres c = 3.5;               // 3 or 4 would not compile
auto    s = c + c;             // 7, an id<"[1..511]">: on the integers
```

## Grids past 64 bits

Limits and notches have **no size limit**, and wide raws behave like any other:
arithmetic, policies, hooks, `sum`, text and hashing are all exact.

```cpp
using huge = id<"[0..0x1p100]">;          // {0, 2¹⁰⁰}: a 101-bit index
using fine = id<"[0..1] 0x1p-80">;        // notch 2⁻⁸⁰: 2⁸⁰ + 1 points
huge h = 1e30;                            // 1000000000000000019884624838656: the double, exactly
auto p = h * h;                           // a grid up to 2²⁰⁰; exact, no expected
```

What counts is the number of points, not the size of the values: a grid from 2¹⁰⁰
to 2¹⁰⁰ + 10 is a `uint8_t`.

Examples: [`wei.cpp`](../../examples/wei.cpp) (money in steps of 10⁻¹⁸ ETH),
[`solar_system.cpp`](../../examples/solar_system.cpp) (nanometres across
±10¹³ m), [`rsa.cpp`](../../examples/rsa.cpp) (RSA-1024 on residues),
[`planck_to_cosmos.cpp`](../../examples/planck_to_cosmos.cpp) (10⁻⁴¹ m to 10²⁷ m,
with fractions past 64 bits).

### Grid numbers

A grid's limits and notch, and `lower_of<T>`, are of type `grid_number`: an exact
rational of any size. The literal `_g` spells one (`0.1_g`, `0x1p70_g`,
`1e-30_g`), and `per<D>` takes one.

Grid numbers exist only while compiling, and so does their arithmetic.
`residue r = N - 1;` works anywhere, since `N - 1` is evaluated by the compiler,
but `N - n` with a run-time `n` does not compile.

### At run time

At run time every value, count and index is a num, exact at any size:

| Spelling | Gives |
|---|---|
| `x.step()` | the step (x − Lower)/Notch, as a `step_t<T>` |
| `T::from_step(i)` | the value Lower + i·Notch: plain where every `i` is a step of `T`, else a `std::expected`; `from_step(i, clamp)` takes flags |
| `step_count_of<T>` | (Upper − Lower)/Notch, as a point |
| `x.numerator()`, `x.denominator()` | the value in lowest terms, as nums |
| `std::numeric_limits<T>::min()`, `max()` | the limits |

```cpp
using huge = id<"[0..0x1p100]">;
huge h      = huge::from_step(step_count_of<huge>);         // 2¹⁰⁰
auto half   = div(h.step(), 2_q, round_floor);              // 2⁹⁹
huge middle = huge::from_step(half);                        // a raw copy
auto steps  = h.step() - middle.step();                     // 2⁹⁹, on [−2¹⁰⁰, 2¹⁰⁰]
```

`cursor<T>` steps through a big grid one notch at a time. `values<T>` is a sized
random-access range up to 2⁶³ points, and a bidirectional one past that.

## Raw access

- **`b.raw()`** reads the raw, as a const reference.
- **`B::from_raw(raw, unsafe)`** builds a num from a raw without a check.
- **Writing through `b.raw()`** compiles only on a type with `unsafe`, because the
  library relies on the raw being a valid point.

A quantity stores its number and nothing else. Read its raw in a unit you name:
`q.numerical_value_in(u).raw()`. A unit conversion keeps the raw.
