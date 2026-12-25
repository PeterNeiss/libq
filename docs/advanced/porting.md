# Converting older software

What we learned from moving the arithmetic of five C and C++ programs to libq: what to
do in which order, how old idioms translate, and which mistakes cost accuracy or time.
Two of the five had overflows, and one gave wrong results at ordinary inputs, in code
that is tested and in wide use.

| Fork, on its branch `libq` | Converted | Found in the original | Cycles: original, libq |
|---|---|---|---|
| [open-location-code](https://github.com/PeterNeiss/open-location-code/blob/libq/cpp/LIBQ.md) | Plus Codes from coordinates | 13 of 302 test positions in the neighbouring cell | 95, 106 |
| [BME280_SensorAPI](https://github.com/PeterNeiss/BME280_SensorAPI/blob/libq/libq/README.md) | a pressure sensor's compensation | below −47 °C the 32-bit version overflows | 44, 48 |
| [speexdsp](https://github.com/PeterNeiss/speexdsp/blob/libq/libq/README.md) | an audio resampler | loud input overflows its 32-bit sums | 296, 209 |
| [chocolate-doom](https://github.com/PeterNeiss/chocolate-doom/blob/libq/LIBQ.md) | 16.16 fixed point, map geometry | a division by zero | 18, 16 |
| [astronomy](https://github.com/PeterNeiss/astronomy/blob/libq/source/c/libq/README.md) | the Moon's position, in `double` | nothing | 1800, 4800 |

The forks are experiments, and not connected with the original projects.

## The order of work

1. **Take one kernel, and keep its interface.** A function that takes and returns the old
   types, `extern "C"` if need be, can be switched on and off, and compared.
2. **Write the reference before the port.** Exact fractions or 50 digits, in Python: a
   page of code. Compare the *original* with it first. You learn how good it is, and that
   is what the port has to reach.
3. **Say what each number means**: its range, its step, its unit, how it rounds, and what
   happens past an end. The comments and shifts of the old code know most of it.
4. **Port the formula, not the shifts.** The scale is in the types now.
5. **Judge every difference by the reference**, not by the old code. It may be the old
   code that is wrong. Where a program relies on an old quirk, as Doom's recorded demos
   do, write the quirk down in the code.
6. **Test the edges**: both ends, one step past them, 0, the least integer, NaN, infinity.
7. **Then measure**, and read [the traps](#where-the-time-goes) below.

## Old idioms

| In C | What it means | In libq |
|---|---|---|
| `(int64_t)a * b >> 16` | a 16.16 product, rounded down | `mul<Out>(a, b)`, `Out` with `round_floor` |
| `(x + (1 << 14)) >> 15` | to the nearest, a tie up | store `x + half` with `round_floor` |
| `x > MAX ? MAX : x < MIN ? MIN : x` | saturation | `clamp` in the type |
| `(uint16_t)(phase + step)` | a phase that goes around | `[0..1)` with `wrap`, in turns |
| `x - floor(x)` | the same in `double`, inexact far from 0 | the same |
| `(a >> 8) * (b >> 8)` | headroom for a product | nothing: the product's type is wide enough |
| `x * 1e7`, then `(int)` | a decimal onto a step | a store with a rounding mode |
| `int16_t buf[]` of Q15 | samples | [a view](fixed-point.md#buffers-you-already-have), or `from_raw(x, unsafe)` |
| `if (x == 0) return 0;` before a `/` | a divisor of 0 | `div<Out>` returns `std::expected` |

Doom's multiplication, whole:

```cpp
using fixed = id<"[-32768..32768) 1/65536 wrap|round_floor">; // the raw is Doom's fixed_t

std::int32_t FixedMul(std::int32_t a, std::int32_t b)
{
  return mul<fixed>(fixed::from_raw(a, unsafe), fixed::from_raw(b, unsafe)).raw();
}
```

It compiles to the instructions of the C version. `from_raw` with `unsafe` is right here:
every bit pattern is a value of the type.

## Choosing the steps

**As fine as the original, not finer.** More digits feel safe, and cost. Our first Moon
kept 50 binary digits in every number, for a theory that is good to a few arcseconds, and
the products of a pressure sensor took a 128-bit division for a last digit nobody asked
for. Find the largest error of the original against the reference, and choose the
coarsest steps that stay below it.

**Count the bits of the products.** On a range ±R in steps of 2⁻ⁿ a product takes
2·(log₂ R + n) bits and a sign. Up to 64 in all it is one instruction; past that it is
several, and [so is every rounding](native-speed.md#2-an-exact-result-needs-more-bits).

**Powers of two for what is rounded, also the constants.** This is easy to miss. With `t`
on binary steps, `0.10498_q - 5.37899_q * t` lies on steps of 1/(10⁵·2ᵏ), and rounding it
is a division. On fine binary steps of their own the constants cost nothing:

```cpp
using time  = id<"[-50..50] 0x1p-52">;
using epoch = id<"[0..1] 0x1p-48 round_half_away">;
using rate  = id<"[-1400..1400] 0x1p-48 round_half_away">;

time       t{0.25};
const auto turns = epoch{0.10498_q} + rate{-5.37899_q} * t; // a shift rounds it
```

That alone made the Moon a fifth faster.

**Decimal for tables that only add up.** Amplitudes given in 1/10000 are whole numbers of
that step. Their products and sums are exact, and need no rounding until the end. Here
binary steps were slower, and less exact.

**Write constants with `_q`.** `1336.85522467` is a `double`, off in the 17th digit.
Times 20 centuries it was our largest error, three times all others together.
`1336.85522467_q` is the number as written.

## Where the time goes

What made a port slow, and what helped. The first four are about any fixed-point code.

| Trap | Cost | Instead |
|---|---|---|
| a product with 1 to start a loop, free in `double` | 118 of 290 products of the Moon | start with the first factor |
| one wide sum for safety | 4× against 32-bit lanes | sums over parts that are proven to fit, added wide at the end |
| conversions of the result in full precision | 1/8 of the Moon | the precision of the result, in its unit from the start |
| more digits in a constant than the result has | a 512-bit division | 14 digits on a binary step |
| `a[start + i]` with an unsigned `start` | no vectorization, 8× | pass a pointer to the part |
| no `-mfma` | 3× for a sine onto 2⁻⁵² | `-mfma`, or `-march=x86-64-v3` |

The resampler shows the second one. The coefficients of a filter add up to at most 3.1 in
magnitude, too much for a sum of 32 bits on [−2, 2), but those of either half to 1.8:

```cpp
using q15  = id<"[-1..1) 1/32768">;
using half = id<"[-2..2) 0x1p-30 unsafe">; // proven by the coefficients, and tested

half sum_of_half(const q15* a, const q15* b, unsigned len)
{
  half sum{0};
  for (unsigned i = 0; i < len; ++i)
    sum += a[i] * b[i];
  return sum;
}
```

`unsafe` is a claim, so prove it: by a `static_assert` over a constant table, or by a test
over every table the program can make.

**Find the reason before you tune.** Write the kernel once more by hand, in C with the
same steps and the same rounding. If that is as slow, the promise costs the time, and only
other steps help. If it is faster, look for the difference: remove one suspect at a time.

## Mistakes we made

- **A clamp at the edge of the input.** The Moon's time was clamped to ±5000 years. For the
  year 8000 it gave the position in the year 7000, without a word. `clamp` belongs on
  values that saturate in reality, such as an audio sample, not on an argument outside
  the domain: use `try_make`, and report it.
- **`value_or(0)` for "no number".** NaN became the year 2000. The caller has to hear of it.
- **Accuracy measured in one range.** Over ±2000 years the port was as good as the C
  code. Within a century of today the C code was better, since a `double` is finest near 0
  and a grid is the same everywhere. Compare where the program is used.
- **Speed measured on 1000 values.** The processor learns the branches of a short loop by
  heart. Take several thousand, with random signs.

## When it is not worth it

`double` rounds every product to 53 bits, and hardware does it in one step. Code that has no
overflow, no step of its own and no need for the same bits everywhere gains little: the
Moon takes 2.7 times as long as in C. It gains an error that does not grow with time, and
results that no compiler option changes ([Determinism](determinism.md)).

Integer code is the opposite. There the scale, the headroom and the rounding are already
in the program, only not where a compiler can see them.
