# Types read at run time: dynid

An `id<"[0..100] 1/4 clamp">` fixes its type while the program compiles. A `dynid` takes the same text when the
program runs, from a config file or a protocol, and then behaves as that id does: the same values, the same
rounding, the same errors, and results of the same types.

```cpp
#include <q/dynid.hpp>          // no other header includes it

dynid x{"[0..100] 1/4 clamp"};  // 0, as a default id<"[0..100] 1/4 clamp">
(void)x.store(250);             // 100: the type clamps
x.type_text();                  // "[0..100] 1/4 clamp"
```

A grid that you know while compiling is better written as an `id`: the compiler checks it, most operations cannot fail,
and they are many times faster.

## Making one

```cpp
auto a = dynid::try_make(text);               // std::expected<dynid, error>: 0, or the lower limit where 0 is no value
auto b = dynid::try_make(text, 42.5);         // with a value, stored under the type's policy
auto c = dynid::try_make(text, 250, clamp);   // … or under the call's flags
auto d = dynid::parse(text, "42.5");          // the value from a text too, exactly
dynid e{id<"[0..100]">{7}};                   // a num, a quantity or a point, with its type
```

The constructor `dynid{text}` is for a text that the program itself holds. One that spells no type is a broken
precondition and goes to the [error handler](hooks-and-errors.md). For a text from outside use `try_make`, which gives
`error::invalid_format`, or `error::unknown_unit` for a unit, kind or origin that no visible declaration names.
`id_text_error(text)` says where the text goes wrong and what was expected there.

## Units

A text names a unit, a kind and a point's origin as an [id's text](../guide/units.md) does, and the dynid is then a
quantity or a point:

```cpp
#include <q/units.hpp>                                   // the catalog, as for ids

dynid v{"[0..300] 1/10 [km/h]"};
(void)v.store(10, si::metre / si::second);               // 36.0 km/h: a builtin number says its unit
(void)v.store(id<"[0..100] [m/s]">{10, si::metre / si::second}); // the same
auto t = dynid::parse("[0..400] 1/100 [K] @absolute_zero", "20 ℃");  // 293.15 K
v.to<double>(si::metre / si::second);                    // 10
auto s = v * dynid{"[0..24] 1/60 [h]"};                  // in km
```

- A text can name the units visible at the call: the catalog's when `<q/units.hpp>` is included, and your own.
- What does not compile for ids is `error::incompatible_unit`: metres plus seconds, a point plus a point, a plain number
  stored into a speed. Such values are unordered when compared: neither `<`, `==` nor `>`.
- Basis vectors have no text here (`error::unknown_unit`).

[`sensor_log.cpp`](../../examples/sensor_log.cpp) reads its sensors' types from a config text.

## Assignment takes the type, a store keeps it

| Statement | x's type | A value that does not fit |
|---|---|---|
| `x = y` | becomes y's | always fits |
| `x.store(v)`, `x.store(v, clamp)` | stays | is clamped, wrapped or rounded as the policy says, or reported |
| `x.with(round_floor) = v`, `x.with(clamp) += v` | stays | the same, under other flags for this store |
| `x.on_error(ec) = v`, `x.on_error(ec, clamp) += v` | stays | `ec` takes the first error, an `error_set` each one |
| `x += v`, and `-=`, `*=`, `/=`, `%=` | stays | the exact result, then stored |

`v` is a builtin number, a num, a quantity, a point, another dynid or an expected of one; a compound operator takes no
builtin number. A builtin number of a unit is `x.store(v, u)`. All but
`x = y` and `on_error` return a `std::expected<void, error>` that has to be looked at. A store that fails leaves x as it
was.

## Arithmetic

`+ - * / %` compute exactly, and the result has the type that the ids' result has. As a type may be anything, each
operator returns a `std::expected<dynid, error>`. The operators take such results too, so a chain is checked once, at
its end:

```cpp
auto s = *a * 2_q + *b;                  // std::expected<dynid, error>
if (!s)
  return s.error();                      // the first error of the chain
```

An operator reports `division_by_zero`, `domain_error` for `%` on a continuous grid, and `overflow` for a grid that no
id can have (a fraction past 2^4096). A plain `x + 1` does not compile, `x + 1_q` does: the number needs a grid.

Comparisons are exact, with another dynid, a num, a quantity, a point or an integer.

## Out again

```cpp
x.to<double>();                 // the nearest double, in a std::expected: a quantity needs its unit
v.to<double>(si::metre / si::second);
x.to<int>(round_floor);         // std::expected<int, error>
x.to<id<"[0..100] 1/4">>();     // std::expected<id<…>, error>, also of a quantity or a point
to_string(x);                   // as the id prints; also << and std::format
```

## What it costs

A dynid is 8 bytes. An operation on two types is planned the first time a thread meets it; later ones find the
integer factors in a table. In cycles, on types seen before, with separate operands (Raptor Cove, `-O2`):

| Operation | Cycles | |
|---|---|---|
| `a + b`, `a - b`, `a * b` | 14 to 17 | |
| `a / b` | 107 | a fraction in lowest terms |
| `a < b`, `x.to<double>()` | 16 | |
| `x.store(int)`, `x.store(y)` | 15 to 17 | 30 where it rounds by a division |
| `x.store(double)` | 32 | without FMA up to 67 for a notch that is no power of 2 |
| `x += y` | 28 | 60 where it rounds; both as a chain through one x |
| `dynid{text}` | a few, for one of the thread's last texts | else 0.25 µs, and 0.7 µs for a type that is new |

Units cost nothing more: the factor between two of them is part of the plan. Including `<q/dynid.hpp>` and using it
once adds about 2 seconds to the compilation of a file.

Math functions, `on_clamp` and `on_wrap` hooks and constant evaluation need an id.

### LIBQ_DYNID_TYPE_BITS

The 8 bytes hold a number for the type and the value. `LIBQ_DYNID_TYPE_BITS`, 10 by default, sets how many bits number
the type; define it before the include or on the command line, from 4 to 20.

- The first 2^10 = 1024 types of a run have a number that fits, and 53 bits are left for a value, counted in notches.
- **Further types, and larger values, are allocated.** Nothing fails and no result changes; a new value then costs an
  allocation, about 20 ns.
- What counts as a type: every text that spells another grid or policy, and every type of a result of `+ - * / %`.
  Thirty types added in all pairs can use up 10 bits. Stores, compound operators and comparisons make no type, but a
  unit given to `store` or `to` counts as one.
- Every source file of a program has to use the same number. It is part of dynid's name for the linker, so files that
  pass a dynid to each other with different numbers do not link.

**Types stay until the program ends.** A program that reads unlimited different type texts from outside grows with each
new one; check such texts against a list of your own first.
