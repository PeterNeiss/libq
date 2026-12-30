# Reading compiler errors

How to read the types in a message, the named messages for a store or a unit that
does not fit, how to probe an operation without an error, and values in gdb.

## Decoding a type

A type prints as the [text that spells it](../guide/id.md), and each has one text,
however it was written:

```text
q::id<q::key{"[3]"}>                                    the point 3_q
q::id<q::key{"[0..10) 1/4"}>                            0, 1/4, …, 39/4
q::id<q::key{"[0..359] wrap"}>
q::id<q::key{"[0..100] [km/h]"}>                        a quantity
q::id<q::key{"[0..100] [m]{height}"}>                   exactly the kind height
q::id<q::key{"[1..81] [m*s]{any duration*length}"}>     a product of a duration and a length
q::id<q::key{"[-40..125] [deg_C] @ice_point"}>          a point
```

[The parts of the text](../guide/id.md#the-parts-of-the-text) and
[quantities](../guide/id.md#quantities) explain them. A message can also show:

| Text | Means |
|---|---|
| `[3..3]` | a grid of step 1 with one value; `[3]` is a point |
| `0x1p70` | a number past 64 bits, in hexadecimal |
| `[[1/381*ft]]` | a scaled unit; `[1]` is the unit one |
| `{none}`, `{any}` | no kind; any kind of the dimension |
| `cursor` | the number of a `cursor<T, Step>` |
| `bits_N` | policy bits no flag names: a type the library rejects |

**A reference as a structure.** Where a unit or a reference itself is a template
argument, it prints as the structure behind it. A height in metres:

```text
q::reference{(& q::units::isq::height_def),
             q::unit_value{q::detail::unit_atom [6]{q::detail::unit_atom{(& q::units::si::metre_def), 0, 1}},
                           q::magnitude{q::grid_number{1, 1, 0}, 0}},
             false, q::recipe{q::detail::kind_factor [6](), 0}}
```

| Part | Means |
|---|---|
| `(& q::units::isq::height_def)` | the kind, by its definition; `(& q::kind_def::none)` for none |
| `q::unit_value{…unit_atom{(& …metre_def), 0, 1}…}` | the unit's factors: a named unit, its prefix as a power of 10 (3 is kilo), its exponent |
| `q::magnitude{q::grid_number{1, 1, 0}, 0}` | an extra factor, and a power of π |
| `false` | `true` for the unit's own kind, any of it |
| `q::recipe{…}` | the kinds a product is made of |

A unit of your own shows its whole definition here, unless you declare it as a
[named definition](units-model.md#named-definitions).

## The common surprise: it is the interval, not the notch

```cpp
auto square(id<"[0..9]"> x) { return x * x; }
square(42_q);                              // 42_q is the point [42]: rejected
```

`id<"[0..9]">` holds 0 … 9, so 42 does not fit, though both are integers.
The fix is in *your* signature: give it a wide enough grid, or make it
generic:

```cpp
template <key K>
auto square(id<K> x) { return x * x; }
```

## Named reasons for a store

An impossible store is a deleted overload whose message names the reason:

```text
error: use of deleted function '…': libq: the source's interval lies entirely
       outside this grid's, and the policy has no clamp or wrap - widen the grid, …
```

The reasons are *interval lies entirely outside* (no value can fit) and
*incompatible notches* (a value may lie between two notches: allow rounding with
`with(round_toward_zero)` or a rounding policy). To see both grids' numbers, ask:

```cpp
static_assert(q::explain_assignable<Dst, decltype(src)>);
```

```text
error: static assertion failed: num_assignable: incompatible notches — use `x.with(round_toward_zero)`
       or a rounding policy to allow rounding (lhs notch 1, rhs notch 1/2)
```

## A store that names no channel

A store that some values of the source fit and some may not [names what
happens](../guide/policies.md#a-store-the-grids-cannot-prove), or does not compile:

```text
error: use of deleted function '…': libq: the source's values may fall outside
       this grid, or off its notch, at run time - store with clamp, wrap or a
       rounding mode (x.with(clamp) = v, T{v, clamp}), report with
       T::try_make(v), x.on_error(ec) = v or x.on_error(f) = v, or opt out with unsafe
```

For a plain number (an `int`, a `double`), the constructor is `consteval`. A
constant is checked while compiling, and a run-time value gives the compiler's own
message:

```text
error: call to consteval function 'x.q::id<q::key{"[0..9]"}>::id<int>(n)' is not a constant expression
error: 'n' is not a constant expression
```

Read it as "this run-time number needs a channel": `T::try_make(n)`,
`T{n, clamp}`, `x.on_error(ec) = n`. `emplace_back(5)` constructs at run time and
fails the same way; write `emplace_back(5_q)`. A constant that does not fit says so:

```text
error: uncaught exception of type 'q::detail::error_exception'; 'what()': 'libq: a checked
       store in a constant expression is outside the grid's interval - widen the interval, …'
```

With exceptions off, the same text is the template argument of `constexpr_error`.

## Named reasons for a unit mismatch

Each units mistake is a deleted overload whose message says what to write
instead (`= delete("…")`):

| Code | Message |
|---|---|
| `1_q * si::metre + 1_q * si::second` | `units: adding or comparing quantities of different dimensions` |
| `42 * si::metre` | `units: a raw number has no grid - write 42_q * unit, or Q{42, unit} into a quantity type Q` |
| `id<"[0..100] [m]">{42}` | `units: a number alone has no unit - write Q{42, si::metre}, or 42_q * si::metre` |
| `id<"[0..100] [m]">::try_make(a + b)`, both lengths | `units: try_make takes a number and its unit - store a quantity with value_cast<Q>(q) or value_cast<Q>(q, clamp)` |
| `q.numerical_value()` | `units: a number alone has no unit - read q.numerical_value_in(si::metre)` |
| `q * 2` | `units: a raw number has no grid - scale by 2_q, not 2` |
| `length.in(si::second)` | `units: in() - the unit has another dimension` |
| `degrees.in(si::radian)` | `units: this conversion multiplies by a power of pi, which has no exact grid - round it with value_cast<unit, Rep>(q) from <q/units/math.hpp>, Rep declared with a rounding mode` |
| `id<"[0..7]"> x = angle;` | `units: an angle (a distinct kind) or a pi-scaled ratio is no plain number - read numerical_value_in(si::radian), or value_cast it first` |
| `math::sin(degrees)` (the deduced form) | `units: sin and cos of an angle with a factor of pi (°, a turn) - name the result's notch: sin<per<K>>(q)` |

Kinds that never mix, such as Hz and Bq, give messages of the same form.

## Probing operations: honest `requires`

An operation without a result is a deleted overload, for nums and quantities, so a
`requires` probe or `std::is_convertible` answers truthfully, and nums work in
`std::variant` and `std::optional`. One exception: `std::is_constructible_v<T, int>`
is `true`, since a constant can be stored.

```cpp
template <class A, class B>
constexpr bool can_divide = requires(A a, B b) { a / b; };
static_assert(!can_divide<id<"[0..9]">, id<"[0]">>);            // the point 0

template <class A, class B>
constexpr bool can_add = requires(A a, B b) { a + b; };
static_assert(!can_add<decltype(1_q * si::metre), decltype(1_q * si::second)>);
```

## Values in gdb

gdb prints a num as its raw member, and nothing says 20 ℃. Load the library's
printers in a session, or in `~/.gdbinit` for all of them. An installed library has
the file in `share/libq/gdb/`:

```text
(gdb) source /path/to/libq/tools/gdb/libq_printers.py
(gdb) info locals
items = std::vector of length 2, capacity 2 = {19.99 USD, 4.50 USD}
room = 20.0 deg_C @ice_point
third = -2/3
```

A number has the digits `to_string` gives it, a unit the spelling of its type, also
inside the standard containers. A variable that is not initialized yet shows as
`<no value of [0..100]: raw 65535>`, and `print /r x` shows the members.
