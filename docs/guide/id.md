# Spelling a type as text

A num type is written as one string: its interval, its step, a unit if it
measures something, and its policy.

```cpp
using digit    = q::id<"[0..9]">;
using quarters = q::id<"[0..10) 1/4">;              // 0, 1/4, …, 39/4
using heading  = q::id<"[0..360) wrap">;            // 0 … 359, modular
using ratio    = q::id<"[0..1] 1/1000 clamp|round_half_away">;
using speed    = q::id<"[0..300] [km/h] clamp">;    // a quantity
```

A compiler message shows the same text, `q::id<q::key{"[0..10) 1/4"}>`, also
for the type of a result:

```cpp
static_assert(std::is_same_v<decltype(digit{} + digit{}), q::id<"[0..18]">>);
```

## The parts of the text

| Text | Means |
|---|---|
| `[0..9]` | the limits, both included. Without a step, the coarsest one that keeps the integers and both limits: 1 here, 1/2 for `[0..1/2]` |
| `[0..10)`, `(0..10]`, `(0..10)` | an open limit: it moves in by one step, so `[0..10)` is `[0..9]` |
| `[0..10) 1/4` | a step: any positive number that divides the interval |
| `[0..1] <1000>` | a [continuous grid](grids.md#continuous-grids): every fraction in the interval with a denominator of at most 1000 |
| `[3]` | a point: one value, held in the type (`3_q`) |
| `[km/h]` | a unit: the type is a [quantity](#quantities) |
| `clamp`, `wrap`, `round_half_away`, `round_half_even`, `round_floor`, `round_ceil`, `round_toward_zero`, `unsafe` | the [policy](policies.md), joined by `\|`: at most one rounding mode, not both `clamp` and `wrap`. Without a word it is `checked`, the default |

Numbers are written as in a `_q` literal: `-5`, `2/5`, `0.25`, `1e9`, `0x1p-4`,
`1'000`, of any size. Spaces between the parts are free.

A text that spells no grid fails where it stops:

```text
error: static assertion failed: libq: id<"[0..10] 3">: expected a step that divides upper - lower at 8 ("[0..10] " read)
```

## One type, one text

All spellings of one grid and policy are one type. It prints as its
*canonical* text:

- the limits closed, unless an open limit has a smaller denominator: `(0..10)`
  is `[1..9]`, but `[0..10) 1/4` stays, since closed it is `[0..39/4] 1/4`;
- the step, unless the limits imply it;
- the flags in a fixed order: `clamp` or `wrap`, the rounding mode, `unsafe`;
- a number past 64 bits in hexadecimal: `0x1p70`.

```cpp
static_assert(std::is_same_v<q::id<"(0..10)">, q::id<"[1..9]">>);
static_assert(std::is_same_v<q::id<"[0..360) wrap">, q::id<"[0..359] wrap">>);
```

A text has room for 2048 characters. A grid that needs more, with limits of
thousands of digits, does not compile and says so.

## A value with its type

A string `_q` literal can hold a number and then the text of its type:

```cpp
constexpr auto n{"42 [1..100)"_q};                    // 42, of type id<"[1..99]">
constexpr auto c{"200 [0..99] clamp"_q};              // 99: stored as the type stores it
constexpr auto r{"0.3 [0..1] 1/4 round_half_away"_q}; // 1/4
constexpr auto v{"42 [1..100) [km/h]"_q};             // 42 km/h, of type id<"[1..99] [km/h]">
constexpr auto p{"42 [km/h]"_q};                      // the point 42 km/h, id<"[42] [km/h]">
```

The value is stored while compiling, under the type's policy, so
`"200 [0..99]"_q` does not compile. Without a type, `"42"_q` is the point `42_q`.

## Quantities

A unit in brackets, after the step, makes the type a quantity. It is written
with symbols and powers: `km/h`, `kg*m^2/s^2`, `µs`, `[1/381 ft]` for a scaled
unit. The canonical text is ASCII (`us`, not `µs`).

```cpp
using metres = q::id<"[1..9] [m]">;
static_assert(std::is_same_v<decltype(metres{} + metres{}), q::id<"[2..18] [m]">>);
static_assert(std::is_same_v<decltype(q::id<"[0..1] [km]">{} + metres{}), q::id<"[1..1009] [m]">>);
```

After the unit, in braces, comes the [kind](units.md#kinds), when it is not the
unit's own:

| Text | Kind | C++ spelling |
|---|---|---|
| `[m]` | the unit's own kind, any length | `si::metre` |
| `[m]{height}` | height | `isq::height[si::metre]` |
| `[m*s]{any duration*length}` | any length times any duration | a quantity in m times one in s |
| `[m^2]{height*width}` | a height times a width | a quantity in `isq::height[si::metre]` times one in `isq::width[si::metre]` |
| `[J]{none}` | no kind | |

A product remembers the kinds it is made of, so that they come back when the
units cancel.

A [point](units.md#temperatures-and-other-points), such as a temperature, names
its origin after `@`, with `@0` for the implicit zero of the dimension. Without
`@`, the type is a difference:

```cpp
using celsius = q::id<"[-40..125] 1/10 [deg_C] @ice_point">;
using rise    = q::id<"[-165..165] 1/10 [deg_C]">;              // a difference of temperatures
constexpr auto t{"21.5 [-40..125] 1/10 [deg_C] @ice_point"_q};  // 21.5 ℃
```

### Which unit a symbol names

A symbol is looked up in the catalog first, and then among the units of your
own in `namespace q::units` (or a namespace in it), where the text is first
read. A unit declared anywhere else is not found.

- **Prefixes.** The catalog names the common prefixed units (`km`, `ms`, `us`,
  `kHz`, `MW`, `mA`, `kPa`, `keV`, …). No prefix is read into another symbol:
  `rd` is no ronto-day. Declare a prefixed unit of your own as a unit.
- **ASCII.** A unit is read by its ASCII symbol, and by its plain one where that
  is not ASCII (`µs`, `Ω`, `℃`). Some constants have an ASCII symbol that keeps a
  common letter free: the speed of light is `c_0`, Boltzmann's constant `k_B`,
  Planck's `h_P`, Faraday's `F_Faraday`.
- **Your own symbols must be new.** A unit whose symbol the catalog reads does
  not compile. Two of your own units with one symbol and different definitions
  leave that symbol unread. One symbol for different units in two files makes
  the program ill-formed, and no compiler has to say so.

```cpp
namespace q::units
{
  inline constexpr auto fathom     = unit<"ftm", 1.8288_q * si::metre>;
  inline constexpr auto kilofathom = si::kilo(fathom);   // [kftm]
}
```

## A text read at run time

An `id` needs its text while the program compiles. For a text from a config file or a
protocol, `<q/dynid.hpp>` has `dynid`, which behaves as the id of that text:

```cpp
auto x = q::dynid::try_make(text, 42.5);   // std::expected<dynid, error>; text: "[0..100] 1/4 clamp"
```

It has units too, and costs more than an id:
[Types read at run time](../advanced/dynid.md).

## Generic code

Every num, quantity and point is an `id<K>` for a `key K`, so a function
deduces the key, or takes a concept:

```cpp
template <q::key K>
auto square(q::id<K> x) { return x * x; }

template <q::quantity_like Q>
auto twice(const Q& q) { return q + q; }   // Q::reference, Q::rep
```

| Name | Is or gives |
|---|---|
| `num_like`, `quantity_like`, `point_like`, `multivector_like` | the concepts |
| `grid_of<T>`, `policy_of<T>` | the grid and the policy, as values |
| `has_flag(policy_of<T>, clamp)` | whether a policy has a flag; for `checked`, whether it lacks `unsafe` |
| `Q::reference`, `Q::rep` | a quantity's unit and kind, and its number type; a point has `P::origin` too |

[Grids](grids.md#asking-a-type-about-its-grid) has the queries for limits and
steps.

## Types computed from values

Inside a template, name the parts as values:

| Key | Names |
|---|---|
| `key{grid, policy}` | a num: `id<key{grid{0, N - 1}}>`, `id<key{G, clamp}>` |
| `quantity_key<R, Rep>` | a quantity with the unit (or kind and unit) R and the number type Rep |
| `point_key<R, O, Rep>` | a point of such a quantity, counted from the origin O |

```cpp
template <auto N>
using counter = q::id<q::key{q::grid{0, N}, q::clamp}>;
template <class Rep>
using metres_in = q::id<q::quantity_key<q::si::metre, Rep>>;
static_assert(std::is_same_v<counter<9>, q::id<"[0..9] clamp">>);
```

A function cannot deduce the parts from such a type: `f(id<key{G}>)` deduces
nothing. Write `f(id<K>)` and read `grid_of<id<K>>`.
