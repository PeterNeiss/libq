# Arithmetic

Every operation computes its **result type** at compile time, wide enough for
every value it can produce. So arithmetic never goes out of range; only a
store into a narrower type can fail, and there the type's
[policy](policies.md) decides.

```cpp
using small = id<"[0..255]">;
small a{100}, b{200};

auto s = a + b;   // id<"[0..510]">: 300
auto d = a - b;   // id<"[-255..255]">: -100
auto p = a * b;   // id<"[0..65025]">: 20000
auto q = a / b;   // std::expected (b's grid holds 0): exactly 1/2
```

## Scalars need a grid

A plain `int` or `double` says nothing about its range, so `a + 1` and
`a * 2.5` do not compile. Give the constant a grid:

```cpp
auto c = a + 1_q;     // a one-point num: the sum widens by 1
auto d = a * 2.5_q;   // the exact factor 5/2
// auto e = a + 1;         // does not compile; the message says what to write
```

A run-time value gets its range from a type, `a + small{n}`. A comparison
needs no grid: [`a == 5`](conversions.md#comparing) is exact.

Multiplying by a constant scales by an exact fraction, and a store rounds the
result where the type allows it. Here money is a quantity in a currency of
[your own](units.md#units-of-your-own):

```cpp
namespace q::units { inline constexpr auto USD = base_unit<"USD", "dollar">; }
using money = id<"[0..1'000'000] 1/100 [USD] round_half_away">;
money subtotal{45.07, USD};
money tax{subtotal * 0.08_q};   // 3.61 USD: 8 %, rounded once to the cent
```

## Division

`a / b` is **exact**: 7 / 3 is the fraction 7/3, stored on a
[continuous grid](grids.md#continuous-grids). Whether the result is a plain
value depends on the divisor's grid:

```cpp
using val = id<"[0..100]">;
val x{7};
auto e = x / val{3};                // std::expected: val's grid holds 0
auto f = x / id<"[1..10]">{3};      // a plain value, 7/3: this divisor cannot be 0
auto g = x / 5_q;                   // a plain value, 1.4, on notch 1/5
```

The `std::expected` holds `error::division_by_zero` when the divisor was 0.

**Integer division.** `/` is always the exact quotient; the rounding modes of
the operands' types do not matter. To round, name the mode at the call, or
store into a type that rounds:

```cpp
auto i = div(x, val{3}, round_toward_zero);      // std::expected: 2
using down = id<"[0..100] round_floor">;
down j{7};
j /= id<"[1..10]">{2};                           // 3: a store into a type that rounds
down k{x / id<"[1..10]">{2}};                    // 3: the exact 3.5, rounded by the store
```

## Round once: `mul<Out>` and `div<Out>`

`mul<Out>(a, b)` and `div<Out>(a, b)` round the exact result once, straight
into a type of your choice:

```cpp
namespace q::units { inline constexpr auto ETH = base_unit<"ETH", "ether">; }   // USD as above
using ether   = id<"[0..1'000'000'000] 1e-18 [ETH]">;   // to the wei
using price   = id<"[0..100'000'000] 1/100 [USD/ETH]">;
using dollars = id<"[0..100'000'000'000'000'000] 1/100 [USD] round_half_away">;   // holds every product

ether   balance{1.5_q, ETH};
price   rate{3456.78_q, USD / ETH};
dollars value = mul<dollars>(balance, rate);                   // 5185.17 USD
auto    share = div<id<"[0..100] round_floor">>(val{50}, id<"[1..10]">{3});   // 16
```

They round by `Out`'s policy, or by a flag after the operands:
`mul<Out>(a, b, round_floor)`. They are faster than `a * b` and a store, because
they never form the exact result's type; `balance * rate` above would need a
notch of 10⁻²⁰. The result is a `std::expected` where the divisor's grid holds
0 or `Out` may not hold it.

## Remainder and `divmod`

`%` takes whole numbers and fractions, but no [continuous
grid](grids.md#continuous-grids):

```cpp
val n{17};
auto r1 = n % 5_q;                    // id<"[0..4]">: 2
auto r2 = n % id<"[1..10]">{5};       // id<"[0..9]">: 2
auto r3 = n % val{5};                 // std::expected: val's grid holds 0
auto [q, rest] = divmod(n, id<"[1..10]">{5});   // 3 and 2, from one division
auto r4 = id<"[0..8] 1/2">{7.5} % id<"[1..4] 1/3">{"4/3"_q};  // 7.5 − 5·4/3 = 5/6
```

The quotient is a whole number, rounded toward zero as in C++. A mode at the
call changes it, and the remainder with it: −8 by 3 gives −2 and −2, and
`divmod(a, b, round_floor)` gives −3 and 1.

## Sums of many values

`sum<Target>(range)` adds a whole range and checks only the total, once,
against `Target`'s policy:

```cpp
using elem = id<"[0..200'000]">;
std::vector<elem> v{elem{100'000}, elem{150'000}, elem{20}};
auto total   = sum<id<"[0..1'000'000]">>(v);     // 250020
auto clipped = sum<id<"[0..100] clamp">>(v);     // 100: the total, clamped once
```

Geometry needs no helpers: `ax * bx + ay * by` and `ax * by - ay * bx` widen
the same way, so a dot or cross product cannot overflow. `lerp(a, b, t)`
with `t` in [0, 1] lies between `a` and `b`, and its type says so.

## Compound assignment

`x op= y` computes `x op y` and stores the result back through `x`'s policy:

```cpp
using bounded = id<"[0..100] clamp|round_toward_zero">;
bounded p{50};
p += 30;         // 80
p *= 2;          // 100: clamped
p /= 3_q;        // 33: 100/3, rounded toward zero
++p;             // 34: one notch up
```

- `+=`, `-=` and `*=` also take a builtin integer (`p += 30`, `p -= n`), since
  the result's type is known. The store follows the usual rules: a checked type
  names a channel, `x.on_error(ec) += n`.
- Everything else on the right is a num: `p += 0.5_q`, `p /= 3_q`. A `double` is
  rejected, and so is a builtin integer as a divisor, whose range holds 0.
- `++` and `--` move one notch: ±1/4 on `id<"[0..2] 1/4">`.

## Results that are `std::expected`

Of the operators, only `/` and `%` by a grid that holds 0 return a
`std::expected`. Every operator accepts one and passes the first error on, so a
chain needs no unwrapping:

```cpp
small zero{0};
auto r1 = a / id<"[1..255]">{4} + small{10};     // a plain value: 35
auto r2 = a / zero + small{10};                  // std::expected: error::division_by_zero
```

To store the end of a chain, check it and store `*r`, or call
`T::try_make(r)`, which passes the error on.

## Details

- [Exact arithmetic](../advanced/exact-arithmetic.md): how result grids and
  policies are formed, how a division is computed, and how large fractions get.
- [Arithmetic on quantities](../advanced/units-model.md#nums-algorithms-on-quantities).
- [Writing fast code](fast-code.md): what each operation costs.
