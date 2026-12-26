---
title: "qty: a number whose range and step are part of its type"
document: DxxxxR0
date: today
audience:
  - SG6 (Numerics)
  - LEWG Incubator
author:
  - name: Peter Neiss
    email: <https://github.com/PeterNeiss>
toc: true
toc-depth: 2
---

<!-- Draft. The text was written with the help of a generative AI tool. Before it is submitted, the author rewrites it
     in his own words and checks every claim (N5049, item 2; P3702). It contains no proposed wording. -->

# Abstract

We propose a class template `std::qty` for numbers whose interval, step and
behaviour at the edges are written in the type:

```cpp
std::qty<"[0..100]"> percent;                      // the integers 0, 1, …, 100, in one byte
std::qty<"[0..360) 1/8 wrap"> heading;             // 0, 1/8, …, 359 7/8, modular
```

The type of a result is computed from the types of the operands and holds every
value the operation can give, so `+`, `-` and `*` cannot overflow. Division is
exact. Only a store into a narrower type can fail, and a store that the types do
not prove says what happens to a value that does not fit: it clamps, wraps,
rounds, reports, or does not compile. Nothing throws, and nothing overflows
silently.

This is the first of three papers and stands alone. [*Quantities on
qty*](https://github.com/PeterNeiss/libq/blob/v0.16.0/docs/proposal/quantity.md)
(*the quantity paper*) adds a unit to the type, `qty<"[0..300] [km/h]">`.
[*Correctly rounded math for
qty*](https://github.com/PeterNeiss/libq/blob/v0.16.0/docs/proposal/math.md)
(*the math paper*) adds the functions of `<cmath>`. All of it is implemented in
[libq](https://github.com/PeterNeiss/libq/tree/v0.16.0), which this paper calls
*the implementation*.

# Revision history {- .unlisted}

R0: first revision.

# Motivation

Four facts about a number decide whether a computation with it is right: the
range it may have, its step, what happens past the range, and how it rounds. A
programmer knows them. A built-in type records none of them.

::: cmptable
### Today
```cpp
int add_percent(int a, int b) {   // 0..100 each, by convention
  return a + b;                   // 0..200, if every caller obeys
}
std::uint8_t volume =
  std::saturating_cast<std::uint8_t>(v);  // at most 255, not 10
double total = 0.1 + 0.2;         // 0.30000000000000004
int third = 100 / 3;              // 33: the rounding is implicit
```

### With `qty`
```cpp
using percent = qty<"[0..100]">;
auto add_percent(percent a, percent b) {
  return a + b;                   // qty<"[0..200]">
}
qty<"[0..10]"> volume{v, clamp};  // at most 10
auto total = 0.1_q + 0.2_q;       // 3/10
auto third = div(100_q, 3_q, round_floor);  // 33: the rounding is named
```
:::

The facts are lost at the first `int`, so each defence recovers a part of them.
Sanitizers find an overflow in the runs they see. Checked integers detect
overflow, but not a value that is out of *this* range, nor a lost fraction. C++26's
saturating functions ([@P0543R3], renamed by [@P4052R0]) implement one edge
behaviour, for the full range of a built-in type. *int considered harmful*
[@INTHARMFUL] collects eleven compiled programs that go wrong for this reason,
from `abs(INT_MIN)` to a range check the optimizer deletes.

A type that knows the four facts can do better than check. If `a` and `b` lie in
[0, 100], then `a + b` lies in [0, 200], and nothing needs checking until the sum
is stored somewhere narrower. Most checks become proofs, and what is left is
visible in the code.

**The question is on the table.** When SG6 reviewed the units library [@P3045R10]
at Brno, one topic was whether a units library should prevent integer overflow
itself or leave that to a numeric type, and the room asked the library to go the
extra mile [@BRNO2026]. [@P4412R0] adds ranges to quantity points. Both ask for
what this type records.

# A tour

The listings are regions of programs that the implementation compiles and runs as
tests. There, `qty` is an alias of the library's own name, `q::id`.

**A type is its text.** The interval, then the step if it is not implied, then the
policy. Every spelling of one grid is one type.

<!-- listing: key -->
```cpp
using digit    = qty<"[0..9]">;         // 0, 1, …, 9
using quarters = qty<"[0..10) 1/4">;    // 0, 1/4, …, 39/4
using heading  = qty<"[0..360) wrap">;  // 0 … 359, modular
using ratio    = qty<"[0..1] 1/1000 clamp|round_half_away">;

static_assert(std::is_same_v<qty<"(-1..10)">, digit>);       // one grid, one type
static_assert(std::is_same_v<qty<key{grid{0, 9}}>, digit>);  // from values, for generic code
static_assert(sizeof(digit) == 1 && sizeof(ratio) == 2);
```

**Arithmetic widens.** No operation needs a check, so none has one.

<!-- listing: range -->
```cpp
using percent = qty<"[0..100]">;  // the integers 0..100, in one byte

percent a = 42, b = 58;
auto    sum  = a + b;  // qty<"[0..200]">
auto    diff = a - b;  // qty<"[-100..100]">
auto    neg  = -a;     // qty<"[-100..0]">: no -INT_MIN
static_assert(std::is_same_v<decltype(sum), qty<"[0..200]">>);
static_assert(sizeof(percent) == 1);

percent c{sum - 100_q, clamp};         // -100..100 into 0..100: the store names what happens
auto    bad = percent::try_make(sum);  // expected<percent, error>
```

**A store is proven, or it names what happens.**

<!-- listing: store -->
```cpp
using level = qty<"[0..100]">;
int n = read();  // 150, known at run time only

level a = 50;                                          // a constant: checked while compiling
level b = qty<"[10..20]">{15};                         // proven: every value fits
// level c = n;                              // ill-formed: nothing says what happens to 150
level d{n, clamp};                                     // 100
auto  e = level::try_make(n);                          // expected<level, error>: error::overflow
error ec{};
a.on_error(ec) = n;                                    // ec == error::overflow; a keeps 50
a.on_error([](level& x, error, auto) { x = 0; }) = n;  // 0: an alternative value
```

**The policy can be part of the type.** Then every store obeys it.

<!-- listing: wrap -->
```cpp
using degrees = qty<"[0..359] wrap">;  // modular
using level   = qty<"[0..10] clamp">;  // saturating
using count   = qty<"[0..10]">;        // checked (the default)

degrees heading = 350;
heading += 20_q;  // 370 wraps to 10
level   volume  = 9;
volume += 5_q;    // 14 clamps to 10

auto n = count::try_make(14);  // unexpected(error::overflow)
// count m = 14;                          // ill-formed: 14 is outside [0, 10]
```

**The step is an exact rational**, so a cent is a cent.

<!-- listing: money -->
```cpp
using cents = qty<"[0..1'000'000] 1/100 round_half_away">;

cents price = 0.1_q, tax = 0.2_q;  // exactly 1/10 and 2/10
auto  total = price + tax;         // exactly 3/10 — no 0.30000000000000004
static_assert(notch_of<decltype(total)> == per<100>);

cents share = total / 3_q;     // 1/10 exactly
cents third = cents{1} / 3_q;  // 1/3 rounds to nearest: 0.33
```

**Division is exact.** Its type says whether the divisor can be zero.

<!-- listing: division -->
```cpp
using num  = qty<"[0..100]">;
using any  = qty<"[0..10]">;  // may be zero
using some = qty<"[1..10]">;  // never zero

auto q = num{7} / some{3};  // exactly 7/3, a plain value
auto r = num{7} / any{3};   // std::expected<..., error>
auto z = num{7} / any{0};   // unexpected(error::division_by_zero)
static_assert(!std::is_same_v<decltype(q), decltype(r)>);

auto f = div(num{7}, some{3}, round_floor);  // 2: rounding named at the call
auto m = mod(num{7}, some{3}, round_floor);  // 1, consistent: 2·3 + 1 == 7
```

**A call or one store can take other flags, and a hook sees what a policy did.**

<!-- listing: per_call -->
```cpp
using whole = qty<"[0..100]">;
using step  = qty<"[1..10]">;  // never zero

auto down       = div(whole{7}, step{2}, round_floor);  // 3: this call rounds down
auto up         = div(whole{7}, step{2}, round_ceil);   // 4
auto [quo, rem] = divmod(whole{17}, step{5});           // 3 and 2

whole x = 50;
x.with(clamp) = 150;  // 100: this store saturates

using seconds = qty<"[0..59] wrap">;
using minutes = qty<"[0..59] clamp">;                       // m += carry names what happens past 59
seconds s = 50;
minutes m = 0;
s.on_wrap([&](auto&, auto carry) { m += carry; }) += 75_q;  // 125 s: s == 5, m == 2
```

**A conversion out returns the plain type where it cannot fail**, and a
`std::expected` where it can.

<!-- listing: convert -->
```cpp
using level  = qty<"[0..10]">;
using sensor = qty<"[0..1000]">;
sensor raw   = 725;

static_assert(conversion_overflows<level>(725));
auto top  = level{raw, clamp};                    // 10: saturated
auto deg  = qty<"[0..359]">{raw, wrap};           // 5: 725 mod 360
auto fit  = exact_cast<level>(sensor{7});         // expected<level, error>: 7
auto near = level{6.5, clamp | round_half_away};  // 7: a tie goes away from zero

using quarter = qty<"[0..10] 1/4">;
quarter q = 2.75_q;
auto num  = q.numerator();                      // 11: the value is 11/4
auto i    = q.to<int>();                        // unexpected(error::rounding_error)
auto down = q.to<int>(round_floor);             // 2: rounding named in the call
auto neg  = qty<"[-5..5]">{-1}.to<unsigned>();  // unexpected(error::overflow)
```

**Generic code sees a numeric type.**

<!-- listing: generic -->
```cpp
using small = qty<"[0..10]">;
using wide  = qty<"[-50..50]">;

using common = std::common_type_t<small, wide>;    // the hull of the two grids
static_assert(std::is_same_v<common, qty<"[-50..50]">>);
common hi = std::max<common>(small{7}, wide{-3});  // 7

using limits = std::numeric_limits<small>;
static_assert(limits::is_specialized && !limits::is_signed && limits::max() == 10);

std::unordered_set<small> seen{small{3}, small{4}, small{3}};  // two elements
```

# Design

## The template argument is a text

`qty` has one template parameter, a `key`. A `key` is a structural type with a
`consteval` constructor from a string literal. It parses the text and stores its
*canonical* form, so all spellings of one grid and policy are the same template
argument and the same type.

| Text | Means |
|---|---|
| `[0..9]` | the limits, both included; without a step, the coarsest one that keeps the integers and both limits |
| `[0..10)`, `(0..10]` | an open limit, moved in by one step |
| `[0..10] 1/4` | a step: any positive rational that divides the interval |
| `[0..1] <1000>` | every fraction in the interval with a denominator of at most 1000 |
| `[3]` | one value |
| `clamp`, `wrap`, `round_half_away`, … | the policy, joined by `|` |

The implementation began with values as arguments,
`num<{{0, 1}, per<1000>}, clamp | round_half_away>`. That was hard to read, a
compiler printed it as nested structures of integers, and a unit (the quantity
paper) would have needed more parameters.

With a text, a diagnostic shows a type as it is written: GCC prints `qty<key{"[0..200]"}>`.
Generic code does not build strings: `key{grid{0, N - 1}, clamp}` makes the same
key from values, and `grid_of<T>` and `policy_of<T>` read one.

A text that spells no grid is ill-formed, with a message that says where reading
stopped: `expected a step that divides upper - lower at 8`.

## The grid

A *grid* is an interval `[lower, upper]` and a step `n`, called the *notch*. Its
values are `lower + k·n`. All three are exact rationals of any size: a cent is
1/100, an ether has a notch of 10⁻¹⁸, and a pixel centre lies on `[0.5..255.5] 1`.

- **A power of two is a special case.** Q15 is `[-1..1) 1/32768`.
- **Any size.** With 64-bit limits, a product of two valid types could have no
  type (10¹⁸ · 10¹⁸), and correct code would stop compiling. So a limit is a
  `grid_number`, which exists only during compilation. Past 64 bits it keeps its
  digits in static storage through `std::define_static_array` [@P3491R3].
- **Continuous grids.** A quotient lies on no fixed step. Its type is an interval
  with a bound on the denominators, which follows from the operands. So the size
  of an exact quotient is known at compile time.

## Arithmetic never fails

The grid of `a + b`, `a - b`, `a * b` or `-a` holds every possible result. These
operators are total, need no check, and return a plain `qty`. An operation keeps
the policy that its operands share. The policy acts only when the result is stored.

`a / b` is the exact quotient, and `a % b` the remainder of the truncated one. A
division that rounds names its mode at the call, `div(a, b, round_floor)`, so `/`
never means different things for different operand types. If the divisor's grid
holds 0, the result is a `std::expected`; if not, it is a plain value.

An operator also takes a `std::expected` operand and passes its error on, so
`a / b * gain + offset` needs no unwrapping in the middle.

`mul<Out>(a, b)` and `div<Out>(a, b)` round the exact result once into a type that
the caller names, without forming the type of the exact result. Fixed-point code
uses them.

## A store names what it does

Construction, assignment and compound assignment are *stores*. A store has one of
these outcomes:

| Outcome | How it is asked for |
|---|---|
| it fits | the types prove it, or the value is a constant and is checked during compilation |
| the nearest limit | `clamp` |
| folded into the range | `wrap` |
| rounded onto the step | a rounding mode |
| the caller is told | `T::try_make(v)`, `x.on_error(ec) = v` |
| another value | `x.on_error(f) = v` |
| undefined behaviour | `unsafe` |

A store with none of these is ill-formed. There is no hidden failure path: no
exception, no trap, no silent result. This is a stronger rule than checking at run
time, and the implementation came to it late. Before, an unproven store was checked
and failed at run time. Now the compiler lists the places that can fail,
and there are few of them.

Rounding comes before the range check, and the proof counts it in: a value on
`[0..9.5] 1/2` always fits `[0..9] round_floor`.

A flag stands in the type, for every store, or in one call, for that store:
`T{v, clamp}`, `x.with(clamp) = v`, `T::try_make(v, round_floor)`. In a call it
replaces the type's own flag of the same kind.

**Hooks.** `x.on_wrap(f) += v` folds and calls `f(x, carry)`; `on_clamp` passes
the overshoot. Both are exact, so a clock's seconds can carry into its minutes. A
hook that is not used costs nothing.

## No bare scalars

`a + 1` is ill-formed. `1` has no range but `int`'s, and a result on [−2³¹, 2³¹]
would defeat the purpose. The literal `1_q` is the type `qty<"[1]">`, so `a + 1_q`
widens by one. Comparison with an integer is exact and needs no grid, so
`a == 5` is allowed. A comparison with a `double` is not, as 0.1 is not 1/10.

Compound assignment is the exception, `x += n`: the result has a type, `x`'s, and
the store follows the usual rules.

## Conversions out

`x.to<T>()` returns `T` if every value of the grid is a value of `T`, and
`std::expected<T, error>` if not. `x.to<int>(round_floor)` rounds. `x.to<double>()`
rounds once, from the exact value. There is no implicit conversion, with one
exception: a grid of non-negative integers converts to the integer types that hold
all of it, so it can be used as a subscript.

## Storage is unspecified

The implementation stores the narrowest integer that numbers the points of the
grid, or the value itself where that is no wider, or value/notch on a signed
lattice. So `[0..255]` is a byte with the value, and `[-1..1) 1/32768` is an
`int16_t` with the bits of a Q15 sample. Past 64 bits it stores several words. We
propose this as recommended practice. Equal grids are one type, so they have one
representation.

## Alternatives considered

- **Constraints checked at run time** ([@P2993R0]). They cannot give `a + b` a
  type, so each operation needs its own check.
- **A binary exponent as the step** ([@P0037R7]). It holds no cents, no tenths of a
  degree and no 1/3.
- **Integer ranges only.** That is `qty` on grids of step 1.
- **Exceptions for a failed store.** They do not work in the places that need range
  checks most, and they hide the failure from the reader.
- **An implicit grid for `a + 1`.** Each literal would widen the result to the range
  of `int`.

# Proposed interface

This is the shape, not wording. The names are the implementation's, except where
[Implementation experience](#implementation-experience) says otherwise.

```cpp
namespace std {
  // exact rationals of any size, during compilation only
  class grid_number;                                   // structural; consteval + - * /; ==, <=>
  template<auto D> constexpr grid_number per;          // 1/D

  struct max_denominator { grid_number Value; };
  enum class bounds { closed, half_open, open };
  struct grid {                                        // structural
    grid_number Lower, Upper, Notch, MaxDenominator;
    constexpr grid(auto lower, auto upper);            // the implied notch
    constexpr grid(auto lower, auto upper, auto notch, bounds = bounds::closed);
    constexpr grid(auto value);                        // one point
    bool operator==(const grid&) const = default;
  };

  // policies
  using policy_flag = $unsigned-integer-type$;
  namespace policy {                                   // each a constant of its own type, combined with |
    inline constexpr $flag$ checked, clamp, wrap,
      round_toward_zero, round_half_away, round_half_even, round_floor, round_ceil,
      unsafe;
  }

  // the template argument
  struct key {                                         // structural: the canonical text
    template<size_t N> consteval key(const char (&text)[N]);
    consteval key(const grid&, policy_flag = policy::checked);
    constexpr string_view text() const;
    bool operator==(const key&) const = default;
  };

  // errors: values, never thrown
  enum class qty_error { overflow = 1, rounding_error, division_by_zero, domain_error,
                         not_finite, invalid_format };
  class qty_error_set;                                 // records each code that occurred; for loops

  template<key K>
  class qty {
  public:
    constexpr qty();                                   // 0, or the lower limit if 0 is not on the grid
    template<class A> constexpr qty(A v);              // the types prove the store
    template<class A> consteval qty(A v);              // else v is a constant, checked during compilation
    template<class A, class Flags> constexpr qty(A v, Flags);         // one store with flags
    template<class A> constexpr qty& operator=(const A& v);           // the types prove the store
    template<class A, class... Flags>
      static constexpr expected<qty, qty_error> try_make(const A& v, Flags...);

    // one store with flags, a channel or a hook; the result has =, +=, -=, *=, /=, %=
    template<class Flags> constexpr $store-ref$ with(Flags);
    template<class... Flags> constexpr $store-ref$ on_error(qty_error&, Flags...);
    template<class... Flags> constexpr $store-ref$ on_error(qty_error_set&, Flags...);
    template<class F> constexpr $store-ref$ on_error(F f);            // f(x, error, message)
    template<class F> constexpr $store-ref$ on_clamp(F f);            // f(x, overshoot)
    template<class F> constexpr $store-ref$ on_wrap(F f);             // f(x, carry)

    // out
    template<class T, class... Mode> constexpr auto to(Mode...) const;  // T, or expected<T, qty_error>
    constexpr auto numerator() const;                                 // in lowest terms, each a qty
    constexpr auto denominator() const;
    constexpr auto step() const;                                      // (value − lower) / notch, a qty
    template<class I, class... Flags> static constexpr auto from_step(const I&, Flags...);

    constexpr qty operator+() const;
    constexpr auto operator-() const;
    constexpr qty& operator++();                                      // one notch; also --, post forms
    template<class R> constexpr qty& operator+=(const R&);            // also -=, *=, /=, %=: a store
  };

  // about a type
  template<class T> concept num_like = $see below$;
  template<class T> constexpr grid        grid_of;
  template<class T> constexpr policy_flag policy_of;
  template<class T> constexpr grid_number lower_of, upper_of, notch_of;

  // + - * / %, == and <=> of two num_like types, or of an expected of one; <=> also with an integer
  template<class L, class R, class... Mode> constexpr auto div(const L&, const R&, Mode...);
  template<class L, class R, class... Mode> constexpr auto mod(const L&, const R&, Mode...);
  template<class L, class R, class... Mode> constexpr auto divmod(const L&, const R&, Mode...);
  template<class Out, class A, class B, class... Flags>
    constexpr auto mul(const A&, const B&, Flags...);                 // a·b, rounded once into Out
  template<class Out, class A, class B, class... Flags>
    constexpr auto div(const A&, const B&, Flags...);                 // a/b, the same

  template<class T, class A> constexpr auto exact_cast(A v);          // reports any loss
  template<class T, class A> constexpr bool conversion_overflows(A v);
  template<class T, class A> constexpr bool conversion_rounds(A v);

  $literal suffix$ _q;                                 // 3_q, 0.25_q, "2/3"_q: one point, exactly

  template<key K> struct hash<qty<K>>;
  template<key K> class numeric_limits<qty<K>>;
  template<key A, key B> struct common_type<qty<A>, qty<B>>;          // the smallest grid that holds both
}
```

## Semantics

`D(x)` is the largest denominator on `x`'s grid.

| Expression | Result | Notes |
|---|---|---|
| `a + b`, `a - b` | the interval sum or difference; the gcd of the notches | on continuous grids the denominators are at most `D(a)·D(b)` |
| `a * b` | the interval product; the product of the notches | a point scales the other grid |
| `a / b` | exact; denominators at most `D(a)·D(b)` times the largest magnitude of `b` | `expected` iff `b`'s grid holds 0; a point only scales `a`'s grid |
| `a % b` | `a − trunc(a/b)·b`, on the gcd of the notches | `expected` as for `/`; not on a continuous grid |
| `div(a, b, m)`, `mod(a, b, m)` | the quotient rounded by `m` onto `a`'s notch, or onto the integers; its remainder | `div·b + mod == a` for integers, for every mode |
| `T{v}`, `x = v`, `x op= v` | a store by the type's policy | ill-formed unless proven, constant, or named |
| `T{v, F}`, `x.with(F) = v` | a store with `F` | `F` replaces the type's flag of its kind |
| `T::try_make(v, F)` | `expected<T, qty_error>` | also from an `expected`, whose error it passes on |
| `x.on_error(ec) = v` | `x` keeps its value on a failure, and `ec` its first error | |
| `clamp` | the nearest limit | |
| `wrap` | modulo `upper − lower + notch` | |
| `x.to<T>(m)` | `T`, or `expected<T, qty_error>` where a value may not fit | `rounding_error` for a fraction if no mode is named |
| `a <=> b` | by value, exact | any two grids; an integer; never a floating-point operand |

A store that can never succeed (disjoint intervals without `clamp` or `wrap`,
steps that never meet without a rounding mode) is ill-formed on every channel.

An exact result whose fraction could need more than 1024 bits has no type in the
implementation. The operator is deleted, and its message suggests `div<Out>`.

# Future work

The implementation has more, and each item could be a paper of its own: text
(`to_string`, `std::formatter`, `parse`), a sum of a range with one check at the
end, ranges over a grid, `std::mdspan` extents built from index types, and named
types for the usual formats.

# Implementation experience

**libq** is a header-only library for C++26. It needs static reflection, for
`std::define_static_array` and, in the quantity paper, to look up units. It
compiles with GCC 16. All its tests also pass with an experimental Clang, a fork of
the P2996 branch, and libc++.

- **Tests.** About 1350, among them more than 170 programs that must not compile.
  Four configurations run on each change (sanitizers, warnings as errors, release,
  no floating point). ARM64, 32-bit x86, the thread sanitizer and Clang run weekly.
- **Speed.** A loop costs what a careful programmer's code for the same promise
  costs. Cycles per element on x86-64 with GCC 16 `-O3`:

  | | no check | careful, by hand | `qty` |
  |---|---|---|---|
  | sum of two numbers in [0, 100], errors recorded | 0.1 | 0.2 | 0.2 |
  | sum of two `int16_t`, clamped | — | 0.6 | 0.7 |
  | Q15 product, to the nearest | — | 0.8 | 0.8 |
  | product on 1/1000, to the nearest | — | 1.3 | 1.3 |
  | sum of 1024 bytes, checked at each step | 0.3 | 1.0 | 1.1 |

  The repository's `docs/advanced/native-speed.md` explains the cases where the
  promise itself costs time.
- **Compile time.** The header adds about 0.5 s to a translation unit, most of it
  the standard library's.
- **Use.** The repository has 46 example programs. The arithmetic of five existing C
  and C++ programs was converted as an experiment, among them an audio resampler, a
  sensor driver and a game's fixed-point geometry. Two of them had integer overflows
  and one gave wrong results at ordinary inputs. `docs/advanced/porting.md` reports
  what that taught us.

**Names.** In the implementation the type is `q::id`, the flags are in namespace
`q`, and the error types are `q::error` and `q::error_set`. `std::clamp` is a
function, so the proposal puts the flags into a namespace of their own. The types
in italics are internal.

# Impact on the standard

A new header and specializations of `hash`, `numeric_limits` and `common_type`. No
change to the language or to existing library types. Everything but conversions
from and to floating-point types works in a freestanding implementation without
an FPU. A feature-test macro `__cpp_lib_qty`.

Wording will follow if SG6 and LEWG want the direction.

# Relation to other work

| Paper | Relation |
|---|---|
| [@P3045R10] quantities and units | Its representation is any number type. The quantity paper shows what changes if the number knows its range. |
| [@P4412R0] ranges on quantity points | A policy at the edge of a range, there on an origin of a point, here on the number. The quantity paper compares them. |
| [@P2993R0] constrained numbers | A constraint on a built-in type, checked at run time. Here the constraint is computed for every result. |
| [@P0543R3], [@P4052R0] saturation | `T{v, clamp}` saturates into any grid. |
| [@P3724R4] integer division | Names the rounding of a quotient. `div(a, b, mode)` should use its names. |
| [@P3161R6], [@P3018R0] overflow primitives | Useful to implement wide grids. |
| [@P4444R1] `std::big_int` | A number of any size at run time. A `grid_number` exists only during compilation. |
| [@P4421R0] numeric traits | Replaces `numeric_limits` by single traits. `qty` would specialize those too. Its limits are those of the grid. |
| [@P0037R7], [@P0828R1], [@P1050R1] CNL | Fixed point, elastic integers and fractions. `qty` has all three as grids. |
| [@P1438R1] rational numbers | A continuous grid holds a rational whose size the type bounds. |

**Outside the committee.** Ada's range and fixed-point types put a range and a
`delta` into a declaration, and check at run time. `bounded::integer` (David Stone)
computes the ranges of results; `qty` extends the idea to rational steps. Intel's
safe-arithmetic proves intervals, and Boost.SafeNumerics detects overflow of the
built-in types.

# Open questions

1. **A text as the template argument.** Is a string literal acceptable as the main
   spelling of a standard type, as it is for `std::format`?
2. **Names.** `qty`, `key`, `grid`, `notch`, `per`; the namespace of the flags; the
   literal suffix, which cannot begin with an underscore in the standard.
3. **Ill-formed stores.** We propose that an unproven store without a channel does
   not compile. A `consteval` constructor accepts constants, so
   `is_constructible_v<T, int>` is true although a run-time `int` cannot be stored.
   Is that acceptable?
4. **Rounding modes.** The names should agree with [@P3724R4] and [@P4231R0].
5. **Bare integers.** Should `a + 1` be allowed, with a grid of one point for a
   constant expression? That needs a language feature the library does not have.

# Proposed polls

1. SG6 wants a number type whose interval and exact rational step are part of its
   type, with arithmetic whose result type holds every result.
2. A store that the types do not prove must name what happens to a value that does
   not fit, or be ill-formed.
3. Limits and steps should be exact rationals of any size.
4. SG6 encourages more work in this direction.

# Acknowledgements

The design owes much to bounded::integer (David Stone), CNL (John McFarlane),
Boost.SafeNumerics (Robert Ramey), P2993 and Intel's safe-arithmetic (Luke
Valenty), and mp-units (Mateusz Pusz and its contributors). The library and the
drafts of these papers were developed with the help of Claude Code. The papers are
built with Michael Park's mpark/wg21.

---
references:
  - id: INTHARMFUL
    citation-label: int-considered-harmful
    title: "int considered harmful"
    author:
      - family: Neiss
        given: Peter
    URL: https://github.com/PeterNeiss/libq/blob/v0.16.0/docs/int-considered-harmful.tex
  - id: BRNO2026
    citation-label: Brno2026
    title: "Report from the Brno 2026 ISO C++ Committee meeting"
    author:
      - family: Pusz
        given: Mateusz
    URL: https://mpusz.github.io/mp-units/HEAD/blog/2026/06/13/report-from-the-brno-2026-iso-c-committee-meeting/
---
