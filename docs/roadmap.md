# Roadmap

What is deliberately *not* implemented, as of December 2026, and why. Nothing here
is a promise of a date; the [changelog](../CHANGELOG.md) records what has shipped.

## Open

- **`-ffreestanding`** waits for a standard library whose `<meta>` is freestanding
  ([limits](advanced/freestanding.md#limits)).
- **Released compilers other than GCC 16** have no C++26 static reflection yet. An
  [experimental Clang](advanced/clang.md) with it compiles the library.
- **`exp`, `log` and `sqrt` of any multivector.** They take arguments whose
  non-scalar parts anticommute up to one blade
  ([geometric algebra](advanced/geometric-algebra.md#exp)), so all of 3-D space and the
  even elements of 4-D space, but not every element of four or more dimensions.
- **Interval unions in the type**, such as [−1000, −1] ∪ [1, 1000], would make a
  division by a range around zero total. Every operator and predicate would have to
  handle them, so this waits for a use case.

## Declined

- **Bounds known only at run time.** There is no implementation that is efficient
  in space and time.
- **Representations other than a num** for a quantity, such as `double`. The exact
  conversions and sums rest on the num
  ([differences from mp-units](advanced/units-model.md#differences-from-mp-units)).
- **A grid number on the heap.** A template argument has to be structural, which
  excludes a `std::vector`, and non-transient `constexpr` allocation is not in the
  standard. Grids past 64 bits [work without it](advanced/storage.md#grids-past-64-bits).
- **C++20 modules.** The library is header-only.
- **A compiled part of the library.** Programs that print would compile 4–8 %
  cheaper, most others not at all (measured December 2026).
- **One shared integer path for all math functions.** It would save 8–12 % of the
  compile time of a math-heavy program, for a second mode in the engine's core and
  slower rare cases (measured December 2026).
- **`<ranges>` out of the core.** It costs every program about 3 % of its headers,
  but `std::ranges::view_interface` has no other header.
