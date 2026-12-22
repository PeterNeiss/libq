# Roadmap

What is deliberately *not* implemented, as of December 2026, and what would
unblock each item. Nothing here is a promise of
a date; the [changelog](../CHANGELOG.md) records what has shipped.

## Gated on the C++ standard

### A heap-backed, unbounded grid number

Grids past 64 bits already work by interning limbs in static
storage ([Storage](advanced/storage.md#grids-past-64-bits)). A *heap-backed*
bignum as a template argument stays impossible: a class template argument must
be structural, with public members only ([temp.param]/7), so `std::vector`
cannot qualify; a pointer argument must point to static storage
([temp.arg.nontype]); and non-transient `constexpr` allocation ([P1974], after
C++20's transient [P0784]) has stalled.

## Not gated on the standard

### Units

The gaps found while moving the examples to units. Each one is a library
change, not an example workaround:

- The [differences from mp-units](advanced/units-model.md#differences-from-mp-units): no
  representation other than a num. Vectors are
  [multivectors](advanced/geometric-algebra.md), not vector characters.

### Geometric algebra

- **exp, log and sqrt of an argument without the closed form** (e₁e₂ + e₃e₄
  in 4-D, as a product of two); exp, log and sqrt with it are there
  ([geometric algebra](advanced/geometric-algebra.md#exp)).

### Declined or parked

- **`dyn_num`** (bounds known only at run time): declined on design grounds,
  since there is no space- and time-efficient implementation; not deferred.
- **Interval unions in the type.** Intel's
  [safe-arithmetic](resources.md) models disjoint unions
  (`ival<-1000,-1> || ival<1,1000>`), so a divisor that excludes zero makes
  division total at compile time. `grid::operator/` already computes the two
  zero-free halves internally, but expressing the union in the type would
  touch every operator and predicate, so it stays a sketch until a use case
  needs it.
- **Modules.** Parked; modules are C++20, not a blocker.
- **A shared exact fallback for the math functions.** Each call compiles the
  exact integer fallback behind its double and double-double tiers once per
  output type and precision width. Sharing its decision functions across output
  types (the lattice passed as values) would save at most 8–12 % of the compile
  time of a math-heavy translation unit (measured December 2026: audio_math
  −12 %, navigation −11 %, moon_rocket −8 %, most others nothing), for a second
  mode in the engine's core and slower cold calls. Parked.
- **A compiled part of the library.** With the wide-integer division and the
  number text instantiated once in a library (`extern template`), most programs
  that print would compile 4–8 % cheaper and text-only ones up to 17 %
  (measured December 2026). Declined: libq stays header-only. Sharing that code
  between widths inside one program gains nothing, since each program still
  emits a copy.
- **`<ranges>` out of the core.** It costs every program about 3 % of its
  headers, but `std::ranges::view_interface` has no other standard header.

[P0784]: https://wg21.link/p0784
[P1974]: https://wg21.link/p1974
