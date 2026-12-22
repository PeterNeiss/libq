// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_GRID_HPP
#define LIBQ_ID_GRID_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/rational.hpp>
#include <q/id/interval.hpp>
#include <q/id/detail/grid_rational.hpp>
#include <q/id/detail/diag_text.hpp>
#include <q/id/policy_flag.hpp>
#include <q/id/detail/wide_int.hpp>

#include <algorithm>
#include <concepts> // std::convertible_to (grid corner ctors)
#include <expected> // std::expected, std::unexpected
#include <limits>
#include <numeric> // std::gcd

namespace q
{
  // grid: structural NTTP type (public members only):
  // an interval split into notch-sized steps (the notch must divide the interval; Notch == 0 allows every rational
  // in it), optionally with a MaxDenominator bound.
  // Its + - * / are the engine of compile-time result-grid inference:
  // every num operator computes its result grid here, so the result holds every reachable value.
  // Also here: bounds (closed, half_open, open), max_denominator, and raw_for (the storage a grid deduces).
  // (grid_number, the type of a grid's limits, notch and bound: grid_rational.hpp.)

  // A grid corner: a number (int / float / rational / grid number),
  // or anything that converts to the 64-bit rational, such as a num (the grid number takes that one conversion).
  namespace detail
  {
    template <typename T>
    concept grid_number_like = std::convertible_to<T, grid_number>;
  } // namespace detail

  // Which limits of a grid are values.
  // A grid is always stored closed; an open limit is a spelling, moved in by one notch at construction,
  // so {0, 360, bounds::half_open} is the grid {0, 359}, the same type.
  enum class bounds : unsigned char
  {
    closed,    // [Lower, Upper], the default
    half_open, // [Lower, Upper): the last value is Upper − Notch
    open,      // (Lower, Upper): Lower + Notch .. Upper − Notch
  };

  namespace detail
  {
    // The largest fraction (numerator and denominator bits) a continuous grid's bound may size:
    // past it a bound would size fractions without limit along an expression chain, so it is dropped.
    // The grid is then unbounded, and no num has it (grid::validate): the operation that forms it is deleted.
    // Fixed, so that every translation unit forms the same types.
    inline constexpr int max_fraction_bits = 1024;

    // gcd(1, lo, hi), the notch grid{lo, hi} derives: 1 / the lcm of the limits' denominators.
    // In 64 bits while they fit, else as grid numbers.
    constexpr grid_number derived_notch(const grid_number& lo, const grid_number& hi)
    {
      if (lo.fits_rational() && hi.fits_rational())
      {
        const auto den = [](const grid_number& x) { return x.Den == 0 ? std::uint64_t{1} : abs_den(x.Den); };
        const std::uint64_t a{den(lo)}, b{den(hi)}, q{a / std::gcd(a, b)};
        if (b <= std::uint64_t{std::numeric_limits<std::int64_t>::max()} / q)
        {
          grid_number n;
          n.Num = 1;
          n.Den = static_cast<std::int64_t>(q * b);
          return n;
        }
      }
      return gcd(gcd(grid_number{1}, lo), hi);
    }
  } // namespace detail

  // A continuous grid whose values have denominators of at most Value: id<"[0..1] <1000>">.
  // The bound makes exact arithmetic predictable: the result type knows how large every fraction can get.
  struct max_denominator
  {
    grid_number Value;
    constexpr explicit max_denominator(detail::grid_number_like auto v) : Value{grid_number{v}} {}
    constexpr explicit max_denominator(const grid_number& v) : Value{v} {}
  };

  // The limits are members of their own, not an interval, so a grid's type reads one level shorter.
  struct grid
  {
    grid_number Lower;
    grid_number Upper;
    grid_number Notch;
    // A continuous grid's bound on its values' denominators;
    // 0 is unbounded (any rational in range), which a num does not take.
    // Always 0 on a notched or point grid, whose lattice already bounds them, so a value set has one grid.
    grid_number MaxDenominator{0};

    grid() = default;
    // Corner ctors accept any type convertible to `rational`:
    // int/float/rational and any num / `_q` point (via its implicit `operator rational()`),
    // so a num can be a grid corner.
    // They stay *templates* (deducing the corner type) on purpose:
    // a braced `{lo, hi}` can't deduce to a template parameter,
    // so the `grid{{lo,hi}, notch}` spelling unambiguously picks `grid(interval, rational)` below.
    // The conversion is resolved at the call site, so grid.hpp needs no dependency on `id`.
    constexpr grid(detail::grid_number_like auto lower,
                   detail::grid_number_like auto upper,
                   detail::grid_number_like auto notch)
      : grid{q::interval{to_number(lower), to_number(upper)}, to_number(notch)} {}
    // Two limits: the notch is derived, gcd(1, Lower, Upper),
    // the coarsest step 1/k that keeps every integer and both limits on the lattice.
    // Integer limits give 1; {0.5, 10} gives 1/2; {-1.2_q, 0.6_q} gives 1/5.
    constexpr grid(detail::grid_number_like auto lower, detail::grid_number_like auto upper)
      : grid{q::interval{to_number(lower), to_number(upper)}, derive_notch(lower, upper)} {}
    constexpr grid(detail::grid_number_like auto lower)
      : grid{q::interval{to_number(lower), to_number(lower)}, grid_number{0}} {}
    constexpr grid(q::interval val, grid_number notch) : Lower{val.Lower}, Upper{val.Upper}, Notch{notch} {}
    // The same with open limits: {{0, 64}, per<16>, bounds::half_open} is {{0, 63.9375}, per<16>},
    // and {0, 360, bounds::half_open} (notch derived from the limits as written) is {0, 359}.
    constexpr grid(detail::grid_number_like auto lower,
                   detail::grid_number_like auto upper,
                   detail::grid_number_like auto notch,
                   bounds                        b)
      : grid{q::interval{to_number(lower), to_number(upper)}, to_number(notch), b} {}
    constexpr grid(detail::grid_number_like auto lower, detail::grid_number_like auto upper, bounds b)
      : grid{q::interval{to_number(lower), to_number(upper)}, derive_notch(lower, upper), b} {}
    constexpr grid(q::interval val, grid_number notch, bounds b) : grid{close_bounds(val, notch, b), notch} {}
    // A continuous grid with bounded denominators: {{0, 1}, max_denominator{1000}}.
    constexpr grid(q::interval val, max_denominator d)
      : Lower{val.Lower}, Upper{val.Upper}, Notch{0}, MaxDenominator{check_bound(val, d.Value)} {}

    // The limits as an interval, for the interval arithmetic (a value: set Lower and Upper to change them).
    [[nodiscard]] constexpr q::interval interval() const { return {Lower, Upper}; }

  private:
    // A bound is a positive integer at least the limits' denominators (each limit is a value).
    static constexpr grid_number check_bound(const q::interval& iv, const grid_number& d)
    {
      using detail::grid_denominator;
      if (!(d > 0) || grid_denominator(d) != detail::grid_int{1})
        detail::constexpr_error<"max_denominator: the bound must be a positive integer">();
      if (detail::grid_numerator(d) < grid_denominator(iv.Lower)
          || detail::grid_numerator(d) < grid_denominator(iv.Upper))
        detail::constexpr_error<"max_denominator: the bound is below a limit's denominator">();
      return d;
    }

    // Moves iv's open limits in by one notch.
    // (By name: the ctors are constexpr, and the grid-number operators consteval.)
    static constexpr q::interval close_bounds(q::interval iv, const grid_number& notch, bounds b)
    {
      if (b == bounds::closed)
        return iv;
      if (notch == 0)
        detail::constexpr_error<"bounds: an open limit needs a notch - a continuous grid has no next point">();
      if (b == bounds::open)
        iv.Lower = grid_number::add(iv.Lower, notch);
      iv.Upper = grid_number::sub(iv.Upper, notch);
      if (iv.Lower > iv.Upper)
        detail::constexpr_error<"bounds: no grid point lies between the limits">();
      return iv;
    }

    template <detail::grid_number_like T>
    static constexpr grid_number to_number(const T& v)
    {
      return grid_number{v};
    }

    // The notch gcd(1, lower, upper).
    static constexpr grid_number derive_notch(detail::grid_number_like auto lower, detail::grid_number_like auto upper)
    {
      check_short_binary(lower);
      check_short_binary(upper);
      return detail::derived_notch(to_number(lower), to_number(upper));
    }

    // A floating-point limit is taken as its exact binary value, so 0.1 would derive a 2^-55 notch.
    // Past 1/1024 the literal almost surely meant a decimal:
    // reject it at compile time and point to the exact spellings.
    template <detail::grid_number_like T>
    static constexpr void check_short_binary([[maybe_unused]] T v)
    {
      if constexpr (std::floating_point<T>)
        if (std::is_constant_evaluated() && detail::grid_int{1024} < detail::grid_denominator(grid_number{v}))
          detail::constexpr_error<"float limit: write it as 0.1_q or give a notch {{lo, hi}, per<D>}; "
                                  "grid{lo, hi} derives a notch from a floating-point limit only down to "
                                  "1/1024 (0.1 is not 1/10 in binary)">();
    }

  public:
    // Whether a num may have this grid: validate's conditions as one value.
    [[nodiscard]] consteval bool valid() const
    {
      return Lower <= Upper && Notch >= 0 && interval().divides_evenly(Notch)
          && (MaxDenominator == 0 || (Notch == 0 && Lower != Upper))
          && (Notch != 0 || Lower == Upper || MaxDenominator != 0);
    }

    // The same, each condition with its message.
    template <auto G>
    static constexpr bool validate()
    {
      q::interval::validate<G.interval()>();
      // Decoding is Lower + raw·Notch: a negative notch would count downward.
      static_assert(G.Notch >= 0,
                    detail::diag_text{} << "grid: the notch must be non-negative (notch " << G.Notch << ")");
      // The values are Lower, Lower + Notch, …, Upper: the notch steps from Lower to Upper.
      // Lower need not be a multiple of the notch ({{0.5, 10.5}, 1} holds 0.5, 1.5, …).
      static_assert(G.interval().divides_evenly(G.Notch),
                    detail::diag_text{} << "grid: the notch must divide Upper − Lower evenly (notch " << G.Notch
                                        << ", Upper − Lower " << G.Upper - G.Lower << ")");
      static_assert(G.MaxDenominator == 0 || (G.Notch == 0 && G.Lower != G.Upper),
                    "grid: only a continuous grid carries a max_denominator");
      // A bound sizes every value's fraction, so + - * on it are exact and total.
      static_assert(G.Notch != 0 || G.Lower == G.Upper || G.MaxDenominator != 0,
                    "grid: a continuous grid (notch 0) needs a denominator bound - write {{lower, upper}, "
                    "max_denominator{D}}; an exact result whose fractions pass 1024 bits "
                    "has none - store an operand in a coarser grid first");

      return true;
    }

    // The steps of one notch from Lower to Upper, (Upper − Lower)/Notch:
    // the largest index, one less than the number of values.
    // Exact however large: with Upper = a/b, Lower = c/d and Notch = e/f it is (a·d − c·b)·f / (b·d·e),
    // exact on a valid grid. 0 for a continuous grid.
    [[nodiscard]] consteval detail::grid_int step_count() const
    {
      using detail::grid_numerator, detail::grid_denominator;
      if (Notch == 0)
        return detail::grid_int{0};
      const auto&            U{Upper};
      const auto&            L{Lower};
      const detail::grid_int num{(grid_numerator(U) * grid_denominator(L) - grid_numerator(L) * grid_denominator(U))
                                 * grid_denominator(Notch)};
      return num / (grid_denominator(U) * grid_denominator(L) * grid_numerator(Notch));
    }

    // Bits needed to hold every slot index 0..step_count().
    [[nodiscard]] consteval int slot_bits() const { return bit_width_of(step_count()); }

    // True when `v` is an *exact* slot: in the interval AND on a notch
    // (notch-0 grids store verbatim, so any in-range value qualifies).
    // Used to admit a single representable value (e.g. `0_q`) regardless of whole-range mapping.
    [[nodiscard]] constexpr bool representable(grid_number v) const noexcept
    {
      if (!includes(interval(), v))
        return false;
      if (Notch == 0)
        return MaxDenominator == 0 || !(detail::grid_numerator(MaxDenominator) < detail::grid_denominator(v));
      // (Without forming (v − Lower)/Notch: on a fine notch it may leave the 64-bit rational
      // although v lies on the lattice.)
      return detail::grid_same_lattice(v, Lower, Notch);
    }
    // A double exactly: one finer than 2^-62 fits no 64-bit rational store;
    // a big grid number past 64 bits exists only at compile time.
    template <std::floating_point T>
    [[nodiscard]] constexpr bool representable(T d) const noexcept
    {
      if (!includes(interval(), d))
        return false;
      if (detail::fits_rational(Lower) && detail::fits_rational(Upper)
          && detail::fits_rational(Notch))
      {
        if constexpr (detail::wide_float<T>)
          if (!detail::is_double_value(d)) // a long double with bits past the double's
          {
            bool       exact{false};
            const auto r    {detail::rational_of_wide_float(d, exact)};
            return exact && representable(grid_number{r});
          }
        if (!detail::abs_fraction_exact(static_cast<double>(d)))
          return false;
        return representable(grid_number{d});
      }
      // Big grid numbers: d as a transient fraction, which (unlike a big grid number) also exists at runtime.
      const auto f{detail::big::fraction_of_float(d)};
      if (Notch == 0)
        return MaxDenominator == 0 || detail::big::compare(f.Den, MaxDenominator.numerator().magnitude()) <= 0;
      return detail::big::same_lattice(f, detail::fraction_of(Lower), detail::fraction_of(Notch));
    }

    // Whether the lattice passes through 0: Lower is a multiple of the notch (every continuous grid is).
    // An unanchored grid such as {{0.5, 10.5}, 1} has its values offset from the multiples of the notch.
    [[nodiscard]] constexpr bool anchored() const { return detail::grid_divides_evenly(Lower, Notch); }

    // The largest number every value is an integer multiple of: gcd(Notch, Lower),
    // the notch on an anchored grid, finer on an unanchored one ({{0.5, 10.5}, 1}: 1/2).
    // 0 for a continuous grid.
    [[nodiscard]] consteval grid_number value_unit() const
    {
      if (Notch == 0 || anchored())
        return Notch;
      return gcd(Notch, Lower);
    }

    // operator== be default for structural type
    [[nodiscard]] constexpr bool operator==(const grid& rhs) const = default;
    [[nodiscard]] consteval grid operator-() const
    {
      grid g{-interval(), Notch};
      g.MaxDenominator = MaxDenominator;
      return g;
    }

    // (Raw → double decoding lives in `detail::as_double` (id/detail/storage.hpp):
    // the decode depends on the storage KIND, not the raw type's signedness:
    // a whole-number grid above 0 has an unsigned raw that IS the value.)
  };

  namespace detail
  {
    // Denominator bounds: every value of a grid is n/d with d ≤ den_bound and |n| ≤ num_bound.
    // A lattice bounds d by its value unit's denominator (the lcm of Lower's and the notch's),
    // a point by its own, a continuous grid by MaxDenominator; 0 is unbounded.
    // The bounds hold for unreduced fractions too, so an exact result can be sized from its operands' bounds.
    constexpr bool continuous_grid(const grid& g) { return g.Notch == 0 && g.Lower != g.Upper; }

    // Whether g's step count fits uint64: a builtin index (else g stores a wide one),
    // and that count as the builtin (0 when it does not fit).
    // Internal: the public counts are step_count_of<T> and step_t<T>, nums of any size.
    consteval bool max_index_representable(const grid& g)
    {
      return !(grid_int{std::numeric_limits<std::uint64_t>::max()} < g.step_count());
    }
    consteval std::uint64_t max_index(const grid& g)
    {
      return max_index_representable(g) ? static_cast<std::uint64_t>(g.step_count()) : std::uint64_t{0};
    }

    // Whether a num on g exists (grid::validate): a lattice, a point, or a continuous grid with a bound.
    // An exact result whose fractions would pass 1024 bits (detail::max_fraction_bits) has none.
    constexpr bool bounded_grid(const grid& g) { return !continuous_grid(g) || g.MaxDenominator != 0; }

    consteval grid_int den_bound(const grid& g)
    {
      if (continuous_grid(g))
        return grid_numerator(g.MaxDenominator);
      if (g.Notch == 0)
        return grid_denominator(g.Lower);
      // The value unit gcd(Lower, Notch) has denominator lcm(den Lower, den Notch).
      const grid_int a{grid_denominator(g.Lower)}, b{grid_denominator(g.Notch)};
      return a / gcd(a, b) * b;
    }

    // floor(max(|Lower|, |Upper|) · d): the largest numerator over denominator d.
    consteval grid_int num_bound(const interval& iv, const grid_int& d)
    {
      auto mag = [&](const grid_number& x) { return abs(grid_numerator(x)) * d / grid_denominator(x); };
      const grid_int a{mag(iv.Lower)}, b{mag(iv.Upper)};
      return a < b ? b : a;
    }
    consteval grid_int num_bound(const grid& g) { return num_bound(g.interval(), den_bound(g)); }

    // The result grid of an exact op whose values are continuous on `iv` with denominators ≤ d (0: unbounded).
    // The bound is kept while it can size a fraction within detail::max_fraction_bits;
    // else the grid is unbounded.
    consteval grid bounded_continuous(const interval& iv, grid_int d)
    {
      grid g{iv, grid_number{0}};
      if (d == grid_int{0} || iv.Lower == iv.Upper) // a point has its own denominator
        return g;
      // Each limit is a value of the result, but an operator's interval may be wider than the values it reaches:
      // cover the limits' denominators.
      d = std::max({d, grid_denominator(iv.Lower), grid_denominator(iv.Upper)});
      const grid_int n{num_bound(iv, d)};
      if (bit_width_of(n) + bit_width_of(d) > detail::max_fraction_bits)
        return g;
      g.MaxDenominator = grid_number{d};
      return g;
    }

    // The value index v/Notch of a double v rounded onto G by mode M,
    // the integer storage's rule (rounding_of; ties of `nearest` half away from zero).
    // G is anchored with a power-of-two notch whose values double holds (double_exact),
    // so v/Notch is exact and below 2^53 for every v in range.
    // G and M are template parameters so each store compiles to its own branch-free rounding.
    template <grid G, round_mode M>
    [[nodiscard]] constexpr std::int64_t snap_double_index(double v) noexcept
    {
      constexpr double   nd{static_cast<double>(G.Notch)};
      const double       q {v / nd};
      const std::int64_t t {static_cast<std::int64_t>(q)}; // toward zero
      const double       f {q - static_cast<double>(t)};   // exact, sign of q, |f| < 1
      if constexpr (M == round_mode::nearest)
        return t + (f >= 0.5) - (G.Lower < 0 && f <= -0.5);
      else if constexpr (M == round_mode::floor)
        return t - (f < 0);
      else if constexpr (M == round_mode::ceil)
        return t + (f > 0);
      else if constexpr (M == round_mode::half_even)
        return t + (f > 0.5 || (f == 0.5 && (t & 1))) - (f < -0.5 || (f == -0.5 && (t & 1)));
      else
        return t;
    }

    // Raw of a point grid (Lower == Upper): its value lives in the type, so the raw is empty.
    // It acts as index slot 0 (constructible from any index, converting to integer 0),
    // so the index-storage decode (Lower + raw·Notch) yields the point's value without special cases.
    // Declared [[no_unique_address]] in id,
    // a point member of another struct (also marked [[no_unique_address]]) takes no space.
    struct point_slot
    {
      constexpr point_slot() = default;
      template <typename T>
        requires std::is_arithmetic_v<T>
      constexpr point_slot(T) noexcept {}                                 // any index: the only slot
      constexpr point_slot(const rational&) noexcept {}                   // any value: the type holds it
      constexpr      operator std::int64_t() const noexcept { return 0; } // reads as index 0
      constexpr bool operator==(const point_slot&) const  = default;
      constexpr auto operator<=>(const point_slot&) const = default;
    };

    // Notch 1 from an integer Lower: the values are integers, so a raw can hold the value itself (value storage).
    // {{0.5, 10.5}, 1} has notch 1 but not integer values.
    constexpr bool unit_lattice(const grid& g) noexcept
    {
      return g.Notch == 1 && grid_denominator(g.Lower) == grid_int{1};
    }

    // Both endpoints lie in int64:
    // the signed value raw candidates (and every `trunc(endpoint)` constant) are only meaningful then.
    constexpr bool fits_int64(const interval& iv) noexcept
    {
      return iv.Lower >= rational{std::numeric_limits<std::int64_t>::min()}
          && iv.Upper <= rational{std::numeric_limits<std::int64_t>::max()};
    }

    // Storage is a function of the grid alone.
    // Order: point → empty point_slot; notch zero → an exact fraction (no integer index space);
    // more than 2^64 slots → a wide_int index;
    // a whole-number grid → its value where that costs no width (deduces_value);
    // otherwise the unsigned 0-based index.

    // Unsigned index raw for G's slots: a builtin up to 64 bits, else wide.
    template <grid G>
    using index_raw_for_t = int_for_bits_t<G.slot_bits(), false>;

    // The value raw of a whole-number grid above 0: unsigned, holding Upper.
    template <grid G>
    using value_uint_for_t = int_for_bits_t<bit_width_of(grid_numerator(G.Upper)), false>;

    // A whole-number grid stores the value itself where that is free:
    // below zero a signed value (within int64); from 0 the index is the value;
    // above 0 the value when its unsigned type is no wider than the index's
    // ({5, 100} stores 5..100 in a uint8_t, {200, 300} the index 0..100, as 300 needs 16 bits).
    template <grid G>
    inline constexpr bool deduces_value = []
    {
      if constexpr (G.Lower == G.Upper || !unit_lattice(G) || !max_index_representable(G))
        return false;
      else if constexpr (G.Lower < 0)
        return fits_int64(G.interval());
      else if constexpr (G.Lower == 0)
        return true;
      else if constexpr (!fits_int64(G.interval()))
        return false;
      else
        return sizeof(value_uint_for_t<G>) <= sizeof(index_raw_for_t<G>);
    }();

    // A continuous grid stores its value as an exact fraction: the 64-bit rational,
    // or past it a reduced fraction of K-limb integers, K sized from the bounds, so every value fits.
    template <grid G>
    inline constexpr bool bound_fits_rational =
      !(grid_int{std::numeric_limits<std::int64_t>::max()} < den_bound(G))
      && !(grid_int{std::numeric_limits<std::uint64_t>::max()} < num_bound(G));

    template <grid G>
    inline constexpr std::size_t continuous_limbs = []
    {
      const int n{bit_width_of(num_bound(G))}, d{bit_width_of(den_bound(G))};
      return limbs_for_bits((n < d ? d : n) + 1);
    }();
    template <grid G>
    using continuous_raw_t =
      std::conditional_t<bound_fits_rational<G>, detail::rational, wide_rational<continuous_limbs<G>>>;

    template <grid G>
    constexpr auto raw_for()
    {
      if constexpr (G.Lower == G.Upper)
        return point_slot{};
      else if constexpr (G.Notch == 0)
        return continuous_raw_t<G>{};
      else if constexpr (!deduces_value<G>)
        return index_raw_for_t<G>{};
      else if constexpr (G.Lower < 0)
        return int_for_bits_t<signed_value_bits(grid_numerator(G.Lower), grid_numerator(G.Upper)),
                              true>{};
      else if constexpr (G.Lower == 0)
        return index_raw_for_t<G>{};
      else
        return value_uint_for_t<G>{};
    }

    // The raw type of id<key{G, P}> (the policy plays no part).
    template <grid G>
    using raw_for_t = decltype(raw_for<G>());

    // A positive power of two (exact at any width).
    consteval bool is_pow2(const grid_int& v)
    {
      return grid_int{0} < v && v == (grid_int{1} << (bit_width_of(v) - 1));
    }

    // Dyadic grid: power-of-2 notch denominator and Lower denominator,
    // so every on-grid value is a binary fraction (a double when it fits double_exact).
    template <grid G>
    inline constexpr bool dyadic_grid =
      G.Notch != 0 && is_pow2(grid_denominator(G.Notch)) && is_pow2(grid_denominator(G.Lower));

    // Bits of |r · 2^f|: an integer on a dyadic grid, where r's denominator is a power of two dividing 2^f
    // (0 for r == 0).
    constexpr int scaled_numerator_bits(const grid_number& r, int f) noexcept
    {
      const grid_int n{grid_numerator(r)};
      if (n == grid_int{0})
        return 0;
      return bit_width_of(abs(n)) + f - (bit_width_of(grid_denominator(r)) - 1);
    }

    // `fp`-exactness of a dyadic grid: the IEEE-754 path equals the exact grid arithmetic
    // iff, at the coarsest-magnitude end, the value's ULP is no coarser than the notch.
    // Writing v = N·2^(−f) with f = log2(den(Notch)), that is |N| < 2^Digits (the significand)
    // AND f ≤ MaxF (notch ≥ the smallest normal, so no on-grid value is subnormal).
    // The overflow ceiling is unreachable once |N| < 2^Digits.
    template <grid G, int Digits, int MaxF>
    constexpr bool compute_fp_exact() noexcept
    {
      if constexpr (!dyadic_grid<G>)
        return false;
      else
      {
        // f: the finest power of two among the values,
        // the notch's, or Lower's on an unanchored grid ({{0.25, 4.25}, 1}: 2^-2).
        constexpr int f{bit_width_of(grid_denominator(G.value_unit())) - 1};
        return f <= MaxF && scaled_numerator_bits(G.Lower, f) <= Digits
            && scaled_numerator_bits(G.Upper, f) <= Digits;
      }
    }

    // double: 53-bit significand, notch at least 2^-1022: every value of G is a double.
    template <grid G>
    inline constexpr bool double_exact = compute_fp_exact<G, 53, 1022>();

    // The notch of a × b.
    // A product (La + i·Na)(Lb + j·Nb) differs from La·Lb by multiples of Na·Nb, Na·Lb and Nb·La;
    // on an anchored operand its term is already a multiple of Na·Nb, so only an unanchored operand adds one.
    // A point c (notch 0) scales the other lattice: the notch becomes N·|c|.
    consteval grid_number product_notch(const grid& a, const grid& b)
    {
      const bool  ap{a.Lower == a.Upper}, bp{b.Lower == b.Upper};
      grid_number n{((ap && !bp) ? abs(a.Lower) : a.Notch)
                    * ((bp && !ap) ? abs(b.Lower) : b.Notch)};
      if (ap || bp)
        return n;
      if (!b.anchored())
        n = gcd(n, a.Notch * b.Lower);
      if (!a.anchored())
        n = gcd(n, b.Notch * a.Lower);
      return n;
    }
  } // namespace detail

  // operator+ - * /: templates on G = grid, so no conversion reaches them,
  // and a num (which converts to its point grid) never lands here when its own operator is constrained away.
  template <std::same_as<grid> G>
  [[nodiscard]] consteval grid operator+(const G& lhs, const G& rhs)
  {
    // A continuous operand makes the sum continuous,
    // with denominators at most the product of the operands' bounds.
    // (A point, also notch 0, shifts the other lattice: gcd(0, n) = n is its notch.)
    if (detail::continuous_grid(lhs) || detail::continuous_grid(rhs))
      return detail::bounded_continuous(lhs.interval() + rhs.interval(),
                                        detail::den_bound(lhs) * detail::den_bound(rhs));
    return grid{lhs.interval() + rhs.interval(), gcd(lhs.Notch, rhs.Notch)};
  }

  template <std::same_as<grid> G>
  [[nodiscard]] consteval grid operator-(const G& lhs, const G& rhs)
  {
    return operator+(lhs, -rhs);
  }

  template <std::same_as<grid> G>
  [[nodiscard]] consteval grid operator*(const G& lhs, const G& rhs)
  {
    // A point operand c (notch 0) scales the other lattice exactly: its notch becomes N·|c|,
    // so `x * detail::point_v<c>` keeps integer storage instead of turning continuous.
    // A continuous product bounds its denominators by the product of the operands' bounds.
    const interval    i{lhs.interval() * rhs.interval()};
    const grid_number n{detail::product_notch(lhs, rhs)};
    if (n == 0 && i.Lower != i.Upper)
      return detail::bounded_continuous(i, detail::den_bound(lhs) * detail::den_bound(rhs));
    return grid{i, n};
  }

  template <std::same_as<grid> G>
  [[nodiscard]] consteval std::expected<grid, error> operator/(const G& lhs, const G& rhs)
  {
    const interval& r{rhs.interval()};
    // A nonzero point divisor c scales the other lattice exactly, as in operator*:
    // its notch becomes N/|c|, so `x / detail::point_v<c>` keeps integer storage instead of turning continuous.
    if (r.Lower == r.Upper && r.Lower != 0 && lhs.Notch != 0)
      return grid{*(lhs.interval() / r), lhs.Notch / abs(r.Lower)};
    // Any other quotient is continuous: x = p/a over y = r/b is p·b/(a·r),
    // so its denominators stay within den_bound(lhs)·num_bound(rhs).
    const detail::grid_int qd{detail::den_bound(lhs) * detail::num_bound(rhs)};
    auto continuous = [&](const interval& i) { return detail::bounded_continuous(i, qd); };
    if (!includes(r, 0))
      return continuous(*(lhs.interval() / r));
    if (r.Lower == 0 && r.Upper == 0)
      return std::unexpected{error::division_by_zero};

    // The divisor interval holds 0: `step` bounds the nonzero divisor magnitudes from below,
    // splitting it into positive [step, Upper] and negative [Lower, −step];
    // with both present the result is their union.
    // Every lattice value is a multiple of the value unit (the notch when anchored, finer when not:
    // {{-1.5, 1.5}, 1} holds ±0.5), and a bounded continuous value p/q has q ≤ MaxDenominator.
    // An unbounded continuous divisor comes arbitrarily close to zero: no bounded quotient.
    if (rhs.Notch == 0 && rhs.MaxDenominator == 0)
      return std::unexpected{error::overflow};
    const grid_number step{rhs.Notch != 0 ? rhs.value_unit() : 1 / rhs.MaxDenominator};
    const interval    pos{step, r.Upper}, neg{r.Lower, -step};
    auto over = [&](const interval& part) { return *(lhs.interval() / part); }; // zero-free: no error
    if (0 < r.Upper && 0 > r.Lower)
      return continuous(detail::interval_hull(over(pos), over(neg)));
    return continuous(over(0 < r.Upper ? pos : neg));
  }

  namespace detail
  {
    // Whether a / b has a result type:
    // the divisor is not the point 0, and the quotient's fractions stay within max_fraction_bits.
    consteval bool grid_quotient_fits(const grid& a, const grid& b)
    {
      const auto q{a / b};
      return q.has_value() && bounded_grid(*q);
    }
  } // namespace detail

  // hull: the smallest grid that represents every value of both operands exactly:
  // interval hull + notch gcd, refined by the offset between the two lattices when they do not line up
  // ({{0, 2}, 1} and {{0.5, 1.5}, 1} hull to notch 1/2).
  // A continuous operand (Notch 0) makes the hull continuous.
  [[nodiscard]] consteval grid hull(const grid& lhs, const grid& rhs)
  {
    const interval iv{detail::interval_hull(lhs.interval(), rhs.interval())};
    // A continuous operand makes the hull continuous, bounded by the larger bound (unbounded if either is);
    // a point (also notch 0) joins the other lattice through the offset between them.
    if (detail::continuous_grid(lhs) || detail::continuous_grid(rhs))
    {
      const detail::grid_int a{detail::den_bound(lhs)}, b{detail::den_bound(rhs)};
      return detail::bounded_continuous(iv,
                                        a == detail::grid_int{0} || b == detail::grid_int{0} ? a * b
                                      : a < b                                                ? b
                                                                                             : a);
    }
    grid_number n{gcd(lhs.Notch, rhs.Notch)};
    if (n == 0 || !detail::grid_same_lattice(lhs.Lower, rhs.Lower, n))
      n = gcd(n, rhs.Lower - lhs.Lower);
    return grid{iv, n};
  }
} // namespace q

#endif // LIBQ_ID_GRID_HPP
