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
  // grid: an interval split into steps of a notch, a structural type. The notch divides the interval;
  // notch 0 means continuous, with a bound on the denominators.
  // Its + - * / infer the result grids: every num operator computes its result's grid here,
  // so that it holds every value.
  // Also here: bounds (open limits), max_denominator, and raw_for, the storage a grid gets.

  // A grid corner: a number, or anything that converts to the 64-bit rational, such as a num.
  namespace detail
  {
    template <typename T>
    concept grid_number_like = std::convertible_to<T, grid_number>;
  } // namespace detail

  // Which limits of a grid are values. A grid is always stored closed: an open limit moves in
  // by one notch at construction, so {0, 360, bounds::half_open} is the grid {0, 359}, the same type.
  enum class bounds : unsigned char
  {
    closed,    // [Lower, Upper], the default
    half_open, // [Lower, Upper): the last value is Upper − Notch
    open,      // (Lower, Upper): Lower + Notch .. Upper − Notch
  };

  namespace detail
  {
    // The largest fraction (numerator and denominator bits) that a continuous grid's bound may size.
    // Past it the bound is dropped, and no num has the grid (grid::validate),
    // so the operation that forms it is deleted. Fixed, so that every translation unit forms the same types.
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

  // A continuous grid's bound, id<"[0..1] <1000>">:
  // the result type of an exact operation knows how large its fractions get.
  struct max_denominator
  {
    grid_number Value;
    constexpr explicit max_denominator(detail::grid_number_like auto v) : Value{grid_number{v}} {}
    constexpr explicit max_denominator(const grid_number& v) : Value{v} {}
  };

  // The limits are members of their own, not an interval, so that a grid's type reads shorter.
  struct grid
  {
    grid_number Lower;
    grid_number Upper;
    grid_number Notch;
    // A continuous grid's bound on its values' denominators; 0 is unbounded, which a num does not take.
    // Always 0 on a notched or point grid, so that a set of values has one grid.
    grid_number MaxDenominator{0};

    grid() = default;
    // The corners take any type that converts to rational, so a num can be one. They stay *templates*
    // because a braced `{lo, hi}` cannot deduce one, so `grid{{lo, hi}, notch}` picks `grid(interval, …)` below.
    // The conversion is resolved at the call, so this header does not depend on `id`.
    constexpr grid(detail::grid_number_like auto lower,
                   detail::grid_number_like auto upper,
                   detail::grid_number_like auto notch)
      : grid{q::interval{to_number(lower), to_number(upper)}, to_number(notch)} {}
    // Two limits: the notch is gcd(1, Lower, Upper), the coarsest step 1/k that keeps every integer and both limits.
    // Integer limits give 1; {0.5, 10} gives 1/2; {-1.2_q, 0.6_q} gives 1/5.
    constexpr grid(detail::grid_number_like auto lower, detail::grid_number_like auto upper)
      : grid{q::interval{to_number(lower), to_number(upper)}, derive_notch(lower, upper)} {}
    constexpr grid(detail::grid_number_like auto lower)
      : grid{q::interval{to_number(lower), to_number(lower)}, grid_number{0}} {}
    constexpr grid(q::interval val, grid_number notch) : Lower{val.Lower}, Upper{val.Upper}, Notch{notch} {}
    // The same with open limits: {{0, 64}, per<16>, bounds::half_open} is {{0, 63.9375}, per<16>}.
    // A derived notch comes from the limits as written.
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

    // The limits as an interval (a value: set Lower and Upper to change them).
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

    // Moves iv's open limits in by one notch. (By name: the grid-number operators are consteval.)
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

    // A floating-point limit is its exact binary value, so 0.1 would derive a notch of 2^-55.
    // Past 1/1024 the author almost surely meant a decimal: reject it and point to the exact spellings.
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
    // Whether a num may have this grid: validate's conditions as one value, which is cheap to check.
    [[nodiscard]] constexpr bool valid() const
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
      // Lower need not be a multiple of the notch: {{0.5, 10.5}, 1} holds 0.5, 1.5, …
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

    // (Upper − Lower)/Notch: the largest index, one less than the number of values, exact however large;
    // 0 for a continuous grid.
    [[nodiscard]] consteval detail::grid_int step_count() const;

    // Bits needed to hold every slot index 0..step_count().
    [[nodiscard]] consteval int slot_bits() const;

    // Whether `v` is a value of the grid.
    [[nodiscard]] constexpr bool representable(grid_number v) const noexcept
    {
      if (!includes(interval(), v))
        return false;
      if (Notch == 0)
        return MaxDenominator == 0 || !(detail::grid_numerator(MaxDenominator) < detail::grid_denominator(v));
      // (Without forming (v − Lower)/Notch, which may leave the 64-bit rational.)
      return detail::grid_same_lattice(v, Lower, Notch);
    }
    // A double exactly: one finer than 2^-62 fits no 64-bit rational.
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
      // Big grid numbers: d as a transient fraction, which also exists at run time.
      const auto f{detail::big::fraction_of_float(d)};
      if (Notch == 0)
        return MaxDenominator == 0 || detail::big::compare(f.Den, MaxDenominator.numerator().magnitude()) <= 0;
      return detail::big::same_lattice(f, detail::fraction_of(Lower), detail::fraction_of(Notch));
    }

    // Whether the lattice passes through 0: Lower is a multiple of the notch (every continuous grid is anchored).
    [[nodiscard]] constexpr bool anchored() const { return detail::grid_divides_evenly(Lower, Notch); }

    // The largest number that divides every value: gcd(Notch, Lower), the notch on an anchored grid,
    // 1/2 for {{0.5, 10.5}, 1}. 0 for a continuous grid.
    [[nodiscard]] consteval grid_number value_unit() const;

    [[nodiscard]] constexpr bool operator==(const grid& rhs) const = default;
    [[nodiscard]] consteval grid operator-() const;

    // (Raw → double: `detail::as_double`, id/detail/storage.hpp. It depends on the storage,
    // not on the raw's signedness: a whole-number grid above 0 has an unsigned raw that IS the value.)
  };

  // The formulas of the grids, by name: the operators below and the members are consteval, so that a program forms a grid
  // at compile time only, while these also run for <q/dynid.hpp>.
  namespace detail
  {
    // With Upper = a/b, Lower = c/d and Notch = e/f it is (a·d − c·b)·f / (b·d·e).
    constexpr grid_int step_count_of_grid(const grid& g)
    {
      if (g.Notch == 0)
        return grid_int{0};
      const grid_int ud{grid_denominator(g.Upper)}, ld{grid_denominator(g.Lower)};
      const grid_int span{grid_int::sub(grid_int::mul(grid_numerator(g.Upper), ld),
                                        grid_int::mul(grid_numerator(g.Lower), ud))};
      return grid_int::quot(grid_int::mul(span, grid_denominator(g.Notch)),
                            grid_int::mul(grid_int::mul(ud, ld), grid_numerator(g.Notch)));
    }
    constexpr grid_number value_unit_of(const grid& g)
    {
      return g.Notch == 0 || g.anchored() ? g.Notch : gcd(g.Notch, g.Lower);
    }
    constexpr grid grid_negated(const grid& g)
    {
      grid n{interval::neg(g.interval()), g.Notch};
      n.MaxDenominator = g.MaxDenominator;
      return n;
    }
  } // namespace detail

  consteval detail::grid_int grid::step_count() const { return detail::step_count_of_grid(*this); }
  consteval int              grid::slot_bits() const { return bit_width_of(step_count()); }
  consteval grid_number      grid::value_unit() const { return detail::value_unit_of(*this); }
  consteval grid             grid::operator-() const { return detail::grid_negated(*this); }

  namespace detail
  {
    // Every value of a grid is n/d with d ≤ den_bound and |n| ≤ num_bound.
    // d is the denominator of a lattice's value unit, of a point itself, or a continuous grid's MaxDenominator;
    // 0 is unbounded. The bounds hold for unreduced fractions too, so they size an exact result.
    constexpr bool continuous_grid(const grid& g) { return g.Notch == 0 && g.Lower != g.Upper; }

    // Whether g's step count fits uint64, a builtin index, and that count (0 when it does not fit).
    consteval bool max_index_representable(const grid& g)
    {
      return !(grid_int{std::numeric_limits<std::uint64_t>::max()} < g.step_count());
    }
    consteval std::uint64_t max_index(const grid& g)
    {
      return max_index_representable(g) ? static_cast<std::uint64_t>(g.step_count()) : std::uint64_t{0};
    }

    // Whether a num on g exists: a lattice, a point, or a continuous grid with a bound.
    constexpr bool bounded_grid(const grid& g) { return !continuous_grid(g) || g.MaxDenominator != 0; }

    constexpr grid_int den_bound(const grid& g)
    {
      if (continuous_grid(g))
        return grid_numerator(g.MaxDenominator);
      if (g.Notch == 0)
        return grid_denominator(g.Lower);
      // The value unit gcd(Lower, Notch) has denominator lcm(den Lower, den Notch).
      const grid_int a{grid_denominator(g.Lower)}, b{grid_denominator(g.Notch)};
      return grid_int::mul(grid_int::quot(a, gcd(a, b)), b);
    }

    // floor(max(|Lower|, |Upper|) · d): the largest numerator over denominator d.
    constexpr grid_int num_bound(const interval& iv, const grid_int& d)
    {
      auto mag = [&](const grid_number& x)
      {
        return grid_int::quot(grid_int::mul(abs(grid_numerator(x)), d), grid_denominator(x));
      };
      const grid_int a{mag(iv.Lower)}, b{mag(iv.Upper)};
      return a < b ? b : a;
    }
    constexpr grid_int num_bound(const grid& g) { return num_bound(g.interval(), den_bound(g)); }

    // The result grid of an exact op whose values are continuous on `iv` with denominators ≤ d (0: unbounded).
    // The bound is kept while its fractions stay within detail::max_fraction_bits.
    constexpr grid bounded_continuous(const interval& iv, grid_int d)
    {
      grid g{iv, grid_number{0}};
      if (d == grid_int{0} || iv.Lower == iv.Upper) // a point has its own denominator
        return g;
      // The limits are values of the result too: cover their denominators.
      d = std::max({d, grid_denominator(iv.Lower), grid_denominator(iv.Upper)});
      const grid_int n{num_bound(iv, d)};
      if (bit_width_of(n) + bit_width_of(d) > detail::max_fraction_bits)
        return g;
      g.MaxDenominator = grid_number{d};
      return g;
    }

    // The value index v/Notch of a double v, rounded onto G by mode M.
    // G is anchored with a power-of-two notch whose values double holds, so v/Notch is exact and below 2^53.
    // G and M are template parameters, so each store compiles to its own branch-free rounding.
    template <grid G, round_mode M>
    [[nodiscard]] constexpr std::int64_t snap_double_index(double v) noexcept
    {
      constexpr double   nd{static_cast<double>(G.Notch)};
      const double       q{v / nd};
      const std::int64_t t{static_cast<std::int64_t>(q)}; // toward zero
      // The rest, exact, of v's sign, |f| < 1. (Past a notch of 1 the least doubles have no quotient: v / nd is 0.)
      const double f{G.Notch > 1 && q == 0 && v != 0 ? (v < 0 ? -0x1p-54 : 0x1p-54) : q - static_cast<double>(t)};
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

    // The raw of a point (Lower == Upper): empty, since the value is in the type.
    // It reads as index 0, so Lower + raw·Notch gives the value without a special case.
    // id marks it [[no_unique_address]]; mark a point member of your own the same, and it takes no space.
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

    // Notch 1 from an integer Lower: the values are integers, so a raw can hold the value itself.
    constexpr bool unit_lattice(const grid& g) noexcept
    {
      return g.Notch == 1 && grid_denominator(g.Lower) == grid_int{1};
    }

    // Both limits lie in int64: only then is a signed value raw possible.
    constexpr bool fits_int64(const interval& iv) noexcept
    {
      return iv.Lower >= rational{std::numeric_limits<std::int64_t>::min()}
          && iv.Upper <= rational{std::numeric_limits<std::int64_t>::max()};
    }

    // Storage is a function of the grid alone, in this order: a point is empty;
    // a continuous grid is an exact fraction; more than 2^64 slots are a wide_int index;
    // whole numbers, and a lattice through 0 with values below it, are value/Notch where that costs no width
    // (raw_counts_from_zero): the value itself, or the pattern of a signed Q format; else the 0-based index.

    // Unsigned index raw for G's slots: a builtin up to 64 bits, else wide.
    template <grid G>
    using index_raw_for_t = int_for_bits_t<G.slot_bits(), false>;

    // The limits as multiples of the notch, on a lattice through 0.
    template <grid G>
    inline constexpr interval multiples{G.Lower / G.Notch, G.Upper / G.Notch};

    // The raw of value/Notch: signed below 0, else unsigned.
    template <grid G>
    using multiple_raw_t =
      std::conditional_t<(G.Lower < 0),
                         int_for_bits_t<signed_value_bits(grid_numerator(multiples<G>.Lower),
                                                          grid_numerator(multiples<G>.Upper)), true>,
                         int_for_bits_t<bit_width_of(grid_numerator(multiples<G>.Upper)), false>>;

    // Whether a lattice's raw is value/Notch, not the index from Lower.
    //   whole numbers: always when some are below 0, else where the type is no wider than the index's
    //     ({5, 100} stores 5..100 in a uint8_t, {200, 300} the index 0..100);
    //   another notch: below 0, where the type is no wider, so [-1..1) in steps of 1/32768 is a Q15 in an int16_t.
    template <grid G>
    inline constexpr bool raw_counts_from_zero = []
    {
      if constexpr (G.Lower == G.Upper || G.Notch == 0 || !max_index_representable(G))
        return false;
      else if constexpr (G.Lower == 0)
        return G.Notch == 1;
      else if constexpr (!G.anchored() || !fits_int64(multiples<G>))
        return false;
      else if constexpr (G.Notch == 1 && G.Lower < 0)
        return true;
      else if constexpr (G.Notch != 1 && G.Lower > 0)
        return false; // (codes that count from an offset, as sensors send them)
      else
        return sizeof(multiple_raw_t<G>) <= sizeof(index_raw_for_t<G>);
    }();

    // A continuous grid stores an exact fraction: the 64-bit rational, or past it a reduced fraction
    // of K-limb integers, K sized from the bounds.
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
      else if constexpr (!raw_counts_from_zero<G> || G.Lower == 0)
        return index_raw_for_t<G>{};
      else
        return multiple_raw_t<G>{};
    }

    // The raw type of id<key{G, P}> (the policy plays no part).
    template <grid G>
    using raw_for_t = decltype(raw_for<G>());

    // A positive power of two (exact at any width).
    consteval bool is_pow2(const grid_int& v)
    {
      return grid_int{0} < v && v == (grid_int{1} << (bit_width_of(v) - 1));
    }

    // Dyadic: the notch and Lower have power-of-two denominators, so every value is a binary fraction.
    template <grid G>
    inline constexpr bool dyadic_grid =
      G.Notch != 0 && is_pow2(grid_denominator(G.Notch)) && is_pow2(grid_denominator(G.Lower));

    // Bits of |r · 2^f|, an integer on a dyadic grid (0 for r == 0).
    constexpr int scaled_numerator_bits(const grid_number& r, int f) noexcept
    {
      const grid_int n{grid_numerator(r)};
      if (n == grid_int{0})
        return 0;
      return bit_width_of(abs(n)) + f - (bit_width_of(grid_denominator(r)) - 1);
    }

    // Whether a floating-point type holds every value of a dyadic grid. With v = N·2^(−f), f = log2(den(Notch)):
    // |N| < 2^Digits (the significand) and f ≤ MaxF (no value is subnormal).
    template <grid G, int Digits, int MaxF>
    constexpr bool compute_fp_exact() noexcept
    {
      if constexpr (!dyadic_grid<G>)
        return false;
      else
      {
        // f: the finest power of two among the values, Lower's on an unanchored grid ({{0.25, 4.25}, 1}: 2^-2).
        constexpr int f{bit_width_of(grid_denominator(G.value_unit())) - 1};
        return f <= MaxF && scaled_numerator_bits(G.Lower, f) <= Digits
            && scaled_numerator_bits(G.Upper, f) <= Digits;
      }
    }

    // double: 53-bit significand, notch at least 2^-1022: every value of G is a double.
    template <grid G>
    inline constexpr bool double_exact = compute_fp_exact<G, 53, 1022>();

    // The notch of a × b. A product (La + i·Na)(Lb + j·Nb) differs from La·Lb by multiples of Na·Nb, Na·Lb and Nb·La;
    // an anchored operand's term is already a multiple of Na·Nb. A point c scales the other lattice: N·|c|.
    constexpr grid_number product_notch(const grid& a, const grid& b)
    {
      const bool  ap{a.Lower == a.Upper}, bp{b.Lower == b.Upper};
      grid_number n{grid_number::mul((ap && !bp) ? abs(a.Lower) : a.Notch, (bp && !ap) ? abs(b.Lower) : b.Notch)};
      if (ap || bp)
        return n;
      if (!b.anchored())
        n = gcd(n, grid_number::mul(a.Notch, b.Lower));
      if (!a.anchored())
        n = gcd(n, grid_number::mul(b.Notch, a.Lower));
      return n;
    }

    // The grid of a + b.
    constexpr grid grid_sum(const grid& a, const grid& b)
    {
      // A continuous operand makes the sum continuous, with denominators at most the product of the bounds.
      // (A point, also notch 0, only shifts the other lattice.)
      const interval i{interval::add(a.interval(), b.interval())};
      if (continuous_grid(a) || continuous_grid(b))
        return bounded_continuous(i, grid_int::mul(den_bound(a), den_bound(b)));
      return grid{i, gcd(a.Notch, b.Notch)};
    }

    // The grid of a · b.
    constexpr grid grid_product(const grid& a, const grid& b)
    {
      // A point operand c scales the other lattice exactly, to the notch N·|c|, which keeps integer storage.
      const interval    i{interval::mul(a.interval(), b.interval())};
      const grid_number n{product_notch(a, b)};
      if (n == 0 && i.Lower != i.Upper)
        return bounded_continuous(i, grid_int::mul(den_bound(a), den_bound(b)));
      return grid{i, n};
    }

    // The bound on the denominators of a / b in lowest terms.
    // Between multiples i·u of a's unit u and j·v of b's unit v it is (i/j)·(u/v): at most den(u/v)·max|j|,
    // so two values on one notch give at most the divisor's index.
    // Otherwise p/a over r/b is p·b/(a·r), at most den_bound(a)·num_bound(b).
    constexpr grid_int quotient_den_bound(const grid& a, const grid& b)
    {
      // What every value is a multiple of: the value unit, |c| for a point c, 0 for none.
      const auto unit = [](const grid& g) { return g.Lower == g.Upper ? abs(g.Lower) : value_unit_of(g); };
      const grid_number u{unit(a)}, v{unit(b)};
      if (u == 0 || v == 0)
        return grid_int::mul(den_bound(a), num_bound(b));
      const grid_number lo{grid_number::div(abs(b.Lower), v)}, hi{grid_number::div(abs(b.Upper), v)}; // the indices j
      return grid_int::mul(grid_denominator(grid_number::div(u, v)), grid_numerator(lo < hi ? hi : lo));
    }

    // The grid of a / b.
    constexpr std::expected<grid, error> grid_quotient(const grid& a, const grid& b)
    {
      const interval l{a.interval()}, r{b.interval()};
      // A nonzero point divisor c scales the lattice: N/|c|.
      if (r.Lower == r.Upper && r.Lower != 0 && a.Notch != 0)
        return grid{interval::div(l, r), grid_number::div(a.Notch, abs(r.Lower))};
      // Any other quotient is continuous, its denominators within quotient_den_bound.
      const grid_int qd{quotient_den_bound(a, b)};
      auto continuous = [&](const interval& i) { return bounded_continuous(i, qd); };
      if (!includes(r, 0))
        return continuous(interval::div(l, r));
      if (r.Lower == 0 && r.Upper == 0)
        return std::unexpected{error::division_by_zero};

      // The divisor's interval holds 0. `step` bounds the nonzero divisors from below, which splits it into
      // [step, Upper] and [Lower, −step]; the result is the union of both quotients. The step is the value unit,
      // or 1/MaxDenominator. An unbounded continuous divisor comes arbitrarily close to 0: no quotient.
      if (b.Notch == 0 && b.MaxDenominator == 0)
        return std::unexpected{error::overflow};
      const grid_number step{b.Notch != 0 ? value_unit_of(b) : grid_number::div(grid_number{1}, b.MaxDenominator)};
      const interval    pos{step, r.Upper}, neg{r.Lower, grid_number::neg(step)};
      if (0 < r.Upper && 0 > r.Lower)
        return continuous(interval_hull(interval::div(l, pos), interval::div(l, neg)));
      return continuous(interval::div(l, 0 < r.Upper ? pos : neg));
    }

    constexpr grid grid_hull(const grid& a, const grid& b)
    {
      const interval iv{interval_hull(a.interval(), b.interval())};
      // A continuous operand makes the hull continuous, with the larger bound;
      // a point joins the other lattice through its offset.
      if (continuous_grid(a) || continuous_grid(b))
      {
        const grid_int x{den_bound(a)}, y{den_bound(b)};
        return bounded_continuous(iv, x.is_zero() || y.is_zero() ? grid_int{0} : x < y ? y : x);
      }
      grid_number n{gcd(a.Notch, b.Notch)};
      if (n == 0 || !grid_same_lattice(a.Lower, b.Lower, n))
        n = gcd(n, grid_number::sub(b.Lower, a.Lower));
      return grid{iv, n};
    }
  } // namespace detail

  // Templates on G = grid, so that no conversion reaches them and a num never lands here
  // when its own operator is constrained away.
  template <std::same_as<grid> G>
  [[nodiscard]] consteval grid operator+(const G& lhs, const G& rhs)
  {
    return detail::grid_sum(lhs, rhs);
  }
  template <std::same_as<grid> G>
  [[nodiscard]] consteval grid operator-(const G& lhs, const G& rhs)
  {
    return detail::grid_sum(lhs, -rhs);
  }
  template <std::same_as<grid> G>
  [[nodiscard]] consteval grid operator*(const G& lhs, const G& rhs)
  {
    return detail::grid_product(lhs, rhs);
  }
  template <std::same_as<grid> G>
  [[nodiscard]] consteval std::expected<grid, error> operator/(const G& lhs, const G& rhs)
  {
    return detail::grid_quotient(lhs, rhs);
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

  // hull: the smallest grid that holds every value of both operands: the interval hull on the gcd of the notches,
  // refined by the offset between two lattices that do not line up ({{0, 2}, 1} and {{0.5, 1.5}, 1} give notch 1/2).
  [[nodiscard]] consteval grid hull(const grid& lhs, const grid& rhs) { return detail::grid_hull(lhs, rhs); }
} // namespace q

#endif // LIBQ_ID_GRID_HPP
