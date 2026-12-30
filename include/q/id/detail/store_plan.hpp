// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_STORE_PLAN_HPP
#define LIBQ_ID_DETAIL_STORE_PLAN_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/float_bits.hpp>
#include <q/id/detail/rounding.hpp>
#include <q/id/detail/storage.hpp>
#include <q/id/grid.hpp>
#include <q/id/policy_flag.hpp>

#include <algorithm>
#include <bit>
#include <cstdint>
#include <limits>

// How a store works, as a value: a plain function reads the target's grid and flags and says which kernel stores,
// with its factors and limits, and whether that kernel decides every source. The kernels are plain functions too:
// they take the plan, not the type, so one kernel serves every type and a constant plan folds into it.
// What a kernel leaves open takes the exact store (assign_exact.hpp).
namespace q::detail
{
  // How a store went. The caller has the policy and the hook, and reports.
  enum class store_status : std::uint8_t
  {
    ok,
    clamped,   // stored too, but a hook wants to hear of it
    folded,
    open,      // not decided here: the exact store
    overflow,  // past the limits of a checked target
    off_notch, // between two values, without a rounding mode
    not_finite
  };
  constexpr error error_of(store_status s) noexcept
  {
    return s == store_status::overflow  ? error::overflow
         : s == store_status::off_notch ? error::rounding_error
                                        : error::not_finite;
  }
  // (16 bytes, which a function out of line returns in registers: more would go through the stack
  // and turn on its protector in every store.)
  struct decided_raw
  {
    std::int64_t Raw;
    store_status Status;
  };
  struct planned_raw : decided_raw
  {
    std::int64_t Carry = 0; // of a fold, in periods
  };

  // The lattice of a target and what its flags ask for, the same for every kind of source.
  struct lattice_plan
  {
    bool         Every;    // the kernel decides every source
    bool         Rounds;   // else a value between two notches is an error, or cut off where nothing is checked
    bool         Checked;
    bool         Clamps;
    bool         Wraps;
    bool         Hooked;   // an on_clamp or on_wrap hears of a value past the limits
    bool         Bounded;  // the numbers below lie within 2^62, so that sums of two fit int64
    bool         Odd;      // the value index of raw 0 is odd
    round_mode   Mode;
    std::int64_t K, S, M;  // value = (raw·S + M)/K (M modulo 2^64 where it is not Bounded)
    std::int64_t First;    // the limits as raws
    std::int64_t Last;
  };

  // hooked: an on_clamp or on_wrap is there. zero_raws: g's raw counts from 0, not from Lower (raw_counts_from_zero).
  // S is 0 where g is no lattice of 64-bit raws, or its numerators pass 64 bits.
  consteval lattice_plan plan_lattice(const grid& g, policy_flag f, bool hooked, bool zero_raws)
  {
    lattice_plan p{};
    if (g.Notch == 0 || g.Lower == g.Upper || !max_index_representable(g))
      return p;
    const grid_int most{std::numeric_limits<std::int64_t>::max()}, limit{grid_int{1} << 62};
    const grid_int k{den_bound(g)}, s{grid_numerator(g.Notch) * (k / grid_denominator(g.Notch))};
    const grid_int m{grid_numerator(g.Lower) * (k / grid_denominator(g.Lower))};
    const grid_int first{zero_raws ? m / s : grid_int{0}}, last{first + g.step_count()};
    if (most < k || most < s || (g.step_count() * s).bit_width() > 64)
      return p;
    p.Rounds  = has_flag(f, snap);
    p.Checked = is_checked(f);
    p.Clamps  = has_flag(f, clamp);
    p.Wraps   = has_flag(f, wrap);
    p.Hooked  = hooked;
    p.Bounded = num_bound(g) < limit && k < limit && abs(first) < limit && abs(last) < limit;
    p.Mode    = rounding_of(f);
    p.K       = static_cast<std::int64_t>(k);
    p.S       = static_cast<std::int64_t>(s);
    p.M       = static_cast<std::int64_t>((m - first * s).truncate_to<std::uint64_t>());
    p.First   = static_cast<std::int64_t>(first.truncate_to<std::uint64_t>());
    p.Last    = static_cast<std::int64_t>(last.truncate_to<std::uint64_t>());
    p.Odd     = ((floor_quotient(g.Lower, g.Notch) - first).truncate_to<std::uint64_t>() & 1) != 0;
    // (A far value that wraps has no carry in 64 bits for a hook.)
    p.Every   = (p.Clamps && !hooked) || (p.Bounded && has_native_int128 && !(p.Wraps && hooked));
    return p;
  }

  // The kernels for a double, the first that fits.
  enum class double_kernel : std::uint8_t
  {
    none,
    binary,  // a power-of-two notch through 0 whose values double holds: v/Notch is exact
    lattice, // values n/K with n below 2^51, 2^62 for a power-of-two K: v·K as a product and its error
    fine     // a notch 1/K past that, the value indices within int64: v·K in 128 bits
  };

  struct double_plan : lattice_plan
  {
    double_kernel Kernel;
    bool          Exact;   // K is a power of two, so v·K has no error
    bool          Narrow;  // every value index within 30 bits
    double        Lowest;  // the outermost doubles within the limits
    double        Highest;
    double        Below;   // the outermost doubles within a notch of the limits: past them no rounding comes back in
    double        Above;
    double        Reach;   // a kernel takes every |v| below it that wraps
    double        Notch;
  };

  // The double nearest a limit from inside, so that d ≤ Upper is d ≤ that double (upper), and d ≥ Lower likewise.
  consteval double double_within(const grid_number& limit, bool upper)
  {
    const double d{static_cast<double>(limit)};
    if (upper ? !(limit < grid_number{d}) : !(grid_number{d} < limit))
      return d;
    // One step towards the inside: the magnitude shrinks where upper and positive agree.
    const auto bits{std::bit_cast<std::int64_t>(d)};
    return std::bit_cast<double>(upper == (d > 0) ? bits - 1 : bits + 1);
  }

  consteval double_plan plan_double(const grid& g, policy_flag f, bool hooked, bool zero_raws)
  {
    double_plan p{};
    static_cast<lattice_plan&>(p) = plan_lattice(g, f, hooked, zero_raws);
    if (p.S == 0)
      return p;
    const grid_int most{num_bound(g) + den_bound(g) * grid_int{2}}; // above every numerator, and the next integers'
    const bool     pow2{std::has_single_bit(static_cast<std::uint64_t>(p.K))}, anchored{g.anchored()};
    if (anchored && pow2 && std::has_single_bit(static_cast<std::uint64_t>(p.S)) && fp_exact(g, 53, 1022))
      p.Kernel = double_kernel::binary;
    else if (most < (grid_int{1} << (pow2 ? 62 : 51)))
      p.Kernel = double_kernel::lattice;
    else if (has_native_int128 && anchored && p.S == 1 && num_bound(g).bit_width() <= 63)
      p.Kernel = double_kernel::fine;
    else
      return p;

    p.Exact   = pow2;
    p.Lowest  = double_within(g.Lower, false);
    p.Highest = double_within(g.Upper, true);
    p.Below   = double_within(g.Lower - g.Notch, false);
    p.Above   = double_within(g.Upper + g.Notch, true);
    p.Notch   = static_cast<double>(g.Notch);
    const grid_int index{floor_quotient(g.Lower, g.Notch)}; // of the first raw
    p.Narrow = signed_value_bits({index, index + g.step_count()}) <= 30;
    // (Below the reach the numerators or the value indices of a kernel stay within 2^62.)
    if (p.Bounded)
    {
      const double k{static_cast<double>(p.K)};
      p.Reach = p.Kernel == double_kernel::binary           ? ldexp(p.Notch, 61) // (∞ past the range: every v)
              : p.Kernel == double_kernel::lattice && !pow2 ? 0x1p50 / k
                                                            : 0x1p61 / k;
    }
    return p;
  }

  template <grid G, policy_flag F, bool Hooked>
  inline constexpr double_plan double_plan_of = plan_double(G, F, Hooked, raw_counts_from_zero<G>);


  using double_word = conversion_word_t<native_int128>;

  // The fraction rest/2^s of 1, 0 < s < 128.
  [[gnu::always_inline]] constexpr remainder_class binary_rest(double_word rest, int s) noexcept
  {
    const double_word half{static_cast<double_word>(1) << (s - 1)};
    return rest == 0     ? remainder_class::zero
         : rest < half   ? remainder_class::below_half
         : rest == half  ? remainder_class::half
                         : remainder_class::above_half;
  }

  // A floor and what is left above it, against a half. (The directed modes need only whether anything is left.)
  template <class W>
  struct floored_class
  {
    W               Floor;
    remainder_class Rest;
  };
  // The same of the negative number: one further down, with the rest's complement.
  template <class W>
  [[gnu::always_inline]] constexpr floored_class<W> negated(const floored_class<W>& f) noexcept
  {
    return f.Rest == remainder_class::zero       ? floored_class<W>{-f.Floor, f.Rest}
         : f.Rest == remainder_class::below_half ? floored_class<W>{~f.Floor, remainder_class::above_half}
         : f.Rest == remainder_class::above_half ? floored_class<W>{~f.Floor, remainder_class::below_half}
                                                 : floored_class<W>{~f.Floor, f.Rest};
  }
  // (n + t)/S rounded down, for the fraction t of 1, and the remainder against S/2.
  template <class W>
  [[gnu::always_inline]] constexpr floored_class<W> floor_by_step(W n, remainder_class t, W s) noexcept
  {
    if (s == 1)
      return {n, t};
    W q{static_cast<W>(n / s)}, r{static_cast<W>(n - q * s)};
    if (r < 0)
    {
      r += s;
      --q;
    }
    // At ⌊S/2⌋ the fraction decides: against 0 for an even S, against 1/2 for an odd one.
    const bool whole{t == remainder_class::zero}; // no fraction
    const W    half{static_cast<W>(s / 2)};
    if (r < half)
      return {q, r == 0 && whole ? remainder_class::zero : remainder_class::below_half};
    if (s % 2 == 0)
      return {q, r == half && whole ? remainder_class::half : remainder_class::above_half};
    return {q, r > half ? remainder_class::above_half : whole ? remainder_class::below_half : t};
  }

  // Whether a failure is reported: in a constant expression always.
  [[gnu::always_inline]] constexpr bool reports(const lattice_plan& p) noexcept
  {
    return p.Checked || std::is_constant_evaluated();
  }

  // A raw that may lie past the limits, and whether the source is a value of the lattice.
  template <class W>
  struct lattice_raw
  {
    W    Raw;
    bool Exact;
  };
  // The floor as a raw and what is left above it, rounded. neg: the value lies below 0.
  template <class W>
  [[gnu::always_inline]] constexpr lattice_raw<W> rounded(const floored_class<W>& f, bool neg,
                                                          const lattice_plan& p) noexcept
  {
    return {static_cast<W>(f.Floor + rounds_up(p.Mode, neg, f.Rest, ((f.Floor & 1) != 0) != p.Odd)),
            f.Rest == remainder_class::zero};
  }
  // The end of a store: a raw within the limits, folded, or past them. (Unsafe keeps the low bits.)
  // outside: rounding cannot have brought it back in.
  template <class W>
  [[gnu::always_inline]] constexpr planned_raw settled(const lattice_raw<W>& r, const lattice_plan& p,
                                                       bool outside = false) noexcept
  {
    if (!p.Rounds && !r.Exact && reports(p))
      return {{0, store_status::off_notch}};
    if (!p.Wraps)
      return {{static_cast<std::int64_t>(r.Raw),
               (r.Raw >= p.First && r.Raw <= p.Last) || !reports(p) ? store_status::ok : store_status::overflow}};
    const W    period{static_cast<W>(p.Last - p.First + 1)}, n{static_cast<W>(r.Raw - p.First)};
    const W    q{static_cast<W>(n / period)}, o{static_cast<W>(n - q * period)};
    const bool below{o < 0};
    const auto carry{static_cast<std::int64_t>(q - below)};
    return {{static_cast<std::int64_t>(below ? o + period : o) + p.First,
             p.Hooked && (outside || carry != 0) ? store_status::folded : store_status::ok},
            carry};
  }

  // A source past the limits of a target that clamps, low or not. A hook wants to hear of it, unless rounding brings
  // the source back in, which `exactly` tells.
  template <class Exactly>
  [[gnu::always_inline]] constexpr decided_raw clamped(bool low, const lattice_plan& p, Exactly exactly) noexcept
  {
    const std::int64_t end{low ? p.First : p.Last};
    if (!p.Hooked)
      return {end, store_status::ok};
    if (!p.Rounds)
      return {end, store_status::clamped};
    if (!p.Every)
      return {0, store_status::open};
    const decided_raw r{exactly()};
    if (r.Status == store_status::ok && r.Raw >= p.First && r.Raw <= p.Last)
      return r;
    return {end, store_status::clamped};
  }

  using store_word = std::conditional_t<has_native_int128, native_int128, std::int64_t>;

  // Twice the period in whole numbers of 1/K. Two values as far apart have one folded raw,
  // and floors of one parity, which a tie to even looks at.
  constexpr double_word two_periods(const lattice_plan& p) noexcept
  {
    return 2 * static_cast<double_word>(p.Last - p.First + 1) * static_cast<double_word>(p.S);
  }

  // Any finite v exactly, in 128 bits, for what the kernels leave: a tie, a value near a limit, a far one that wraps.
  // One function for all types: |v| = m·2^e, and ⌊v·K⌋ from m·K. (p is Bounded.)
  [[gnu::cold]] [[gnu::noinline]] constexpr decided_raw store_double_exactly(double v, const lattice_plan& p) noexcept
  {
    const auto [m, e] = abs_fields(v);
    const double_word mod{two_periods(p)}, x{static_cast<double_word>(m) * static_cast<double_word>(p.K)}; // x < 2^116
    const double_word far{static_cast<double_word>(1) << (has_native_int128 ? 120 : 62)};
    double_word       n{x};
    remainder_class   t{remainder_class::zero};
    if (e < -126)
    {
      n = 0;
      t = x == 0 ? remainder_class::zero : remainder_class::below_half;
    }
    else if (e < 0)
    {
      n = x >> -e;
      t = binary_rest(x & ((static_cast<double_word>(1) << -e) - 1), -e);
    }
    if (p.Wraps)
      n %= mod;
    for (int i = 0; i < e && n != 0; ++i) // (at most 971 doublings, for a value past 1e300)
    {
      n += n;
      if (p.Wraps)
        n -= n >= mod ? mod : 0;
      else if (n >= far) // every numerator within the limits is below 2^117
        return {0, reports(p) ? store_status::overflow : store_status::ok};
    }
    const floored_class<store_word> f{static_cast<store_word>(n), t}, g{v < 0 ? negated(f) : f};
    return settled(rounded(floor_by_step<store_word>(g.Floor - p.M, g.Rest, p.S), v < 0, p), p); // (sliced: no carry)
  }

  // Each kernel takes a v within the limits (inside), or one below the plan's reach that wraps.

  // v/Notch is exact: rounded in double.
  [[gnu::always_inline]] constexpr lattice_raw<std::int64_t> binary_raw(double v, const double_plan& p,
                                                                          bool inside) noexcept
  {
    const double       q{v / p.Notch};
    const std::int64_t t{static_cast<std::int64_t>(q)}; // toward zero
    // The rest, exact, of v's sign, |f| < 1. (Past a notch of 1 the least doubles have no quotient: v/Notch is 0.)
    const double f{p.Notch > 1 && q == 0 && v != 0 ? (v < 0 ? -0x1p-54 : 0x1p-54) : q - static_cast<double>(t)};
    const bool   minus{!inside || p.Lowest < 0}; // v may be below 0
    std::int64_t j{t};
    switch (p.Mode)
    {
      case round_mode::nearest:
        j = t + (f >= 0.5) - (minus && f <= -0.5);
        break;
      case round_mode::floor:
        j = t - (f < 0);
        break;
      case round_mode::ceil:
        j = t + (f > 0);
        break;
      case round_mode::half_even:
        j = t + (f > 0.5 || (f == 0.5 && (t & 1))) - (f < -0.5 || (f == -0.5 && (t & 1)));
        break;
      case round_mode::trunc:
        break;
    }
    return {j - p.M / p.S, f == 0};
  }

  // v·k = p + error exactly.
  constexpr double product_error(double v, double k, double p) noexcept
  {
#if LIBQ_HAS_FMA
    return __builtin_fma(v, k, -p);
#else
    constexpr double split{134217729.0}; // 2^27 + 1
    const double     cv{split * v}, vh{cv - (cv - v)}, vl{v - vh};
    const double     ck{split * k}, kh{ck - (ck - k)}, kl{k - kh};
    return ((vh * kh - p) + vh * kl + vl * kh) + vl * kl;
#endif
  }

  // The nearest integer to v·K, for x the double next to v·K, which lies at a half or just past one. On fine steps that
  // is no rarity: near 10^15 a double has eighths left. The fraction of x is exact, and so is the sign of its distance
  // from 1/2 with the product's error added. One function for all types.
  [[gnu::noinline]] constexpr std::int64_t nearest_count(double v, double x, const double_plan& p) noexcept
  {
    const std::int64_t t{static_cast<std::int64_t>(x)}; // toward zero
    const double       f{x - static_cast<double>(t)}, e{p.Exact ? 0.0 : product_error(v, static_cast<double>(p.K), x)};
    const double       above{(f - 0.5) + e}, below{(f + 0.5) + e}; // v·K against t + 1/2 and t − 1/2
    const bool         odd{(((t - p.M) & 1) != 0) != p.Odd}, even{p.Mode == round_mode::half_even};
    return t + (above > 0 || (above == 0 && (!even || odd))) - (below < 0 || (below == 0 && (!even || odd)));
  }

  // ⌊v·K⌋ and what is left of it: v·K = x + e exactly, by an fma, or Dekker's product without one.
  using double_floor = floored_class<std::int64_t>;
  [[gnu::always_inline]] constexpr double_floor directed_floor(double x, double e) noexcept
  {
    std::int64_t n{static_cast<std::int64_t>(x)};
    n -= static_cast<double>(n) > x;               // ⌊x⌋
    const bool whole{static_cast<double>(n) == x}; // x an integer
    n -= whole && e < 0;
    return {n, !whole || e != 0 ? remainder_class::below_half : remainder_class::zero};
  }
  [[gnu::always_inline]] constexpr double_floor nearest_floor(double x, double e) noexcept
  {
    // On the magnitude: |v·K| = mag + ea. mag − ⌊mag⌋ is exact, since it keeps mag's own bits;
    // 1 + x for a negative x would not be.
    const bool      neg{x < 0};
    const double    mag{neg ? -x : x};
    const double    ea{neg ? -e : e};
    std::int64_t    ia{static_cast<std::int64_t>(mag)}; // ⌊mag⌋
    const double    fa{mag - static_cast<double>(ia)};
    remainder_class t; // the fraction of |v·K| against 0 and 1/2
    if (fa == 0)
    {
      if (ea < 0)
      {
        --ia;
        t = remainder_class::above_half; // 1 + ea, |ea| < 1/2
      }
      else
        t = ea > 0 ? remainder_class::below_half : remainder_class::zero;
    }
    else if (fa == 0.5)
      t = ea > 0 ? remainder_class::above_half : ea < 0 ? remainder_class::below_half : remainder_class::half;
    else
      t = fa < 0.5 ? remainder_class::below_half : remainder_class::above_half;
    return neg ? negated(double_floor{ia, t}) : double_floor{ia, t};
  }

  [[gnu::always_inline]] constexpr lattice_raw<std::int64_t> codec_raw(double v, const double_plan& p,
                                                                  bool inside) noexcept
  {
    const double k{static_cast<double>(p.K)}, x{v * k};
    const bool   nearest{p.Mode == round_mode::nearest || p.Mode == round_mode::half_even};
    if (p.S == 1 && nearest && p.Rounds)
    {
      // The nearest: v·K = x + e. x ± 1/2 cut off is a candidate j, and x − j is exact.
      // Below 1/2 it proves j: x and j are multiples of x's last place, so v·K lies at least half of one away from the
      // tie, and |e| is at most that. A tie, or a sum x ± 1/2 that was itself rounded, goes to nearest_count.
      // (In 32 bits where the indices fit: a conversion between them and a double is the shorter one.)
      // (Exact stays false: with a rounding mode nobody asks.)
      const double h{x + __builtin_copysign(0.5, x)};
      if (p.Narrow && inside)
      {
        const std::int32_t j{static_cast<std::int32_t>(h)};
        if (__builtin_fabs(x - static_cast<double>(j)) < 0.5) [[likely]]
          return {j - p.M, false};
      }
      else
      {
        const std::int64_t j{static_cast<std::int64_t>(h)};
        if (__builtin_fabs(x - static_cast<double>(j)) < 0.5) [[likely]]
          return {j - p.M, false};
      }
      return {nearest_count(v, x, p) - p.M, false};
    }
    const double       e{p.Exact ? 0.0 : product_error(v, k, x)};
    const double_floor n{nearest ? nearest_floor(x, e) : directed_floor(x, e)};
    return rounded(floor_by_step(n.Floor - p.M, n.Rest, p.S), v < 0, p);
  }

  // v = ±m·2^e and |v|·K = m·K·2^e, m·K exact in 128 bits.
  [[gnu::always_inline]] constexpr lattice_raw<std::int64_t> fine_raw(double v, const double_plan& p) noexcept
  {
    const auto [m, e] = abs_fields(v);
    const double_word x{static_cast<double_word>(m) * static_cast<std::uint64_t>(p.K)}; // below 2^116
    std::uint64_t     j;                                                                // ⌊|v|·K⌋
    remainder_class   r;
    if (e < 0 && e >= -126) [[likely]]
    {
      j = static_cast<std::uint64_t>(x >> -e);
      r = binary_rest(x & ((static_cast<double_word>(1) << -e) - 1), -e);
    }
    else if (e < 0)
    {
      j = 0;
      r = x == 0 ? remainder_class::zero : remainder_class::below_half;
    }
    else // an integer
    {
      j = static_cast<std::uint64_t>(x << e);
      r = remainder_class::zero;
    }
    const bool neg{v < 0};
    j += rounds_away(p.Mode, neg, r, (j & 1) != 0);
    // (The raw can pass int64: its bits are those of the unsigned one.)
    return {static_cast<std::int64_t>((neg ? std::uint64_t{0} - j : j) - static_cast<std::uint64_t>(p.M)),
            r == remainder_class::zero};
  }

  template <double_kernel Kernel>
  [[gnu::always_inline]] constexpr lattice_raw<std::int64_t> double_onto(double v, const double_plan& p,
                                                                           bool inside) noexcept
  {
    if constexpr (Kernel == double_kernel::binary)
      return binary_raw(v, p, inside);
    else if constexpr (Kernel == double_kernel::lattice)
      return codec_raw(v, p, inside);
    else
      return fine_raw(v, p);
  }

  // A double under the plan p, p.Kernel its kernel.
  template <double_kernel Kernel>
  [[gnu::always_inline]] constexpr planned_raw store_double(double v, const double_plan& p) noexcept
  {
    // One test passes a value in range and fails NaN and ±∞.
    if (p.Lowest == -p.Highest ? __builtin_fabs(v) <= p.Highest : v >= p.Lowest && v <= p.Highest) [[likely]]
    {
      const auto [raw, exact] = double_onto<Kernel>(v, p, true);
      if (!p.Rounds && !exact && reports(p)) [[unlikely]]
        return {{0, store_status::off_notch}};
      return {{raw, store_status::ok}};
    }
    if (v != v)
      return {{0, store_status::not_finite}};
    if (p.Clamps) // the nearer end, for an infinity too
      return {clamped(v < p.Lowest, p, [&] { return store_double_exactly(v, p); })};
    if (__builtin_fabs(v) > std::numeric_limits<double>::max())
      return {{0, store_status::not_finite}};
    if (!p.Wraps && !p.Rounds && reports(p))
      return {{0, store_status::overflow}};
    if (p.Wraps && __builtin_fabs(v) < p.Reach) [[likely]]
      return settled(double_onto<Kernel>(v, p, false), p);
    if (p.Every)
      return {store_double_exactly(v, p)}; // a value just past a limit may round onto it
    return {{0, store_status::open}};
  }

  // An integer source in W: int64, uint64, or a narrower type where the raws and all on the way to them fit it.
  template <class W>
  struct integer_plan : lattice_plan
  {
    bool Always;  // every source lies within the limits, or past them nothing is done
    bool Ends;    // the limits are integers, or past every source: a clamp may come first
    bool Direct;  // v·K − M fits int64 for every source
    bool Reduced; // … and for every v modulo two periods
    W    Least;   // the integers within the limits, as far as W holds them
    W    Most;
  };

  // The plan of the integers lo … hi, which W holds.
  template <class W>
  consteval integer_plan<W> plan_integer(const grid& g, policy_flag f, bool hooked, bool zero_raws, const grid_int& lo,
                                         const grid_int& hi)
  {
    integer_plan<W> p{};
    static_cast<lattice_plan&>(p) = plan_lattice(g, f, hooked, zero_raws);
    if (p.S == 0)
      return p;
    const grid_int wlo{std::numeric_limits<W>::min()}, whi{std::numeric_limits<W>::max()};
    const grid_int least{-floor_quotient(-g.Lower, grid_number{1})}, most{floor_quotient(g.Upper, grid_number{1})};
    if (whi < least || most < wlo)
      return integer_plan<W>{}; // all of W on one side
    p.Least  = static_cast<W>(std::max(least, wlo));
    p.Most   = static_cast<W>(std::min(most, whi));
    p.Always = (!(lo < least) && !(most < hi)) || (!p.Checked && !p.Clamps && !p.Wraps && !hooked);
    p.Ends   = (!(lo < least) || g.Lower == grid_number{least}) && (!(most < hi) || g.Upper == grid_number{most});
    // (|M| ≤ 2^62 where it is Bounded.)
    const grid_int k{p.K}, span{grid_int{1} << 61};
    p.Direct  = p.Bounded && abs(lo) * k < span && abs(hi) * k < span;
    p.Every   = p.Every || (p.Wraps && p.Direct);
    p.Reduced = p.Bounded && !hooked && (g.step_count() + grid_int{1}) * grid_int{p.S} * k * grid_int{2} < span;
    return p;
  }

  // The bits that the raws and all on the way to them need, for the integers lo … hi:
  // a loop has lanes of its work type.
  consteval int integer_work_bits(const grid& g, bool zero_raws, const grid_int& lo, const grid_int& hi)
  {
    const lattice_plan p{plan_lattice(g, checked, false, zero_raws)};
    if (p.S == 0 || !p.Bounded)
      return 64;
    const grid_int k{p.K}, m{p.M}, s{p.S}, first{p.First}, last{p.Last};
    return signed_value_bits({k, m, s, lo, hi, lo * k - m, hi * k - m, first * s, last * s, first, last});
  }

  // The plan of an integer source R onto G.
  template <grid G, policy_flag F, bool Hooked, std::integral R>
  inline constexpr auto integer_plan_of = []
  {
    constexpr bool     zero{raw_counts_from_zero<G>};
    constexpr grid_int lo{std::numeric_limits<R>::min()}, hi{std::numeric_limits<R>::max()};
    constexpr bool     narrow{sizeof(R) < sizeof(std::int32_t) && integer_work_bits(G, zero, lo, hi) <= 31};
    // An int stays in 32 bits where the raws fit them and are v·K − M, or fold by a mask: outside the limits
    // nothing is computed from it.
    constexpr auto     p{plan_lattice(G, F, Hooked, zero)};
    constexpr grid_int steps{G.step_count()};
    constexpr bool     folds{p.Wraps && (Hooked || !is_pow2(steps + grid_int{1}))};
    constexpr bool     own{std::is_signed_v<R> && sizeof(R) == sizeof(std::int32_t) && p.S == 1 && p.Bounded && !folds
                       && signed_value_bits({grid_int{p.First}, grid_int{p.Last}, grid_int{p.K}, grid_int{p.M}}) <= 31};
    using W = std::conditional_t<!std::is_signed_v<R> && sizeof(R) >= sizeof(std::int64_t), std::uint64_t,
                                 std::conditional_t<narrow || own, std::int32_t, std::int64_t>>;
    return plan_integer<W>(G, F, Hooked, zero, lo, hi);
  }();
  // … and of a count of U from Lo to Hi: an integer onto G/U, whose raws are G's. (Without a plan past int64.)
  template <grid G, grid_number U, policy_flag F, bool Hooked, grid_int Lo, grid_int Hi>
  inline constexpr auto count_plan_of = []
  {
    if constexpr (signed_value_bits(Lo, Hi) > 63)
      return integer_plan<std::int64_t>{};
    else
    {
      constexpr bool zero{raw_counts_from_zero<G>};
      constexpr grid over{interval{G.Lower / U, G.Upper / U}, G.Notch / U};
      constexpr int  bits{std::clamp(integer_work_bits(over, zero, Lo, Hi), 15, 63)};
      return plan_integer<int_for_bits_t<bits, true>>(over, F, Hooked, zero, Lo, Hi);
    }
  }();

  // … and of a source that is no count.
  inline constexpr integer_plan<std::int64_t> no_plan{};

  // Any integer exactly, in 128 bits: v·K stays below 2^126, for a v that wraps after a step of whole periods.
  [[gnu::cold]] [[gnu::noinline]] constexpr decided_raw store_integer_exactly(store_word v,
                                                                              const lattice_plan& p) noexcept
  {
    const store_word far{static_cast<store_word>(1) << (has_native_int128 ? 64 : 62)};
    const bool       neg{v < 0};
    if (p.Wraps)
      v %= static_cast<store_word>(two_periods(p));
    else if (v > far || v < -far)
      return {0, reports(p) ? store_status::overflow : store_status::ok};
    return settled(rounded(floor_by_step<store_word>(v * p.K - p.M, remainder_class::zero, p.S), neg, p), p);
  }

  // An integer under the plan p.
  template <class W>
  [[gnu::always_inline]] constexpr planned_raw store_integer(W v, const integer_plan<W>& p) noexcept
  {
    // Modulo 2^bits: only the raw has to fit.
    using U = std::make_unsigned_t<W>;
    const U k{static_cast<U>(p.K)}, m{static_cast<U>(p.M)}, first{static_cast<U>(p.First)};
    const U steps{static_cast<U>(static_cast<U>(p.Last) - first)};
    // v·K − M, the raw where S = 1: every integer is a value. (1u: a product of two uint16_t would be an int.)
    // Called after the test of v, whose limits then bound it for the compiler too.
    const auto count = [&](W i) { return static_cast<U>(1u * static_cast<U>(i) * k - m); };
    const auto raw   = [](U r) { return static_cast<std::int64_t>(static_cast<std::make_signed_t<U>>(r)); };
    // Never two branches: after v < Least || v > Most GCC expects most integers outside, whatever a later hint says.
    // Where a store wraps, one subtraction, as GCC would branch on each limit again.
    const U    least{static_cast<U>(p.Least)}, span{static_cast<U>(static_cast<U>(p.Most) - least)};
    const bool outside = p.Wraps && p.Least <= p.Most ? static_cast<U>(static_cast<U>(v) - least) > span
                                                      : static_cast<bool>((v < p.Least) | (v > p.Most));
    const bool inside{!outside || (p.Always && !std::is_constant_evaluated())};
    if (p.S == 1)
    {
      // Without a branch: the nearer end, or a mask, as 2^bits is whole periods.
      // (Clamped before the multiplication, a loop stays in the lanes of its source.)
      if (p.Clamps && !p.Hooked && p.Ends)
        return {{raw(count(std::clamp(v, p.Least, p.Most))), store_status::ok}};
      if (p.Clamps && !p.Hooked)
        return {{raw(inside ? count(v) : v < p.Least ? first : static_cast<U>(first + steps)), store_status::ok}};
      if (p.Wraps && !p.Hooked && !p.Always && (steps & (steps + 1)) == 0)
        return {{raw(static_cast<U>(((count(v) - first) & steps) + first)), store_status::ok}};
      if (inside) [[likely]]
        return {{raw(count(v)), store_status::ok}};
    }
    else if (inside) [[likely]]
    {
      // The offset from Lower, in units of 1/K, fits U.
      const U s{static_cast<U>(p.S)}, o{static_cast<U>(count(v) - 1u * first * s)};
      const U rest{static_cast<U>(o % s)}, j{static_cast<U>(o / s + first)};
      if (rest != 0 && !p.Rounds && reports(p)) [[unlikely]]
        return {{0, store_status::off_notch}};
      const bool up{rounds_up(p.Mode, v < 0, classify_remainder(p.Mode, rest, s), ((j & 1) != 0) != p.Odd)};
      return {{raw(static_cast<U>(j + up)), store_status::ok}};
    }
    if (p.Clamps)
      return {clamped(v < p.Least, p, [&]
                      {
                        return p.S == 1 ? decided_raw{0, store_status::overflow}
                                        : store_integer_exactly(static_cast<store_word>(v), p);
                      })};
    if (!p.Wraps && (!p.Rounds || p.S == 1) && reports(p))
      return {{0, store_status::overflow}};
    if (p.Wraps && (p.Direct || p.Reduced))
    {
      const std::int64_t w{p.Direct ? static_cast<std::int64_t>(v)
                                    : static_cast<std::int64_t>(v % static_cast<W>(two_periods(p)))};
      return settled(rounded(floor_by_step<std::int64_t>(w * p.K - p.M, remainder_class::zero, p.S), v < 0, p), p,
                     p.S == 1);
    }
    if (p.Every)
      return {store_integer_exactly(static_cast<store_word>(v), p)};
    return {{0, store_status::open}};
  }
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_STORE_PLAN_HPP
