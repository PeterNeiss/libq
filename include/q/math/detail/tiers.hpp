// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_MATH_DETAIL_TIERS_HPP
#define LIBQ_MATH_DETAIL_TIERS_HPP

#include <q/id/detail/config.hpp>

#include <q/math/detail/cores.hpp>
#include <q/math/detail/fp.hpp> // the double tier's kernels
#include <q/math/detail/dd.hpp> // the dd tier's kernels

#include <algorithm>
#include <cstddef>
#include <optional>
#include <utility>

// The double and dd tiers of the math engine (math/detail/entry.hpp): which kernel applies to an Out and its inputs,
// the error bound of a call, and the decision that turns a kernel's value into a slot when that bound allows.
// Without an FPU (LIBQ_MATH_NO_FP) both tiers are off.
namespace q::math::detail::engine
{
  // The double tier, at run time only, for outputs up to the kernel's limit (fp_limit). A double kernel
  // (math/detail/fp.hpp) gives the value, with an error bound computed per call: the kernel's own proved bound, plus,
  // for an input that is not a double exactly, its rounding (2^-50 of |x|) times the function's slope.
  // Each kernel is sized to Out: its polynomials get the fewest terms whose truncation stays 10 bits below Out's notch.
  // When the bound places the result in one slot, that slot is the correctly rounded result;
  // otherwise the dd tier or the integer path decides. So a result never depends on which path ran.
#ifndef LIBQ_MATH_NO_FP
  inline constexpr bool fp_tier_available = true;
#else
  inline constexpr bool fp_tier_available = false;
#endif

  // The tiers count inputs and outputs in notches from 0, so a grid that does not pass through 0 ({{0.5, 10.5}, 1})
  // is no exact input, no dd input and no output of theirs.

  // Every value of In is a double: a multiple of 1/q, q a power of two, by an integer of at most 2^53.
  template <num_like In>
  inline constexpr bool fp_exact_input = []
  {
    if constexpr (wide_valued<In> || !notched<In> || !anchored<In>)
      return false;
    else
    {
      const grid_int q{grid_denominator(notch_of<In>)};
      return is_pow2(q) && std::max(-lower_of<In>, upper_of<In>) * grid_number{q} <= grid_number{grid_int{1} << 53};
    }
  }();

  // Outputs the double tier decides nearly always (all but up to 2^-14 of the results):
  // below them no other fast tier runs.
  inline constexpr int fp_only_bits = 36;

  // A directed mode's index from the floor of a value that is not an integer:
  // ceil the next one up, trunc the next one toward zero.
  template <round_mode M, class J>
  [[gnu::always_inline]] constexpr J from_floor(J f) noexcept
  {
    if constexpr (M == round_mode::ceil)
      return f + 1;
    else if constexpr (M == round_mode::trunc)
      return f < 0 ? f + 1 : f;
    else
      return f;
  }

  // A value decided past Out's end (low: below it): a clamp Out takes that end;
  // any other policy reports or wraps on the integer path (false).
  template <num_like Out>
  [[gnu::always_inline]] inline bool decided_past_end([[maybe_unused]] bool low, [[maybe_unused]] Out& out) noexcept
  {
    if constexpr (has_flag(policy_of<Out>, clamp))
    {
      if constexpr (wide_valued<Out>)
      {
        using J = wide_sint<exact_limbs<Out>>;
        constexpr J last{static_cast<J>(grid_of<Out>.step_count())};
        out = Out::from_raw(raw_of_slot<Out>(low ? J{0} : last), unsafe);
      }
      else
        out = at_slot<Out>(low ? std::uint64_t{0} : max_index_of<Out>);
      return true;
    }
    else
      return false;
  }

  // Bits of Out's value indices: every |index| < 2^index_bits.
  template <num_like Out>
  inline constexpr int index_bits = []
  {
    if constexpr (!notched<Out>)
      return 1024;
    else
    {
      const grid_int lo{slot_base<Out>}, hi{slot_base<Out> + grid_of<Out>.step_count()};
      return bit_width_of(std::max(-lo, hi));
    }
  }();

  // Bits of Out a kernel must resolve when its values stay below 2^Mag: |v|/notch < 2^fp_bits, from Out's indices or
  // the function's magnitude over the notch (≥ 2^-(out_bits − 1)). A relative error of 2^-fp_bits is within one notch.
  template <num_like Out, int Mag>
  inline constexpr int fp_bits = std::min(index_bits<Out>, Mag + out_bits<Out> - 1);

  // Value indices of Out within ±2^52, so its slot bounds are doubles exactly.
  template <num_like Out>
  inline constexpr bool fp_output = notched<Out> && anchored<Out> && !wide_valued<Out> && index_bits<Out> <= 52;

  // The tier for kernel K: Out within its limit, and inputs within the 64-bit rationals.
  template <num_like Out, typename K, num_like... Ins>
  inline constexpr bool fp_tier =
    fp_tier_available && fp_output<Out> && fp_bits<Out, K::Mag> <= K::Limit && (!wide_valued<Ins> && ...);

  // A grid's notch p/q as doubles (each the nearest, at any size), and whether it is a power of two,
  // so that scaling by it is exact.
  template <num_like Out>
  inline constexpr double notch_p = grid_double(grid_numerator(notch_of<Out>));
  template <num_like Out>
  inline constexpr double notch_q = grid_double(grid_denominator(notch_of<Out>));
  template <num_like Out>
  inline constexpr bool dyadic_notch =
    is_pow2(grid_numerator(notch_of<Out>)) && is_pow2(grid_denominator(notch_of<Out>));

  // Value indices of In below 2^53: exact as doubles.
  template <num_like In>
  inline constexpr bool small_index = !wide_valued<In> && notched<In> && anchored<In> && index_bits<In> <= 53;

  // An input's value as a double: exactly (its value index times the dyadic notch) when fp_exact_input;
  // else its index times p over q, within 2^-51 (four roundings of 2^-53: p, q, the product and the quotient);
  // else the conversion's nearest double.
  template <num_like In>
  constexpr double input_double(const In& x) noexcept
  {
    if constexpr (fp_exact_input<In>)
      return static_cast<double>(value_index<std::int64_t>(x)) * (notch_p<In> / notch_q<In>);
    else if constexpr (small_index<In>)
      return static_cast<double>(value_index<std::int64_t>(x)) * notch_p<In> / notch_q<In>;
    else
      return as_double(x);
  }

  // An exact input as k·2^-j, k a double: a kernel that starts with k saves the wait for the product.
  struct unscaled
  {
    double Value, Scale;
  };
  template <num_like In>
  [[gnu::always_inline]] inline unscaled unscaled_double(const In& x) noexcept
  {
    static_assert(fp_exact_input<In>);
    return {static_cast<double>(value_index<std::int64_t>(x)), notch_p<In> / notch_q<In>};
  }

  // The relative rounding of an input's double: 0 when exact.
  template <num_like In>
  inline constexpr double input_rel = fp_exact_input<In> ? 0.0 : 0x1p-50;

  // Next to a pole of f (tan, atanh) the input's rounding times the slope there is only the first order
  // of what it moves f by. A result that fp_decide takes has a bound below a third of a notch,
  // so onto a notch of at most 1 it lies far enough from the pole.
  template <num_like Out, num_like In>
  inline constexpr bool near_pole_ok = fp_exact_input<In> || (notched<Out> && notch_of<Out> <= 1);

  // An integer near t (the nearest in the default rounding mode); NaN stays NaN.
  // The tests below only need J to be an integer, so no compiler rewrite can make them pass wrongly.
  // (Reassociation folds the add-and-subtract-2^52 trick away.)
  inline double nearest_int(double t) noexcept { return __builtin_nearbyint(t); }
  // The integer a rounding mode starts from: the nearest, or the floor for the directed modes.
  // (Not the nearest less 1: that is a branch which goes either way at random.)
  template <round_mode M>
  inline double first_int(double t) noexcept
  {
    if constexpr (M == round_mode::nearest || M == round_mode::half_even)
      return __builtin_nearbyint(t);
    else
      return __builtin_floor(t);
  }

  // The slot of a kernel value v within an absolute bound, decided in double arithmetic.
  // t = v·q/p is v's value index (exact for a dyadic notch, else within |t|·2^-52) and bt the bound in index units,
  // with a margin of 1.5 for the roundings of the bound's arithmetic.
  // Every point of [t − bt, t + bt] must round to the same index J:
  // for the nearest modes |t − J| < ½ − bt, for the directed ones a floor F with F < t − bt and t + bt < F + 1.
  // Exact ties and integers fail these strict tests and go to the integer path.
  // NaN and infinities fail every comparison, and the range check runs in double before J becomes an integer,
  // so no finite check is needed. A decided slot inside Out's range is stored in out.
  // InRange: the caller proves at compile time that every exact value it decides lies
  // in Out's range, so the range check goes.
  template <num_like Out, bool InRange = false>
  inline bool fp_decide(double v, double bound, Out& out) noexcept
  {
    constexpr round_mode M {out_rounding<Out>};
    constexpr double     s {notch_q<Out> / notch_p<Out>};
    constexpr double     lo{static_cast<double>(static_cast<std::int64_t>(slot_base<Out>))};
    constexpr double     hi{lo + static_cast<double>(static_cast<std::int64_t>(grid_of<Out>.step_count()))};
    const double         t {v * s};
    double               bt{bound * (1.5 * s)};
    if constexpr (!dyadic_notch<Out>)
      bt += __builtin_fabs(t) * 0x1p-51;
    double       j {first_int<M>(t)};
    if constexpr (M == round_mode::nearest || M == round_mode::half_even)
    {
      if (!(__builtin_fabs(t - j) < 0.5 - bt))
        return false;
    }
    else
    {
      if (!(t - j > bt && j + 1 - t > bt))
        return false;
      j = from_floor<M>(j);
    }
    if (!InRange && !(j >= lo && j <= hi))
      return (j < lo || j > hi) && decided_past_end(j < lo, out); // NaN: neither
    out = from_value_index<Out>(static_cast<std::int64_t>(j));
    return true;
  }

  // The kernels' safe argument ranges (compile-time, from In's grid).
  template <num_like In>
  inline constexpr double in_max = static_cast<double>(max_abs_int<In>);

  // What follows a fast tier or a lean kernel: rarely taken, so out of line, which keeps its frame off the fast path.
  // By value, and its callers capture by value: a reference would put the inputs in memory,
  // and their address in a noinline call brings the stack protector into the fast path.
  template <std::invocable<> F>
  [[gnu::cold]] [[gnu::noinline]] constexpr auto cold_call(F f)
  {
    return f();
  }

#ifndef LIBQ_MATH_NO_FP
  namespace fpk = ::q::math::detail::fp;

  // The dd tier: outputs past 36 bits whose value indices stay within 2^62 (counted in int64)
  // or 2^dd_index_bits (counted in 128 bits), after the double tier where both apply. The kernels (math/detail/dd.hpp)
  // set the proved bound of their result: the lean ones first where they decide most results, then the full ones.
  // Inputs that are not doubles add 2^-100 of |x| times the slope. Undecided results go to the integer path.
  namespace ddk = ::q::math::detail::dd;

  // A 64-bit integer as a dd, exactly: two parts of 32 bits, each a double.
  template <std::integral T>
  constexpr ddk::dd dd_of(T n) noexcept
  {
    const T low{static_cast<T>(n & T{0xFFFFFFFF})};
    return ddk::fast_two_sum(static_cast<double>(n - low), static_cast<double>(low));
  }

  // A signed 128-bit integer as a dd, within 3U² (exact up to 2^53): its high limb and its low one, taken as signed.
  inline ddk::dd dd_of(const wide_sint<2>& n) noexcept
  {
    const auto    lo{static_cast<std::int64_t>(n.Word[0])};
    const auto    hi{static_cast<std::int64_t>(n.Word[1] + (n.Word[0] >> 63))};
    const ddk::dd h {dd_of(hi)};
    return ddk::add(ddk::dd{h.Hi * 0x1p64, h.Lo * 0x1p64}, dd_of(lo));
  }

  // A grid's notch p/q as dds: each exactly up to 106 bits, else its top 106 (within 2^-105 of it).
  inline constexpr int dd_notch_bits = 256; // the most bits of p and q: far from the double range's ends
  constexpr ddk::dd dd_of(const grid_int& n)
  {
    return n.fits_limb() ? dd_of(static_cast<std::uint64_t>(n)) : ddk::of_fixed(static_cast<wide_sint<5>>(n), 0);
  }
  template <num_like X>
  inline constexpr ddk::dd notch_p_dd = dd_of(grid_numerator(notch_of<X>));
  template <num_like X>
  inline constexpr ddk::dd notch_q_dd = dd_of(grid_denominator(notch_of<X>));
  template <num_like X>
  inline constexpr bool dd_notch = bit_width_of(grid_numerator(notch_of<X>)) <= dd_notch_bits
                                && bit_width_of(grid_denominator(notch_of<X>)) <= dd_notch_bits;

  // Outputs past the double tier's whose value indices are at most 2^62 in magnitude (dd_index64),
  // or below 2^dd_index_bits: there the full kernels' bounds span at most 1/16 of a notch at Out's largest values.
  inline constexpr int dd_index_bits = 94;
  template <num_like Out>
  inline constexpr bool dd_index64 = []
  {
    const grid_int lim{grid_int{1} << 62}, lo{slot_base<Out>}, hi{lo + grid_of<Out>.step_count()};
    return !wide_valued<Out> && !(lo < -lim) && !(lim < hi);
  }();
  template <num_like Out>
  inline constexpr bool dd_output = []
  {
    if constexpr (!notched<Out> || !anchored<Out> || out_bits<Out> + mag_bits<Out> <= fp_only_bits)
      return false;
    else
      return index_bits<Out> <= dd_index_bits && dd_notch<Out>;
  }();

  // Inputs the tier reads exactly (doubles) or within 2^-100
  // (index·p/q, or a rational raw's numerator over its denominator).
  template <num_like In>
  inline constexpr bool dd_input = []
  {
    if constexpr (fp_exact_input<In> || (rational_storage<In> && !wide_valued<In>))
      return true;
    else if constexpr (!integer_storage<In> || point_storage<In> || !notched<In> || !anchored<In>)
      return false;
    else if constexpr (wide_valued<In>)
      return index_bits<In> <= 126 && dd_notch<In>;
    else
      return index_bits<In> <= 63;
  }();

  template <num_like Out, num_like... Ins>
  inline constexpr bool dd_tier = fp_tier_available && dd_output<Out> && (dd_input<Ins> && ...);

  template <num_like In>
  inline constexpr double dd_input_rel = fp_exact_input<In> ? 0.0 : 0x1p-100;

  template <num_like In>
  inline ddk::dd dd_read(const In& x) noexcept
  {
    if constexpr (fp_exact_input<In>)
      return {input_double(x), 0};
    else if constexpr (rational_storage<In>)
    {
      const rational r{x.raw()}; // ±Num/|Den|
      const ddk::dd  q{ddk::div(dd_of(r.Num), dd_of(abs_den(r.Den)))};
      return r.Den < 0 ? ddk::neg(q) : q;
    }
    else
    {
      constexpr ddk::dd p{notch_p_dd<In>}, q{notch_q_dd<In>};
      const ddk::dd     j = [&] // x's value index
      {
        if constexpr (index_bits<In> <= 53)
          return ddk::dd{static_cast<double>(value_index<std::int64_t>(x)), 0};
        else if constexpr (index_bits<In> <= 63)
          return dd_of(value_index<std::int64_t>(x));
        else
        {
          constexpr wide_sint<2> base{slot_base<In>.template truncate_to<wide_sint<2>>()};
          return dd_of(index_storage<In> ? base + wide_sint<2>{x.raw()} : wide_sint<2>{x.raw()});
        }
      }();
      if constexpr (dyadic_notch<In>)
      {
        constexpr double s{notch_p<In> / notch_q<In>};
        return {j.Hi * s, j.Lo * s};
      }
      else if constexpr (index_bits<In> <= 53 && p.Lo == 0)
        return ddk::div(ddk::two_prod(j.Hi, p.Hi), q);
      else
        return ddk::div(ddk::mul(j, p), q);
    }
  }

  // The integer value of a double (|x| ≤ 2^95), exactly, in int64 or 128 bits: its parts above and below 2^40.
  template <class J>
  [[gnu::always_inline]] inline J integer_of(double x) noexcept
  {
    if constexpr (std::integral<J>)
      return static_cast<J>(x);
    else
    {
      const double       h {nearest_int(x * 0x1p-40)};
      const std::int64_t hi{static_cast<std::int64_t>(h)};
      const std::int64_t lo{static_cast<std::int64_t>(x - h * 0x1p40)};
      J                  j;
      j.Word[0] = static_cast<std::uint64_t>(hi) << 40;
      j.Word[1] = static_cast<std::uint64_t>(hi >> 24);
      return j + J{lo};
    }
  }

  // Whether a slot offset lies past [0, count], by one borrow chain.
  // (A compare branches on the high limbs first, which are equal at random where the count takes few bits of its own.)
  [[gnu::always_inline]] constexpr bool past_slots(const wide_sint<2>& i, const wide_sint<2>& count) noexcept
  {
    std::uint64_t borrow{0};
    limb::sub_borrow(count.Word[0], i.Word[0], borrow);
    limb::sub_borrow(count.Word[1], i.Word[1], borrow);
    return borrow != 0;
  }

  // The slot of a dd value v within an absolute bound: the value index t = v·q/p as a dd (within 2^-104 of t;
  // exact for a dyadic notch), split into J1 = nearbyint(t.Hi) and the rest u = (t.Hi − J1) + t.Lo,
  // which rounds to J2 with remainder d.
  // The tests on d are fp_decide's, with the bound widened for Out's largest index by t's rounding
  // (2^-100 of t, where the notch is not dyadic) and by u's (|u| ≤ 1 + |t.Lo|, |t.Lo| ≤ 2^-53·|t.Hi|):
  // one constant, as both lie far below the half notch they count against.
  // InRange as for fp_decide: no range checks (NaN and infinities make u and d NaN,
  // which fail the tests before any conversion).
  // Loose: the kernel leaves its sum as it is, so |v.Lo| may pass 2^-53·|v.Hi|. On a dyadic notch u is then as large as
  // v.Lo in notches, and its rounding is part of the kernel's bound, which is at least 5·2^-53·|v.Lo|;
  // on others the product with s needs a normalized sum.
  // A value far past an end is that end under a clamp: past the slack and its own rounding, with the bound below that.
  // (Its index need not fit J, and past 2^100 the bounds say nothing.)
  template <num_like Out, bool InRange = false, bool Loose = false>
  inline bool dd_decide(ddk::dd v, double bound, Out& out) noexcept
  {
    using J = std::conditional_t<dd_index64<Out>, std::int64_t, wide_sint<2>>;
    constexpr round_mode M    {out_rounding<Out>};
    constexpr ddk::dd    s    {ddk::div(notch_q_dd<Out>, notch_p_dd<Out>)};
    constexpr J          first{static_cast<J>(slot_base<Out>)};
    constexpr J          last {static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
    // Past these the index is out of range, and within them it converts to J
    // (the slack is past the roundings of first and last to doubles, and of J to t).
    constexpr double slack{dd_index64<Out> ? 1024 : 0x1p60};
    constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack};
    // t = J + u with J = j1 + j2: u may pass ½ (t.Hi on a half, or t.Lo carrying it over),
    // so it is rounded again rather than rejected.
    ddk::dd t;
    if constexpr (dyadic_notch<Out>)
      t = {v.Hi * s.Hi, v.Lo * s.Hi}; // s a power of two
    else
      t = ddk::mul(Loose ? ddk::two_sum(v.Hi, v.Lo) : v, s);
    const double j1{nearest_int(t.Hi)};
    constexpr double most  {std::max(-lo, hi)}; // ≥ |t.Hi|
    constexpr double most_u{Loose && dyadic_notch<Out> ? 0.0 : most * 0x1p-53}; // ≥ |t.Lo|, or its rounding is in bound
    constexpr double margin{(dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most_u + 2) * 0x1p-52};
    if (!InRange && !(j1 >= lo && j1 <= hi)) // NaN and infinities too
    {
      if constexpr (has_flag(policy_of<Out>, clamp))
      {
        constexpr double past{most * 0x1p-50};
        const double     at  {t.Hi + t.Lo};
        if ((at < lo - past || at > hi + past) && __builtin_fabs(at) <= 0x1p100 && bound * (1.5 * s.Hi) <= 64)
          return decided_past_end(at < lo, out);
      }
      return false;
    }
    const double     u     {(t.Hi - j1) + t.Lo};
    const double     j2    {first_int<M>(u)}; // j1 + j2 = floor(t) for the directed modes
    const double     d     {u - j2};
    const double     bt    {bound * (1.5 * s.Hi) + margin};
    if constexpr (M == round_mode::nearest || M == round_mode::half_even)
    {
      if (!(__builtin_fabs(d) < 0.5 - bt))
        return false;
    }
    else
    {
      if (!(d > bt && 1 - d > bt))
        return false;
    }
    const J j{from_floor<M>(integer_of<J>(j1) + static_cast<J>(static_cast<std::int64_t>(j2)))};
    if constexpr (dd_index64<Out>)
    {
      if (!InRange && (j < first || j > last))
        return decided_past_end(j < first, out);
      out = from_value_index<Out>(j);
    }
    else
    {
      const J i{j - first};
      if (!InRange && past_slots(i, last - first))
        return decided_past_end(i.negative(), out);
      out = Out::from_raw(raw_of_slot<Out>(i), unsafe);
    }
    return true;
  }

  // The same for a quick kernel's parts (dd.hpp) on a dyadic notch, with an index within int64: P's index is taken off
  // before the kernel's last product, so nothing waits for the sum to be rounded, scaled and taken apart again.
  //   t = P·s,  j1 the multiple of 2^11 nearest t,  u = A·s·E + ((t − j1) + Rest·s),  J = j1 + the integer nearest u.
  // t, j1 and t − j1 are exact. u rounds twice, at the size of the kernel's low part, which is far below the bound's
  // (5·2^-53 of it), and of 2^10, which the margin holds. j1 and the integer are read off sums with 1.5·2^63 and
  // 1.5·2^52, and tell a value past the range too. (NaN fails the tests.) The second sum asks for |u| < 2^51: a kernel's
  // low part is at most 2^-13 of its largest value (|lo| of quickExp_err and the others), so |u| < 2^50.
  // An index past ±1.125·2^62 is left to dd_decide.
  template <num_like Out>
  inline constexpr bool decides_parts = dyadic_notch<Out> && dd_index64<Out>;
  template <num_like Out, bool InRange>
  [[gnu::always_inline]] inline bool dd_decide_parts(const ddk::quick_parts& v, double limit, Out& out) noexcept
  {
    constexpr round_mode   M     {out_rounding<Out>};
    constexpr double       s     {ddk::div(notch_q_dd<Out>, notch_p_dd<Out>).Hi};
    constexpr double       first {0x1.8p63}, second{0x1.8p52};
    constexpr std::int64_t least {static_cast<std::int64_t>(slot_base<Out>)};
    constexpr std::int64_t most  {static_cast<std::int64_t>(slot_base<Out> + grid_of<Out>.step_count())};
    const double t{v.P * s};
    if (!InRange && !(__builtin_fabs(t) <= 0x1.2p62))
      return false;
    const double sum1{LIBQ_FP_BARRIER(t + first)};
    const double u   {__builtin_fma(v.A * s, v.E, (t - (sum1 - first)) + v.Rest * s)};
    const auto   bits = [](double x) { return std::bit_cast<std::uint64_t>(x); };
    std::int64_t j{static_cast<std::int64_t>((bits(sum1) - bits(first)) << 11)};
    if constexpr (M == round_mode::nearest || M == round_mode::half_even)
    {
      const double sum2{LIBQ_FP_BARRIER(u + second)};
      if (!(__builtin_fabs(u - (sum2 - second)) < limit))
        return false;
      j += static_cast<std::int64_t>(bits(sum2) - bits(second));
    }
    else
    {
      const double f{__builtin_floor(u)};
      if (!(__builtin_fabs(u - f - 0.5) < limit))
        return false;
      j = from_floor<M>(j + static_cast<std::int64_t>(f));
    }
    if (!InRange && (j < least || j > most))
      return decided_past_end(j < least, out);
    out = from_value_index<Out>(j);
    return true;
  }

  // The double kernels' bounds hold for IEEE arithmetic in the default rounding mode, with or without FMA contraction;
  // fp_decide adds a 1.5 margin for the roundings of the bound arithmetic.
  // The bits a kernel's full-size bound e < 1 resolves: 2^-n ≤ e < 2^-(n−1) gives n − 4, where the bound spans at most
  // 1/8 of a notch at Out's largest values, so 3 of 4 results decide there and nearly all of the smaller ones.
  consteval int fp_limit(double e)
  {
    int x{0}; // e = m·2^x, m in [½, 1): n = 1 − x
    ::q::detail::frexp(e, &x);
    return -x - 3;
  }

  // The kernel's target for Out: 10 bits past fp_bits, so the truncation moves at most 2^-9 of a notch.
  template <num_like Out, typename K>
  inline constexpr int fp_target = std::min(fp_bits<Out, K::Mag> + 10, fpk::full_bits);

  // One kernel per function: its value and proved bound at a target T, the bits of its values
  // (Mag, 1024 for unbounded), its limit, and its slope |f′(x)| (for the input's rounding).
  inline constexpr int unbounded = 1024;
  // Most: a bound of |f| (0 for none); onto an Out that holds [−Most, Most] no result needs a range check.
  // LeanLimit: the bits of Out up to which the lean dd kernel goes first (fp_limit of its bound;
  // past them it leaves so many results undecided that the full one alone is faster).
  #define LIBQ_ENGINE_KERNEL(fn, kernel, call, mag, most, limit, lean_bound, slope_expr)               \
    struct fp_##fn                                                                                     \
    {                                                                                                  \
      static constexpr int Mag       = mag;                                                            \
      static constexpr int Most      = most;                                                           \
      static constexpr int Limit     = limit;                                                          \
      static constexpr int LeanLimit = fp_limit(lean_bound);                                           \
      template <int T>                                                                                 \
      static double value(double x, double& bound)                                                     \
      {                                                                                                \
        return fpk::kernel<T>::call(x, bound);                                                         \
      }                                                                                                \
      template <class Set, typename D>                                                                 \
      static D dd_value(D x, double& bound)                                                            \
      {                                                                                                \
        return Set::fn(x, bound);                                                                      \
      }                                                                                                \
      static double slope([[maybe_unused]] double x, [[maybe_unused]] double v) { return slope_expr; } \
    };
  using fp_full_trig = fpk::trig_k<fpk::full_bits>;
  using fp_full_exp  = fpk::exp_k<fpk::full_bits>;
  using fp_full_log  = fpk::log_k<fpk::full_bits>;
  using fp_full_atan = fpk::atan_k<fpk::full_bits>;
  using fp_full_asin = fpk::asin_k<fpk::full_bits>;
  LIBQ_ENGINE_KERNEL(sin, trig_k, sin, 1, 1, fp_limit(fp_full_trig::Rel), ddk::lean_trig::Abs, 1.0)
  LIBQ_ENGINE_KERNEL(cos, trig_k, cos, 1, 1, fp_limit(fp_full_trig::Rel), ddk::lean_trig::Abs, 1.0)
  LIBQ_ENGINE_KERNEL(exp, exp_k, exp, unbounded, 0, fp_limit(fp_full_exp::Rel), ddk::lean_exp::Rel, __builtin_fabs(v))
  LIBQ_ENGINE_KERNEL(exp2, exp_k, exp2, unbounded, 0, fp_limit(fp_full_exp::Rel2), ddk::lean_exp::Rel, __builtin_fabs(v))
  LIBQ_ENGINE_KERNEL(sinh, exp_k, sinh, unbounded, 0, fp_limit(fp_full_exp::SinhRel),
                     ddk::lean_exp::Rel, __builtin_fabs(v) + 1)
  LIBQ_ENGINE_KERNEL(cosh, exp_k, cosh, unbounded, 0, fp_limit(fp_full_exp::CoshRel),
                     ddk::lean_exp::Rel, __builtin_fabs(v) + 1)
  LIBQ_ENGINE_KERNEL(tanh, exp_k, tanh, 1, 1, fp_limit(fp_full_exp::TanhRel + fp_full_exp::TanhAbs),
                     ddk::lean_exp::Rel, 1.0)
  LIBQ_ENGINE_KERNEL(atan, atan_k, atan, 1, 2, fp_limit(fp_full_atan::Rel + fp_full_atan::Abs), ddk::lean::atan_err(), 1.0)
  LIBQ_ENGINE_KERNEL(asin, asin_k, asin, 1, 2, fp_limit(fp_full_asin::Rel),
                     ddk::lean::asin_err(), 1.0 / fpk::fp_sqrt((1.0 - x) * (1.0 + x)))
  LIBQ_ENGINE_KERNEL(acos, asin_k, acos, 2, 4, fp_limit(4 * fp_full_asin::AcosRel),
                     ddk::lean::asin_err(), 1.0 / fpk::fp_sqrt((1.0 - x) * (1.0 + x)))
  LIBQ_ENGINE_KERNEL(log, log_k, log, unbounded, 0, fp_limit(fp_full_log::Rel),
                     ddk::lean_log::Abs, 1.0 / __builtin_fabs(x))
  LIBQ_ENGINE_KERNEL(log2, log_k, log2, unbounded, 0, fp_limit(fp_full_log::Rel2),
                     1.4427 * ddk::lean_log::Abs, 1.5 / __builtin_fabs(x))
  LIBQ_ENGINE_KERNEL(log10, log_k, log10, unbounded, 0, fp_limit(fp_full_log::Rel10),
                     ddk::lean_log::Abs, 1.0 / __builtin_fabs(x))
  LIBQ_ENGINE_KERNEL(asinh, log_k, asinh, unbounded, 0, fp_limit(fp_full_log::AsinhRel), ddk::lean_log::Abs, 1.0)
  LIBQ_ENGINE_KERNEL(atanh, log_k, atanh, unbounded, 0, fp_limit(fp_full_log::Rel + fp_full_log::AtanhAbs),
                     ddk::lean_log::Abs, 1.0 / ((1.0 - x) * (1.0 + x)))
  LIBQ_ENGINE_KERNEL(acosh, log_k, acosh, unbounded, 0, fp_limit(fp_full_log::AcoshRel),
                     ddk::lean_log::Abs, 1.0 / fpk::fp_sqrt((x - 1.0) * (x + 1.0)))
  // cbrt = e^(ln|x|/3) in double: the log's error grows with |ln|x||, up to 2^4.
  LIBQ_ENGINE_KERNEL(cbrt, pow_k, cbrt, unbounded, 0,
                     fp_limit(fp_full_exp::Rel + 16 * fpk::pow_k<fpk::full_bits>::YRel), ddk::lean_cbrt::Rel,
                     x == 0 ? 0.0 : __builtin_fabs(v / x))
  #undef LIBQ_ENGINE_KERNEL

  // sqrt, correctly rounded, with one dd kernel.
  struct fp_sqrt
  {
    static constexpr int Mag       = unbounded;
    static constexpr int Most      = 0;
    static constexpr int Limit     = fp_limit(fpk::sqrt_rel);
    static constexpr int LeanLimit = 0;
    template <int T>
    static double value(double x, double& bound)
    {
      const double v{fpk::fp_sqrt(x)};
      bound = fpk::sqrt_rel * v;
      return v;
    }
    template <class Set, typename D>
    static D dd_value(D x, double& bound)
    {
      return ddk::sqrt(x, bound);
    }
    static double slope(double x, double v) { return x == 0 ? 0.0 : __builtin_fabs(v / x); }
  };

  // sqrt decided in integers, for every input and mode. The result's index is the root of X = i·N/D: i the input's index,
  // N/D its notch over the square of Out's, four times that for a mode to the nearest, whose index is (⌊√X⌋ + 1)/2.
  //   Dyadic: X is a double exactly, and s = fp_sqrt(X) its root correctly rounded. An integer below 2^53 is a double,
  //           so rounding never passes one: ⌊s⌋ is ⌊√X⌋, or the integer above it when s rounded up to that.
  //   Else D = 1 and i·N rounds once, by 2^-53 of itself: s is within 2^-52 of √X, ⌊s⌋ within one below 2^52.
  // The remainder X − ⌊s⌋² tells which. It is below 2^55 in magnitude, so 64 bits of the two squares do.
  template <num_like Out, num_like In>
  struct exact_sqrt
  {
    static constexpr round_mode M      {out_rounding<Out>};
    static constexpr bool       Nearest{M == round_mode::nearest || M == round_mode::half_even};

    static constexpr grid_number scale{[]
    {
      if constexpr (notched<In> && notched<Out>)
        return grid_number{Nearest ? 4 : 1} * notch_of<In> / (notch_of<Out> * notch_of<Out>);
      else
        return grid_number{0};
    }()};
    static constexpr grid_int N{grid_numerator(scale)}, D{grid_denominator(scale)};
    static constexpr bool     Dyadic{is_pow2(N) && is_pow2(D)};
    static constexpr int      Shift{grid_bits(N) - grid_bits(D)}; // log2 of N/D when Dyadic

    static constexpr bool exists = []
    {
      if constexpr (!fp_tier_available || !small_index<In> || wide_valued<Out> || !notched<Out> || !anchored<Out>)
        return false;
      else if constexpr (index_bits<Out> > 62)
        return false;
      else
      {
        // √X ≤ 2^53, or 2^52
        const grid_number most{upper_of<In> / notch_of<In> * scale};
        return Dyadic ? most <= grid_number{grid_int{1} << 106} && Shift > -64
                      : D == 1 && most <= grid_number{grid_int{1} << 104} && N < (grid_int{1} << 53);
      }
    }();

    [[gnu::always_inline]] static inline bool attempt(const In& in, Out& out) noexcept
    {
      constexpr double c{static_cast<double>(scale)};
      const auto       i{static_cast<std::uint64_t>(value_index<std::int64_t>(in))};
      const double     s{fpk::fp_sqrt(static_cast<double>(static_cast<std::int64_t>(i)) * c)};
      std::int64_t     t{static_cast<std::int64_t>(s)};
      std::uint64_t    x;           // ⌊X⌋ modulo 2^64
      bool             whole{true}; // X is an integer
      if constexpr (!Dyadic)
        x = i * static_cast<std::uint64_t>(N);
      else if constexpr (Shift >= 64)
        x = 0;
      else if constexpr (Shift >= 0)
        x = i << Shift;
      else
      {
        x     = i >> -Shift;
        whole = x << -Shift == i;
      }
      std::int64_t r{static_cast<std::int64_t>(x - static_cast<std::uint64_t>(t) * static_cast<std::uint64_t>(t))};
      const auto   over{static_cast<std::int64_t>(r < 0)};
      t -= over;
      r += (2 * t + 1) & -over;
      if constexpr (!Dyadic)
      {
        const auto under{static_cast<std::int64_t>(r > 2 * t)};
        r -= (2 * t + 1) & -under;
        t += under;
      }
      std::int64_t j{t};
      if constexpr (Nearest)
        j = (t + 1) >> 1;
      if constexpr (M == round_mode::half_even)
        j -= static_cast<std::int64_t>(r == 0 && whole) & t & j; // a tie: t odd, and √X = t
      if constexpr (M == round_mode::ceil)
        j += static_cast<std::int64_t>(!(r == 0 && whole));
      if constexpr (lower_of<Out> > 0 || upper_of<Out> * upper_of<Out> < upper_of<In>)
      {
        constexpr std::int64_t least{static_cast<std::int64_t>(slot_base<Out>)};
        constexpr std::int64_t most {static_cast<std::int64_t>(slot_base<Out> + grid_of<Out>.step_count())};
        if (j < least || j > most)
          return decided_past_end(j < least, out);
      }
      out = from_value_index<Out>(j);
      return true;
    }
  };

  // The two-input functions, tan, pow and Base^x: their bits and limits.
  struct fp_tan
  {
    static constexpr int Mag       = unbounded;
    static constexpr int Most      = 0;
    static constexpr int Limit     = fp_limit(fp_full_trig::TanRel);
    static constexpr int LeanLimit = fp_limit(ddk::lean_trig::Abs);
    template <class Set, typename D>
    static D dd_value(D x, double& bound)
    {
      return Set::tan(x, bound);
    }
  };
  struct fp_atan2
  {
    static constexpr int Mag       = 2;
    static constexpr int Most      = 4;
    static constexpr int Limit     = fp_limit(4 * fp_full_atan::Atan2Rel + fp_full_atan::Atan2Abs);
    static constexpr int LeanLimit = fp_limit(ddk::lean::atan2_err());
  };
  struct fp_hypot
  {
    static constexpr int Mag   = unbounded;
    static constexpr int Limit = fp_limit(fpk::hypot_rel);
  };
  // pow's bound grows with |e·ln b|: the limit holds up to 2^4.
  struct fp_pow
  {
    static constexpr int Mag       = unbounded;
    static constexpr int Most      = 0;
    static constexpr int Limit     = fp_limit(fp_full_exp::Rel + 16 * fpk::pow_k<fpk::full_bits>::YRel);
    static constexpr int LeanLimit = fp_limit(ddk::lean_log::Abs);
  };
  struct fp_pow_base
  {
    static constexpr int Mag       = unbounded;
    static constexpr int Most      = 0;
    static constexpr int Limit     = fp_limit(fp_full_exp::RelLo);
    static constexpr int LeanLimit = fp_limit(ddk::lean_exp::Rel);
  };

  // Whether Out holds [−Most, Most], and so every value of K.
  template <num_like Out, typename K>
  inline constexpr bool most_in_range = K::Most != 0 && lower_of<Out> <= -K::Most && upper_of<Out> >= K::Most;

  // The tier's attempt for a one-input kernel K at input x (as read from In).
  template <num_like Out, typename K, num_like In>
  inline bool fp_attempt(const In& in, Out& out)
  {
    const double x{input_double(in)};
    double       bound;
    const double v{K::template value<fp_target<Out, K>>(x, bound)};
    if constexpr (!fp_exact_input<In>)
      bound += input_rel<In> * __builtin_fabs(x) * K::slope(x, v);
    return fp_decide<Out, most_in_range<Out, K>>(v, bound, out);
  }

  // atan2: each input's rounding moves the angle by at most its relative rounding (|∂/∂y|·|y| = |x·y|/r² ≤ ½).
  template <num_like Out, num_like InY, num_like InX>
  inline bool fp_attempt_atan2(const InY& yi, const InX& xi, Out& out)
  {
    const double y{input_double(yi)}, x{input_double(xi)};
    double       bound;
    const double v{fpk::atan_k<fp_target<Out, fp_atan2>>::atan2(y, x, bound)};
    bound += input_rel<InY> + input_rel<InX>;
    return fp_decide<Out, most_in_range<Out, fp_atan2>>(v, bound, out);
  }

  template <num_like Out, num_like InX, num_like InY>
  inline bool fp_attempt_hypot(const InX& xi, const InY& yi, Out& out)
  {
    const double x{input_double(xi)}, y{input_double(yi)};
    const double v{fpk::fp_hypot(x, y)};
    const double bound{fpk::hypot_rel * v + fpk::tiny + input_rel<InX> * __builtin_fabs(x)
                       + input_rel<InY> * __builtin_fabs(y)};
    return fp_decide(v, bound, out);
  }

  // tan: the input's rounding grows by sec² = 1 + t².
  template <num_like Out, num_like In>
  inline bool fp_attempt_tan(const In& in, Out& out)
  {
    const double x{input_double(in)};
    double       t{0}, bound;
    if (!fpk::trig_k<fp_target<Out, fp_tan>>::tan(x, t, bound))
      return false;
    if constexpr (!fp_exact_input<In>)
      bound += input_rel<In> * __builtin_fabs(x) * (1 + t * t);
    return fp_decide(t, bound, out);
  }

  // pow = e^(e·ln b): the inputs' roundings move it by |e|·rel(b) and |e·ln b|·rel(e), relatively.
  // That is the first order alone, so the entry takes this tier for |e| ≤ 2^40 only (or an exact b)
  // and the dd tier for |e| ≤ 2^62: both stay below 2^-10.
  template <num_like Out, num_like InB, num_like InE>
  inline bool fp_attempt_pow(const InB& bi, const InE& ei, Out& out)
  {
    const double b{input_double(bi)}, e{input_double(ei)};
    if (!(b > 0))
      return false; // the integer path reports the domain
    double v, bound, y;
    if (!fpk::pow_k<fp_target<Out, fp_pow>>::pow(b, e, v, bound, y))
      return false;
    bound += v * (input_rel<InB> * __builtin_fabs(e) + input_rel<InE> * __builtin_fabs(y));
    return fp_decide(v, bound, out);
  }

  // ln Base at compile time, from the integer log, as a double-double.
  template <std::int64_t Base>
  inline constexpr ddk::dd ln_base = []
  {
    const ddk::fixed a{ddk::fixed{Base} << ddk::scale_bits};
    return ddk::of_fixed(log_fixed<ddk::scale_bits>(a, 0).Value, ddk::scale_bits);
  }();

  // Base^x = e^(x·ln Base).
  template <num_like Out, std::int64_t Base, num_like In>
  inline bool fp_attempt_pow_base(const In& xi, Out& out)
  {
    const double x{input_double(xi)};
    double       bound, y;
    const double v{fpk::pow_k<fp_target<Out, fp_pow_base>>::pow_ln(x, ln_base<Base>.Hi, ln_base<Base>.Lo,
                                                                   bound, y)};
    if constexpr (!fp_exact_input<In>)
      bound += v * input_rel<In> * __builtin_fabs(y);
    return fp_decide(v, bound, out);
  }
  // Whether the lean kernel of K goes first.
  template <num_like Out, typename K>
  inline constexpr bool lean_first = fp_bits<Out, K::Mag> <= K::LeanLimit;

  // An attempt's result, returned in registers from a cold call.
  template <num_like Out>
  struct dd_result
  {
    Out  Value;
    bool Ok;
  };

  // Exact results of cbrt, hypot and pow: a rational one lies on a boundary the kernels look at (for a directed mode
  // every point of Out, for the others a tie), and the integer path finds it in hundreds of cycles, or thousands.
  // So where a kernel leaves a result open, these look for one that is a double, by products whose errors must be 0.
  // NaN where they find none, or an argument is NaN.
  inline constexpr double none = __builtin_nan("");

  // The products below neither underflow nor overflow for magnitudes in this range.
  inline bool exact_range(double x) noexcept { return __builtin_fabs(x) >= 0x1p-300 && __builtin_fabs(x) <= 0x1p300; }
  inline bool exact_product(double x, double y, double p) noexcept { return __builtin_fma(x, y, -p) == 0; }

  // The root of a cube of 53 bits has at most 18: the float root, right in its first 21 or more, rounded to 20.
  inline double double_cbrt(double x) noexcept
  {
    const double c{static_cast<double>(__builtin_cbrtf(static_cast<float>(x)))}, t{c * 0x1.00000001p33};
    const double y{LIBQ_FP_BARRIER(t - LIBQ_FP_BARRIER(t - c))};
    return x == 0 || (exact_range(x) && exact_product(y * y, y, x)) ? y : none;
  }
  inline double double_hypot(double x, double y) noexcept
  {
    if (x == 0 || y == 0)
      return __builtin_fabs(x + y);
    const double p{x * x}, q{y * y};
    const auto   s{fpk::two_sum(p, q)};
    const double r{fpk::fp_sqrt(s.Hi)};
    return exact_range(x) && exact_range(y) && exact_product(x, x, p) && exact_product(y, y, q) && s.Lo == 0
             && exact_product(r, r, s.Hi)
           ? r
           : none;
  }
  // b^e with e = m/2^k: k square roots, then the power m by squaring. Every factor on the way divides the result,
  // so all of them are doubles when it is.
  inline double double_pow(double b, double e) noexcept
  {
    if (!(b > 0 && exact_range(b) && __builtin_fabs(e) <= 1024))
      return none;
    for (int k = 0; e != nearest_int(e); ++k, e *= 2)
    {
      const double r{fpk::fp_sqrt(b)};
      if (k == 10 || !exact_product(r, r, b))
        return none;
      b = r;
    }
    if (e < 0)
    {
      const double r{1 / b};
      if (!exact_product(r, b, 1))
        return none;
      b = r;
    }
    const auto times = [](double& y, double x)
    {
      const double p{y * x};
      const bool   exact{exact_product(y, x, p)};
      y = p;
      return exact;
    };
    double y{1};
    for (int m = static_cast<int>(__builtin_fabs(e)); m != 0;)
    {
      if ((m & 1) != 0 && !times(y, b))
        return none;
      m >>= 1;
      if (m != 0 && !times(b, b))
        return none;
    }
    return exact_range(y) ? y : none;
  }

  // In's value where it is a double, else NaN.
  template <num_like In>
  inline double exact_double(const In& x) noexcept
  {
    if constexpr (fp_exact_input<In>)
      return input_double(x);
    else if constexpr (small_index<In> && grid_numerator(notch_of<In>).bit_width() <= 53
                       && grid_denominator(notch_of<In>).bit_width() <= 53)
    {
      const auto   i{static_cast<double>(value_index<std::int64_t>(x))};
      const double n{i * notch_p<In>}, v{n / notch_q<In>};
      return exact_product(i, notch_p<In>, n) && exact_product(v, notch_q<In>, n) ? v : none;
    }
    else
      return none;
  }
  // Out at the exact value v, by its own rounding and range. (NaN, or a value it reports: false.)
  template <num_like Out>
  inline bool store_double(double v, Out& out)
  {
    if (!(v == v))
      return false;
    const auto r{Out::try_make(v)};
    if (r)
      out = *r;
    return r.has_value();
  }

  // The dd kernels' attempts: kernel.operator()<Set>(bound) is the value from a set (dd.hpp's lean or full),
  // and sets its bound. With Lean the lean set's first, then the full one's out of line;
  // else the full set's alone. exact(out), if given, looks for an exact result in between.
  // InRange: every value lies in Out's range (most_in_range).
  // kernel captures by value, so neither the inputs nor out leave registers on the fast path.
  struct no_exact
  {
    static bool operator()(auto&) noexcept { return false; }
  };
  template <num_like Out, class Set, bool InRange, typename Kernel>
  [[gnu::always_inline]] inline bool dd_attempt_with(const Kernel& kernel, Out& out)
  {
    double        bound;
    const ddk::dd v{kernel.template operator()<Set>(bound)};
    return dd_decide<Out, InRange>(v, bound, out);
  }
  // What follows the first attempt: exact, then with Full the full set's.
  template <num_like Out, bool Full, bool InRange, typename Kernel, typename Exact>
  inline bool dd_rest(const Kernel& kernel, const Exact& exact, Out& out)
  {
    const auto r{cold_call(
      [kernel, exact]
      {
        dd_result<Out> f{};
        f.Ok = exact(f.Value);
        if constexpr (Full)
          f.Ok = f.Ok || dd_attempt_with<Out, ddk::full, InRange>(kernel, f.Value);
        return f;
      })};
    if (r.Ok)
      out = r.Value;
    return r.Ok;
  }
  template <num_like Out, bool Lean, bool InRange, typename Kernel, typename Exact = no_exact>
  [[gnu::always_inline]] inline bool dd_attempts(const Kernel& kernel, Out& out, const Exact& exact = {})
  {
    if (dd_attempt_with<Out, std::conditional_t<Lean, ddk::lean, ddk::full>, InRange>(kernel, out))
      return true;
    if constexpr (Lean || !std::same_as<Exact, no_exact>)
      return dd_rest<Out, Lean, InRange>(kernel, exact, out);
    else
      return false;
  }

  // How far from an integer (from the middle between two, for a directed mode) dd_decide_parts lets u lie:
  // half a notch less 1.5 times the kernel's bound, and the margin.
  inline constexpr double parts_margin = 0x1p-40;
  constexpr double        parts_limit(double bound, double s) { return 0.5 - (bound * (1.5 * s) + parts_margin); }

  // The quick kernels of a double (dd.hpp), |x| ≤ Reach: the value, its bound where it is v.Hi, the most of that bound
  // for |x| ≤ Max, relative to the largest value, and what it leaves dd_decide_parts on a notch of 1/s.
  // (value is a template so that only a call computes the kernel's tables: a plain function would at every include.)
  template <typename K>
  struct quick_kernel
  {
    static constexpr bool Exists = false;
  };
  template <bool Cos>
  struct quick_trig_kernel
  {
    static constexpr bool   Exists = true;
    static constexpr double Reach  = 0x1p20;
    template <double Max>
    static constexpr double Most = ddk::up(ddk::quick_trig::Abs + ddk::quick_trig::Per * std::max(1.0, Max));
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_sincos<Cos, D>(k, scale);
    }
    template <double Max>
    static double bound(double) { return Most<Max>; }
    template <double Max>
    static double limit(double, double s) { return parts_limit(Most<Max>, s); }
  };
  template <>
  struct quick_kernel<fp_sin> : quick_trig_kernel<false>
  {
  };
  template <>
  struct quick_kernel<fp_cos> : quick_trig_kernel<true>
  {
  };
  struct quick_exp_kernel
  {
    static constexpr bool Exists = true;
    template <double>
    static constexpr double Most = ddk::quick_exp::Rel;
    template <double>
    static double bound(double v) { return ddk::quick_exp::Rel * v + fpk::tiny; }
    template <double>
    static double limit(double v, double s)
    {
      return __builtin_fma(v, -(1.5 * ddk::quick_exp::Rel) * s, 0.5 - parts_margin);
    }
  };
  template <>
  struct quick_kernel<fp_exp> : quick_exp_kernel
  {
    static constexpr double Reach = 700;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_exp_value<D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_exp2> : quick_exp_kernel
  {
    static constexpr double Reach = 1000;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_exp2_value<D>(k, scale);
    }
  };
  // tan's bound grows by (1 + |t|)², and is one while Most·(1 + |t|) ≤ 2^-32, as tan_bound (dd.hpp). Past that, next to a
  // pole, the full kernel follows.
  template <>
  struct quick_kernel<fp_tan>
  {
    static constexpr bool   Exists = true;
    static constexpr double Reach  = 0x1p20;
    template <double Max>
    static constexpr double Most = ddk::up(ddk::quick_tan::Abs + ddk::quick_tan::Per * std::max(1.0, Max));
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_tan_value<D>(k, scale);
    }
    template <double Max>
    static double bound(double t)
    {
      const double a{1 + __builtin_fabs(t)}, g{Most<Max> * a};
      return g <= 0x1p-32 ? g * a : __builtin_inf();
    }
    template <double Max>
    static double limit(double t, double s)
    {
      const double a{1 + __builtin_fabs(t)}, g{Most<Max> * a};
      return g <= 0x1p-32 ? __builtin_fma(g * a, -(1.5 * s), 0.5 - parts_margin) : 0;
    }
  };
  template <double Abs>
  struct quick_abs_kernel
  {
    static constexpr bool Exists = true;
    template <double>
    static constexpr double Most = Abs;
    template <double>
    static double bound(double) { return Abs; }
    template <double>
    static double limit(double, double s) { return parts_limit(Abs, s); }
  };
  template <>
  struct quick_kernel<fp_atan> : quick_abs_kernel<ddk::quick_atan::Abs>
  {
    static constexpr double Reach = 0x1p45;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_atan_value<D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_log> : quick_abs_kernel<ddk::quick_log::Abs>
  {
    static constexpr double Reach = 0x1p1000;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_log_value<D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_log2> : quick_abs_kernel<ddk::quick_logb::Abs2>
  {
    static constexpr double Reach = 0x1p1000;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_logb_value<D>(k, scale, ddk::consts<D>::Log2e);
    }
  };
  template <>
  struct quick_kernel<fp_log10> : quick_abs_kernel<ddk::quick_logb::Abs10>
  {
    static constexpr double Reach = 0x1p1000;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_logb_value<D>(k, scale, ddk::consts<D>::Log10e);
    }
  };
  template <>
  struct quick_kernel<fp_asinh> : quick_abs_kernel<ddk::quick_ahyp::Abs>
  {
    static constexpr double Reach = 0x1p500;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_ahyp_value<false, D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_acosh> : quick_abs_kernel<ddk::quick_ahyp::Abs>
  {
    static constexpr double Reach = 0x1p500;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_ahyp_value<true, D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_atanh> : quick_abs_kernel<ddk::quick_ahyp::Abs>
  {
    static constexpr double Reach = 1;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_atanh_value<D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_asin> : quick_abs_kernel<ddk::quick_asin::Abs>
  {
    static constexpr double Reach = 1;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_arc_value<false, D>(k, scale);
    }
  };
  template <>
  struct quick_kernel<fp_acos> : quick_abs_kernel<ddk::quick_asin::Abs>
  {
    static constexpr double Reach = 1;
    template <ddk::dd_type D = ddk::dd>
    [[gnu::always_inline]] static ddk::quick_parts value(double k, double scale)
    {
      return ddk::quick_arc_value<true, D>(k, scale);
    }
  };

  // Whether K's quick kernel goes first: x is a double, and the bound at most 1/16 of a notch or so.
  template <num_like Out, typename K, num_like In>
  inline constexpr bool quick_first = []
  {
    if constexpr (quick_kernel<K>::Exists && fp_exact_input<In>)
      return in_max<In> <= quick_kernel<K>::Reach
          && fp_bits<Out, K::Mag> <= fp_limit(quick_kernel<K>::template Most<in_max<In>>) - 1;
    else
      return false;
  }();

  // The quick kernel of K at a double k·scale. Where it leaves a result open, the full one follows: the lean one would
  // save little there. By value, so that nothing goes through memory where the compiler leaves it out of line.
  template <num_like Out, typename K, bool Inside, num_like In>
  inline dd_result<Out> quick_attempt(double k)
  {
    using quick = quick_kernel<K>;
    constexpr double scale{notch_p<In> / notch_q<In>};
    const auto       v{quick::value(k, scale)};
    dd_result<Out>   r{};
    if constexpr (decides_parts<Out>)
    {
      constexpr double s{notch_q<Out> / notch_p<Out>};
      r.Ok = dd_decide_parts<Out, Inside>(v, quick::template limit<in_max<In>>(v.P, s), r.Value);
    }
    else
      r.Ok = dd_decide<Out, Inside, true>(v.value(), quick::template bound<in_max<In>>(v.P), r.Value);
    if (r.Ok) [[likely]]
      return r;
    return cold_call(
      [k]
      {
        const double   x{k * scale};
        dd_result<Out> f{};
        // (Far past an end, dd_decide knows that end from the same kernel.)
        if constexpr (decides_parts<Out> && !Inside)
        {
          const ddk::dd w{quick::value(x, 1).value()};
          if (dd_decide<Out, Inside, true>(w, quick::template bound<in_max<In>>(w.Hi), f.Value))
          {
            f.Ok = true;
            return f;
          }
        }
        f.Ok = dd_attempts<Out, false, Inside>(
          [x]<class Set>(double& bound) { return K::template dd_value<Set>(ddk::dd{x, 0}, bound); }, f.Value);
        return f;
      });
  }

  // A one-input kernel K: its value, and the input's rounding times its slope.
  // Inside: every value of K over In lies in Out's range (inside_v in entry.hpp).
  template <num_like Out, typename K, bool Inside, num_like In>
  inline bool dd_attempt(const In& in, Out& out)
  {
    if constexpr (quick_first<Out, K, In>)
    {
      const auto r{quick_attempt<Out, K, Inside, In>(unscaled_double(in).Value)};
      if (r.Ok)
        out = r.Value;
      return r.Ok;
    }
    else
    {
      const ddk::dd x{dd_read(in)};
      return dd_attempts<Out, lean_first<Out, K>, most_in_range<Out, K>>(
        [x]<class Set>(double& bound)
        {
          const ddk::dd v{K::template dd_value<Set>(x, bound)};
          if constexpr (dd_input_rel<In> != 0)
            bound += dd_input_rel<In> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
          return v;
        },
        out,
        [in](Out& r) -> bool
        {
          if constexpr (std::same_as<K, fp_cbrt>)
            return store_double(double_cbrt(exact_double(in)), r);
          else
            return false;
        });
    }
  }

  template <num_like Out, num_like InY, num_like InX>
  inline bool dd_attempt_atan2(const InY& yi, const InX& xi, Out& out)
  {
    const ddk::dd y{dd_read(yi)}, x{dd_read(xi)};
    return dd_attempts<Out, lean_first<Out, fp_atan2>, most_in_range<Out, fp_atan2>>(
      [=]<class Set>(double& bound)
      {
        const ddk::dd v{Set::atan2(y, x, bound)};
        bound += dd_input_rel<InY> + dd_input_rel<InX>;
        return v;
      },
      out);
  }

  template <num_like Out, num_like InX, num_like InY>
  inline bool dd_attempt_hypot(const InX& xi, const InY& yi, Out& out)
  {
    const ddk::dd x{dd_read(xi)}, y{dd_read(yi)};
    return dd_attempts<Out, false, false>(
      [=]<class Set>(double& bound)
      {
        const ddk::dd v{ddk::hypot(x, y, bound)};
        bound += dd_input_rel<InX> * __builtin_fabs(x.Hi) + dd_input_rel<InY> * __builtin_fabs(y.Hi);
        return v;
      },
      out, [xi, yi](Out& r) { return store_double(double_hypot(exact_double(xi), exact_double(yi)), r); });
  }

  // tan: the input's rounding grows by sec² = 1 + t².
  template <num_like Out, num_like In>
  inline bool dd_attempt_tan(const In& in, Out& out)
  {
    if constexpr (quick_first<Out, fp_tan, In>)
      return dd_attempt<Out, fp_tan, false>(in, out);
    const ddk::dd x{dd_read(in)};
    return dd_attempts<Out, lean_first<Out, fp_tan>, most_in_range<Out, fp_tan>>(
      [x]<class Set>(double& bound)
      {
        const ddk::dd t{Set::tan(x, bound)};
        bound += dd_input_rel<In> * __builtin_fabs(x.Hi) * (1 + t.Hi * t.Hi);
        return t;
      },
      out);
  }

  // The quick kernel's bound, relative; the decision takes 1.5 times it, which covers what quickPow_near proves (dd.hpp).
  template <num_like InE>
  inline constexpr double quick_pow_rel = ddk::up(9e-20 + 8e-21 * in_max<InE>);
  template <num_like Out, num_like InB, num_like InE>
  inline constexpr bool quick_pow_first = []
  {
    if constexpr (fp_exact_input<InB> && fp_exact_input<InE> && decides_parts<Out>)
      return in_max<InE> <= 0x1p33 && fp_bits<Out, fp_pow::Mag> <= fp_limit(quick_pow_rel<InE>) - 1;
    else
      return false;
  }();

  // pow = e^(e·ln b), as in the double tier; e·ln b within the exp range (else no bound).
  // ln b within the log's bound Bl moves y = e·ln b by |e|·Bl, the product rounds within mul_err of |y|,
  // and e^y adds its own error, all relative to v. The inputs' roundings add |e|·rel(b) and |y|·rel(e).
  template <num_like Out, num_like InB, num_like InE>
  inline bool dd_attempt_pow(const InB& bi, const InE& ei, Out& out)
  {
    const ddk::dd b{dd_read(bi)}, e{dd_read(ei)};
    if (!(b.Hi > 0))
      return false;
    const auto exact  = [bi, ei](Out& r) { return store_double(double_pow(exact_double(bi), exact_double(ei)), r); };
    const auto kernel = [b, e]<class Set>(double& bound)
    {
      const ddk::dd l{Set::log_of(ddk::log_reduce(b))};
      const ddk::dd y{ddk::mul(l, e)};
      const double  L{__builtin_fabs(y.Hi)};
      if (!(L <= 700))
      {
        bound = __builtin_inf();
        return ddk::dd{0, 0};
      }
      const ddk::dd v{Set::exp_value(y)};
      bound = __builtin_fabs(v.Hi)
                * (Set::exp_rel(y.Hi) + __builtin_fabs(e.Hi) * Set::log_bound(l.Hi) * (1 + 0x1p-40) + ddk::mul_err * L
                   + dd_input_rel<InB> * __builtin_fabs(e.Hi) + dd_input_rel<InE> * L)
            + fpk::tiny;
      return v;
    };
    if constexpr (quick_pow_first<Out, InB, InE>)
    {
      constexpr double s{notch_q<Out> / notch_p<Out>};
      const auto       v{ddk::quick_pow_value<ddk::dd>(b.Hi, e.Hi)};
      const double     limit{__builtin_fma(v.V.P, -(1.5 * quick_pow_rel<InE>) * s, 0.5 - parts_margin)};
      if (__builtin_fabs(v.Y) <= 700 && dd_decide_parts<Out, false>(v.V, limit, out)) [[likely]]
        return true;
      return dd_rest<Out, true, false>(kernel, exact, out);
    }
    else
      return dd_attempts<Out, lean_first<Out, fp_pow>, most_in_range<Out, fp_pow>>(kernel, out, exact);
  }

  // Base^x = e^(x·ln Base): ln Base within 2^-104 and the product's mul_err.
  // x·ln Base within the exp range (else the integer path decides).
  template <num_like Out, std::int64_t Base, num_like In>
  inline bool dd_attempt_pow_base(const In& xi, Out& out)
  {
    const ddk::dd x{dd_read(xi)};
    const ddk::dd y{ddk::mul(x, ln_base<Base>)};
    const double  L{__builtin_fabs(y.Hi)};
    if (!(L <= 700))
      return false;
    return dd_attempts<Out, lean_first<Out, fp_pow_base>, most_in_range<Out, fp_pow_base>>(
      [=]<class Set>(double& bound)
      {
        const ddk::dd v{Set::exp_value(y)};
        bound = __builtin_fabs(v.Hi) * (Set::exp_rel(y.Hi) + (ddk::mul_err + ddk::table_err + dd_input_rel<In>) * L)
              + fpk::tiny;
        return v;
      },
      out, [xi](Out& r) { return store_double(double_pow(static_cast<double>(Base), exact_double(xi)), r); });
  }
#else
  template <num_like Out, num_like... Ins>
  inline constexpr bool dd_tier = false;
#endif

} // namespace q::math::detail::engine

#endif // LIBQ_MATH_DETAIL_TIERS_HPP
