// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_MATH_DETAIL_ADAPTIVE_HPP
#define LIBQ_MATH_DETAIL_ADAPTIVE_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <expected>
#include <utility>
#if LIBQ_MATH_INSTRUMENT
  #include <atomic>
  #include <cstdint>
#endif

// The adaptive math engine's foundation: correctly rounded results on any output grid,
// at a precision chosen from that grid.
//
// A core computes f(x) in signed fixed point Q.W (an integer Y standing for Y·2^-W) and says how far off it may be:
// the true value lies within Error·2^-W of Y (an `approx`).
// `decide` maps both ends of that interval onto the output grid under the grid's rounding mode.
// When they land on the same slot, that slot is the correctly rounded result,
// whichever core, tier or precision produced it.
// When they straddle a rounding boundary, the driver (`evaluate`) runs the core again at twice the precision
// (Ziv's strategy).
//
// A result can land exactly on a boundary only where it is rational:
// at a few exact inputs (exp(0), log(1), √(9/4), ...), which the cores return with Error 0.
// Every other result is irrational, so the escalation ends at some precision,
// though no bound on it is known for an arbitrary grid.
// A cap stops it: past the cap the result is the slot nearest Y,
// the same in every build but not proven to be the correctly rounded one.
//
// Everything here is constexpr and every value is computed in integers
// (wide_int; doubles only size series lengths and error bounds, with margins),
// so a result is the same at compile time and at runtime.
#if LIBQ_MATH_INSTRUMENT
namespace q::math
{
  // The engine's run-time instruments (LIBQ_MATH_INSTRUMENT):
  // calls that reached the integer path, its deep steps,
  // and results still undecided at the cap, stored as the nearest slot (guesses).
  // IntegerOnly sends every call to the integer path, past the double and dd tiers.
  // Constant evaluation counts nothing.
  struct driver_probe
  {
    std::atomic<std::uint64_t> IntegerRuns{0}, Deep{0}, Guesses{0};
    std::atomic<bool>          IntegerOnly{false};
  };
  inline driver_probe driver;
} // namespace q::math
#endif

// The integer path's general steps (decide, fast_index), where the double and dd tiers come first: compiled for
// size, as calls rarely reach them, which takes 5-7 % off the compile of a math-heavy program. Without an FPU every
// call takes them, and they stay as they are. (decide_fast, exact_index and store stay too: compiled for size, the
// calls that reach the integer path run up to 26 % longer.)
#ifndef LIBQ_MATH_NO_FP
  #define LIBQ_ENGINE_COLD [[gnu::cold]]
#else
  #define LIBQ_ENGINE_COLD
#endif

namespace q::math::detail::engine
{
  using namespace ::q::detail;

  // Signed fixed point with at least Bits value bits
  // (the word of a Q.W value whose magnitude stays below 2^(Bits − W)).
  template <int Bits>
  using fixed_t = wide_sint<limbs_for_bits(Bits + 1)>;

  template <typename T>
  inline constexpr std::size_t limbs_of = sizeof(T) / sizeof(std::uint64_t);

  // The same value in a word of twice the limbs (for products and shifted dividends).
  template <std::size_t K>
  using twice_t = wide_sint<2 * K>;

  // |v|.
  template <std::size_t K>
  constexpr wide_uint<K> magnitude(const wide_sint<K>& v) noexcept
  {
    return wide_uint<K>{v.negative() ? -v : v};
  }

  // a·b, all 2K limbs.
  // (Not limb::mul_basecase: with fast_index on the same kernels the math_decimal workload grows.)
  template <std::size_t K>
  constexpr wide_uint<2 * K> full_product(const wide_uint<K>& a, const wide_uint<K>& b) noexcept
  {
    wide_uint<2 * K> r{};
    if constexpr (K == 1)
    {
      const limb::pair<std::uint64_t> p{limb::mul(a.Word[0], b.Word[0])};
      r.Word[0] = p.Lo;
      r.Word[1] = p.Hi;
    }
    else if constexpr (K == 2) // the four partial products, each sum within its 128 bits
    {
      using pair = limb::pair<std::uint64_t>;
      const pair p00{limb::mul(a.Word[0], b.Word[0])};
      pair       p01{limb::mul(a.Word[0], b.Word[1])};
      pair       p10{limb::mul(a.Word[1], b.Word[0])};
      pair       p11{limb::mul(a.Word[1], b.Word[1])};
      auto add = [](pair& p, std::uint64_t v)
      {
        std::uint64_t c{0};
        p.Lo = limb::add_carry(p.Lo, v, c);
        p.Hi += c;
      };
      add(p01, p00.Hi);
      add(p10, p01.Lo);
      add(p11, p01.Hi);
      add(p11, p10.Hi);
      r.Word[0] = p00.Lo;
      r.Word[1] = p10.Lo;
      r.Word[2] = p11.Lo;
      r.Word[3] = p11.Hi;
    }
    else
      for (std::size_t i = 0; i < K; ++i)
      {
        std::uint64_t carry{0};
        for (std::size_t j = 0; j < K; ++j)
        {
          const limb::pair<std::uint64_t> t{limb::mul(a.Word[i], b.Word[j])};
          std::uint64_t                   c1{0}, c2{0};
          std::uint64_t                   v{limb::add_carry(r.Word[i + j], t.Lo, c1)};
          v             = limb::add_carry(v, carry, c2);
          r.Word[i + j] = v;
          carry         = t.Hi + c1 + c2;
        }
        r.Word[i + K] = carry;
      }
    return r;
  }

  // Q.W arithmetic. Products and quotients truncate toward zero:
  // each is within one unit 2^-W of the true value, and a series' shrinking terms reach 0.
  template <std::size_t K>
  constexpr wide_sint<K> mul_q(const wide_sint<K>& a, const wide_sint<K>& b, int W) noexcept
  {
    if constexpr (K == 1)
    {
      // One limb: the 128-bit product of the magnitudes, shifted.
      const bool                      na{a.negative()}, nb{b.negative()};
      const std::uint64_t             ma{na ? std::uint64_t{0} - a.Word[0] : a.Word[0]};
      const std::uint64_t             mb{nb ? std::uint64_t{0} - b.Word[0] : b.Word[0]};
      const limb::pair<std::uint64_t> p {limb::mul(ma, mb)};
      const std::uint64_t m{W == 0 ? p.Lo : W < 64 ? (p.Lo >> W) | (p.Hi << (64 - W)) : p.Hi >> (W - 64)};
      wide_sint<1>        r;
      r.Word[0] = (na != nb) ? std::uint64_t{0} - m : m;
      return r;
    }
    else
    {
      const bool             na  {a.negative()}, nb{b.negative()};
      const wide_uint<2 * K> prod{full_product(magnitude(a), magnitude(b))};
      const std::size_t      ws  {static_cast<std::size_t>(W / 64)};
      const int              bs  {W % 64};
      wide_uint<K>           m;
      for (std::size_t i = 0; i < K; ++i)
      {
        const std::uint64_t lo{i + ws < 2 * K ? prod.Word[i + ws] : 0};
        const std::uint64_t hi{i + ws + 1 < 2 * K ? prod.Word[i + ws + 1] : 0};
        m.Word[i] = bs == 0 ? lo : (lo >> bs) | (hi << (64 - bs));
      }
      const wide_sint<K> r{m};
      return na != nb ? -r : r;
    }
  }

  // A magnitude m < 2^W at scale W as a fraction of the whole word, m·2^(64K − W):
  // a product by it is the product's high half, the same bits as mul_q's with no shift
  // (⌊a·m·2^-W⌋ = ⌊a·m·2^(64K − W)·2^-64K⌋).
  // For a factor many products share: a series' argument.
  template <std::size_t K>
  struct fraction
  {
    wide_uint<K> Word;
    constexpr fraction(const wide_uint<K>& m, int W) noexcept : Word{m << (64 * static_cast<int>(K) - W)} {}

    friend constexpr wide_uint<K> operator*(const wide_uint<K>& a, const fraction& f) noexcept
    {
      const wide_uint<2 * K> p{full_product(a, f.Word)};
      wide_uint<K>           r;
      std::copy_n(p.Word + K, K, r.Word);
      return r;
    }
  };

  // a / b at scale 2^W. Pre: b != 0.
  template <std::size_t K>
  constexpr wide_sint<K> div_q(const wide_sint<K>& a, const wide_sint<K>& b, int W) noexcept
  {
    using D = twice_t<K>;
    return static_cast<wide_sint<K>>((D{a} << W) / D{b});
  }

  // 2^W as a Q.W one.
  template <std::size_t K>
  constexpr wide_sint<K> one_q(int W) noexcept
  {
    return wide_sint<K>{1} << W;
  }

  // An error bound v·2^-n, rounded down (callers add 1): 0 once n ≥ 64, where the shift itself would be undefined.
  constexpr std::uint64_t shr_bound(std::uint64_t v, int n) noexcept { return n < 64 ? v >> n : 0; }

  // v rounded to the nearest multiple of 2^-sh (half away from zero), shifted down by sh:
  // changes the scale from 2^(W+sh) to 2^W within ½ unit.
  template <std::size_t K>
  constexpr wide_sint<K> round_shift(const wide_sint<K>& v, int sh) noexcept
  {
    if (sh <= 0)
      return v << (-sh);
    // |v| >> sh, plus the bit below.
    const wide_uint<K> m{magnitude(v)};
    wide_uint<K>       q{m >> sh};
    const std::size_t  w{static_cast<std::size_t>((sh - 1) / 64)};
    if (w < K && ((m.Word[w] >> ((sh - 1) % 64)) & 1u) != 0)
      q += wide_uint<K>{1};
    const wide_sint<K> r{q};
    return v.negative() ? -r : r;
  }

  // Exact values into fixed point.

  // n/d (d > 0) rounded to nearest, half away from zero; one-limb divisions when d fits a limb.
  template <std::size_t K>
  constexpr wide_sint<K> nearest_div(const wide_sint<K>& n, std::uint64_t d) noexcept
  {
    if (std::has_single_bit(d)) // a power-of-two notch: no division
      return round_shift(n, std::countr_zero(d));
    const bool neg{n.negative()};
    const auto [q, r] = divmod_small(wide_uint<K>{neg ? -n : n}, d);
    wide_sint<K> m{q};
    if (r >= d - r)
      m += wide_sint<K>{1}; // 2r ≥ d
    return neg ? -m : m;
  }
  template <std::size_t K>
  constexpr wide_sint<K> nearest_div(const wide_sint<K>& n, const wide_sint<K>& d) noexcept
  {
    return bit_width_of(d) <= 64 ? nearest_div(n, d.Word[0]) : rounded_div<round_mode::nearest>(n, d);
  }

  // x·2^W rounded to the nearest integer (half away from zero), within ½ unit, for a W known only at runtime.
  // KI limbs must hold Num·2^W and Den·2^-W.
  template <std::size_t K, std::size_t KI, std::size_t E>
  constexpr wide_sint<K> to_q_at(const wide_rational<E>& x, int W) noexcept
  {
    using I = wide_sint<KI>;
    I n{x.Num}, d{x.Den};
    if (W >= 0)
      n = n << W;
    else
      d = d << (-W);
    return static_cast<wide_sint<K>>(nearest_div(n, d));
  }
  // The same for a W known at compile time.
  template <int W, std::size_t K, std::size_t E>
  constexpr wide_sint<K> to_q(const wide_rational<E>& x) noexcept
  {
    if constexpr (W >= 0)
    {
      using I = wide_sint<limbs_for_bits(64 * static_cast<int>(E) + W)>; // |x.Num|·2^W < 2^(64E − 1 + W)
      if constexpr (E == 1) // the denominator fits a limb
        return static_cast<wide_sint<K>>(nearest_div(I{x.Num} << W, x.Den.Word[0]));
      else
        return to_q_at<K, limbs_of<I>>(x, W);
    }
    else
      return to_q_at<K, std::max(E, K) + limbs_for_bits(-W) + 1>(x, W);
  }

  // ⌊log2 |x|⌋ for x != 0.
  template <std::size_t E>
  constexpr int floor_log2(const wide_rational<E>& x) noexcept
  {
    using I = wide_sint<E>;
    const I  n{abs(x.Num)};
    const I& d{x.Den};
    int      e{bit_width_of(n) - bit_width_of(d)};
    // n/d ≥ 2^e  ⇔  n ≥ d·2^e (or n·2^-e ≥ d).
    const bool ge{e >= 0 ? n >= (d << e) : (n << (-e)) >= d};
    return ge ? e : e - 1;
  }

  // Output precision.
  // out_bits: fractional bits that resolve Out's notch (2^-out_bits ≤ notch/2).
  // mag_bits: integer bits of Out's largest value.
  template <num_like Out>
  inline constexpr int out_bits = []
  {
    if constexpr (!notched<Out>)
      return 64;
    else
    {
      // notch = p/q: need 2^-b ≤ p/(2q), i.e. b ≥ log2(2q/p).
      const grid_int p{grid_numerator(notch_of<Out>)}, q{grid_denominator(notch_of<Out>)};
      return std::max(bit_width_of(q) - bit_width_of(p) + 2, 0);
    }
  }();

  template <num_like Out>
  inline constexpr int mag_bits = std::max(grid_magnitude_bits<Out>, 0);

  // approx: a core's result, the true value lies in [(Value − Error)·2^-Scale, (Value + Error)·2^-Scale].
  // Error 0 means exact.
  template <std::size_t K>
  struct approx
  {
    wide_sint<K>  Value;
    int           Scale;
    std::uint64_t Error;

    // Stand-ins that decide reads like any other approx:
    // ±2^(KMax+2) exactly, past every output whose magnitude is below 2^KMax;
    // [0, 2^-(S+1)] for a value below that; and an error past every width (undecided).
    static constexpr approx beyond(bool negative, int KMax) noexcept
    {
      return {wide_sint<K>{negative ? -1 : 1}, -(KMax + 2), 0};
    }
    static constexpr approx below(int S) noexcept { return {wide_sint<K>{1}, S + 2, 1}; }
    static constexpr approx unresolved(int S) noexcept { return {wide_sint<K>{0}, S, ~std::uint64_t{0}}; }
  };

  // v at scale S within err units (a double of any size): past 2^Bits units v moves to a coarser scale until the
  // bound fits (halving a double is exact; the shift rounds within ½, so 2 more units).
  template <int Bits, std::size_t K>
  constexpr approx<K> approx_within(const wide_sint<K>& v, int S, double err) noexcept
  {
    int sh{0};
    while (!(err < ::q::detail::ldexp(1.0, Bits)))
    {
      err *= 0.5;
      ++sh;
    }
    if (sh == 0)
      return {v, S, static_cast<std::uint64_t>(err)};
    return {round_shift(v, sh), S - sh, static_cast<std::uint64_t>(err) + 2};
  }

  // decide: the slot offset of an approx on Out's grid under Out's rounding mode,
  // when both ends of its error interval round to the same slot.
  template <num_like Out>
  inline constexpr round_mode out_rounding = rounding_of(policy_of<Out>);

  // Limbs for the exact value Y/2^W of a K-limb approx, with room for the product with Out's notch in exact_index.
  template <num_like Out, std::size_t K>
  inline constexpr std::size_t decide_limbs = K + 1 + exact_limbs<Out>;

  template <num_like Out, std::size_t K>
  struct decision
  {
    bool                            Decided;
    wide_sint<decide_limbs<Out, K>> Index; // Out's slot offset (may be out of range)
  };

  // Y·2^-W as an exact value in KR limbs.
  template <std::size_t KR, std::size_t K>
  constexpr wide_rational<KR> scaled_rational(const wide_sint<K>& y, int W) noexcept
  {
    using I = wide_sint<KR>;
    if (W < 0)
      return {I{y} << (-W), I{1}}; // a scale past the units: Y·2^|W|
    return {I{y}, I{1} << W};
  }

  // The fast index: a notch p/q with p in 64 bits and q = Q·2^Shift with Q in 64 bits (Shift = 0 where q is),
  // which holds every notch 2^-k and 10^-k to 10^-27, and a scale past Shift.
  // value/notch = Y·q/(p·2^Scale) = Y·Q/(p·2^S), S = Scale − Shift ≥ 1: split Y·Q = A·2^S + R,
  // then A = B·p + r with one-limb divisions; the rounding reads r and R exactly (see below).
  struct notch_factors
  {
    bool          Ok;
    std::uint64_t P, Q;
    int           Shift;
  };
  template <num_like Out>
  inline constexpr notch_factors fast_notch = []
  {
    static_assert(notched<Out>); // (decide and quick_slot: a notched Out's slots)
    const grid_int p{grid_numerator(notch_of<Out>)}, q{grid_denominator(notch_of<Out>)};
    const int      shift{std::max(bit_width_of(q) - 64, 0)};
    const auto     r{grid_int::divmod(q, grid_int::shl(grid_int{1}, shift))};
    if (!p.fits_limb() || !r.Remainder.is_zero())
      return notch_factors{};
    return notch_factors{true, static_cast<std::uint64_t>(p), static_cast<std::uint64_t>(r.Quotient), shift};
  }();

  // Whether the fast index applies to a K-limb approx: the notch, and Out's slots within its K + 2 limbs.
  template <num_like Out, std::size_t K>
  inline constexpr bool fast_slots = fast_notch<Out>.Ok && bit_width_of(slot_base<Out>) < 64 * static_cast<int>(K + 2) - 1
                                  && bit_width_of(steps_of<Out>()) < 64 * static_cast<int>(K + 2) - 1;

  // v / d for a small positive d, truncating toward zero (series terms).
  template <std::size_t K>
  constexpr wide_sint<K> div_small(const wide_sint<K>& v, std::uint64_t d) noexcept
  {
    const bool         neg{v.negative()};
    const wide_sint<K> q{divmod_small(wide_uint<K>{neg ? -v : v}, d).Quotient};
    return neg ? -q : q;
  }

  // The rounding step of fast_index: the magnitude's quotient b by p, its remainder r,
  // and how the shifted-out part R compares with half a unit (−1 below, 0 equal, 1 above; R == 0 known separately).
  template <round_mode M>
  constexpr bool
  round_up(bool neg, std::uint64_t b0, std::uint64_t r, std::uint64_t p, bool low_zero, int low_vs_half) noexcept
  {
    remainder_class c{(r == 0 && low_zero) ? remainder_class::zero : remainder_class::below_half};
    if constexpr (M == round_mode::nearest || M == round_mode::half_even)
    {
      const std::uint64_t d{p - r}; // r + R against p/2, R the shifted-out part
      if (r > d || (r == d && !low_zero))
        c = remainder_class::above_half;
      else if (r == d)
        c = remainder_class::half;
      else if (r + 1 == d)
        c = low_vs_half < 0  ? remainder_class::below_half
          : low_vs_half == 0 ? remainder_class::half
                             : remainder_class::above_half;
    }
    return rounds_away(M, neg, c, (b0 & 1u) != 0);
  }

  // Out's slot offset of y·2^-Scale (Scale > fast_notch's Shift) rounded by M, as value-index rounding
  // (the sign rules of rounded_div).
  template <num_like Out, round_mode M, std::size_t K>
  LIBQ_ENGINE_COLD constexpr wide_sint<K + 2> fast_index(const wide_sint<K>& y, int Scale) noexcept
  {
    // On limb arrays: |y|·q, the part above 2^S divided by p,
    // and the part below read as the half-unit bit (bit S−1) plus a sticky bit for the rest.
    using J = wide_sint<K + 2>;
    constexpr std::size_t   N  {K + 1};
    constexpr std::uint64_t p  {fast_notch<Out>.P};
    constexpr std::uint64_t q  {fast_notch<Out>.Q};
    const int               S  {Scale - fast_notch<Out>.Shift};
    const bool              neg{y.negative()};
    const wide_uint<K>      mag{neg ? -y : y};
    std::uint64_t           a[N];
    a[K] = limb::mul_1(a, mag.Word, K, q);
    auto bit = [&](int i) -> bool
    {
      const std::size_t w{static_cast<std::size_t>(i / 64)};
      return w < N && ((a[w] >> (i % 64)) & 1u) != 0;
    };
    // Any bit set below position n?
    auto sticky = [&](int n) -> bool
    {
      const std::size_t full{static_cast<std::size_t>(n / 64)};
      for (std::size_t w = 0; w < full && w < N; ++w)
        if (a[w] != 0)
          return true;
      const int rest{n % 64};
      return full < N && rest != 0 && (a[full] & ((std::uint64_t{1} << rest) - 1)) != 0;
    };
    const bool half_bit{bit(S - 1)}, below_half{sticky(S - 1)};
    const bool low_zero{!half_bit && !below_half};
    const int  vs_half {!half_bit ? -1 : below_half ? 1 : 0};
    // hi = a >> S
    std::uint64_t hi[N];
    limb::shift_right(hi, N, a, N, S);
    std::uint64_t r{0};
    if constexpr (p != 1)
      r = limb::div_1(hi, hi, N, p);
    J m{0};
    std::copy_n(hi, N, m.Word);
    if (round_up<M>(neg, hi[0], r, p, low_zero, vs_half))
      m += J{1};
    constexpr J base{static_cast<J>(slot_base<Out>)};
    return (neg ? -m : m) - base;
  }

  // The one-pass decision, for fast_index's notches and scales and an error e > 0 (q for Q, S for Scale − Shift).
  // On the magnitude u = |y|·q (plus half a slot, p·2^(S−1), for the nearest modes)
  // the slot cells are [j·D, (j+1)·D), D = p·2^S.
  // When both ends u ∓ e·q lie strictly inside one cell, every value of the interval rounds to the same slot
  // under every rule, ties included, so this is the slot fast_index gives at each end:
  // from one product, two shifts and one short division by p.
  // Otherwise false, and decide asks fast_index at both ends.
  // (Its limb loops stay written out: on limb::mul_1 / shift_right / div_1, shared with fast_index,
  // the math_integer workload grows by about 10%.)
  template <num_like Out, round_mode M, std::size_t K>
  constexpr bool decide_fast(const wide_sint<K>& y, std::uint64_t e, int Scale, wide_sint<K + 2>& index) noexcept
  {
    using J = wide_sint<K + 2>;
    constexpr std::size_t   N      {K + 1}; // |y|·q fits K + 1 limbs
    constexpr std::uint64_t p      {fast_notch<Out>.P};
    constexpr std::uint64_t q      {fast_notch<Out>.Q};
    const int               S      {Scale - fast_notch<Out>.Shift};
    constexpr bool          nearest{M == round_mode::nearest || M == round_mode::half_even};
    const bool              neg    {y.negative()};
    const wide_uint<K>      mag{neg ? -y : y};
    std::uint64_t           u[N]{};
    {
      std::uint64_t carry{0};
      for (std::size_t i = 0; i < K; ++i)
      {
        const limb::pair<std::uint64_t> t{limb::mul(mag.Word[i], q)};
        std::uint64_t                   c{0};
        u[i]  = limb::add_carry(t.Lo, carry, c);
        carry = t.Hi + c;
      }
      u[K] = carry;
    }
    if constexpr (nearest) // + p·2^(S−1)
    {
      const std::size_t w{static_cast<std::size_t>((S - 1) / 64)};
      const int         b{(S - 1) % 64};
      if (w >= N)
        return false;
      std::uint64_t carry{0};
      u[w] = limb::add_carry(u[w], p << b, carry);
      if (w + 1 < N)
        u[w + 1] = limb::add_carry(u[w + 1], b == 0 ? 0 : p >> (64 - b), carry);
      for (std::size_t i = w + 2; i < N; ++i)
        u[i] = limb::add_carry(u[i], std::uint64_t{0}, carry);
      if (carry != 0)
        return false;
    }
    // The ends u − E and u + E, E = e·q.
    const limb::pair<std::uint64_t> E{limb::mul(e, q)};
    std::uint64_t                   lo[N], hi[N];
    {
      std::uint64_t borrow{0}, carry{0};
      for (std::size_t i = 0; i < N; ++i)
      {
        const std::uint64_t ei{i == 0 ? E.Lo : i == 1 ? E.Hi : 0};
        lo[i] = limb::sub_borrow(u[i], ei, borrow);
        hi[i] = limb::add_carry(u[i], ei, carry);
      }
      if (borrow != 0 || carry != 0)
        return false; // near 0, or past the limbs
    }
    // Shifted down by S: the cell index times p, plus the offset within.
    const std::size_t ws         {static_cast<std::size_t>(S / 64)};
    const int         bs         {S % 64};
    bool              low_nonzero{false}; // lo below 2^S
    for (std::size_t i = 0; i < ws && i < N; ++i)
      low_nonzero = low_nonzero || lo[i] != 0;
    if (ws < N && bs != 0)
      low_nonzero = low_nonzero || (lo[ws] & ((std::uint64_t{1} << bs) - 1)) != 0;
    std::uint64_t hl[N]{}, hh[N]{};
    for (std::size_t i = 0; i + ws < N; ++i)
    {
      const std::uint64_t l0{lo[i + ws]}, l1{i + ws + 1 < N ? lo[i + ws + 1] : 0};
      const std::uint64_t h0{hi[i + ws]}, h1{i + ws + 1 < N ? hi[i + ws + 1] : 0};
      hl[i] = bs == 0 ? l0 : (l0 >> bs) | (l1 << (64 - bs));
      hh[i] = bs == 0 ? h0 : (h0 >> bs) | (h1 << (64 - bs));
    }
    // δ = hh − hl, one limb at most.
    std::uint64_t delta;
    {
      std::uint64_t borrow{0}, d[N];
      for (std::size_t i = 0; i < N; ++i)
        d[i] = limb::sub_borrow(hh[i], hl[i], borrow);
      for (std::size_t i = 1; i < N; ++i)
        if (d[i] != 0)
          return false;
      delta = d[0];
    }
    // B = ⌊hl/p⌋, r = hl mod p: same cell when r + δ < p; strictly inside when lo is not on the cell's lower edge.
    std::uint64_t r{0};
    if constexpr (p != 1)
      for (std::size_t i = N; i-- > 0;)
      {
        const limb::pair<std::uint64_t> d{limb::div(r, hl[i], p)};
        hl[i] = d.Hi;
        r     = d.Lo;
      }
    if (!(delta < p - r))
      return false;
    if (r == 0 && !low_nonzero)
      return false;
    // Strictly inside: ⌊u/D⌋ = B and ⌈u/D⌉ = B + 1.
    // Rounding the magnitude up is ceil for a positive value and floor for a negative one.
    // Then the offset ±B − base, on the limbs.
    std::uint64_t up{0};
    if constexpr (!nearest && M != round_mode::trunc)
      up = (M == round_mode::ceil) != neg ? 1 : 0;
    constexpr J   base{static_cast<J>(slot_base<Out>)};
    std::uint64_t carry{up}, sign_borrow{0}, borrow{0};
    for (std::size_t i = 0; i < N + 1; ++i)
    {
      std::uint64_t w{limb::add_carry(i < N ? hl[i] : std::uint64_t{0}, std::uint64_t{0}, carry)}; // B (+1)
      if (neg)
        w = limb::sub_borrow(std::uint64_t{0}, w, sign_borrow);
      index.Word[i] = limb::sub_borrow(w, static_cast<std::uint64_t>(base.Word[i]), borrow);
    }
    return true;
  }

  template <num_like Out, std::size_t K>
  LIBQ_ENGINE_COLD constexpr decision<Out, K> decide(const approx<K>& a) noexcept
  {
    constexpr round_mode M{out_rounding<Out>};
    using I = wide_sint<decide_limbs<Out, K>>;
    const wide_sint<K> e{a.Error};
    auto               index = [&](const wide_sint<K>& y) -> I
    {
      if constexpr (fast_slots<Out, K>)
        if (a.Scale > fast_notch<Out>.Shift)
          return static_cast<I>(fast_index<Out, M>(y, a.Scale));
      return static_cast<I>(exact_index<Out, M>(scaled_rational<decide_limbs<Out, K>>(y, a.Scale)).Index);
    };
    if (a.Error == 0)
      return {true, index(a.Value)};
    // "unresolved" (~std::uint64_t{0}) at every width, and an error past wide_sint<1>'s range,
    // which would come out negative and invert the interval: undecided.
    if (a.Error == ~std::uint64_t{0} || (K == 1 && !std::in_range<std::int64_t>(a.Error))) [[unlikely]]
      return {false, I{}};
    const I lo{index(a.Value - e)}, hi{index(a.Value + e)};
    // Both ends past the same end of Out's range also decide:
    // the policy (clamp, or an overflow report) sees the same thing for every value there.
    // Not under wrap: it folds each value there to a different point.
    if constexpr (has_flag(policy_of<Out>, wrap))
      return {lo == hi, lo};
    constexpr I count{static_cast<I>(steps_of<Out>())};
    const bool  below{lo.negative() && hi.negative()};
    const bool  above{count < lo && count < hi};
    return {lo == hi || below || above, lo};
  }

  // decide_fast where it applies: the slot in K + 2 limbs, which store takes directly
  // (decide's index is sized for exact_index's worst case).
  template <num_like Out, std::size_t K>
  constexpr bool quick_slot(const approx<K>& a, wide_sint<K + 2>& index) noexcept
  {
    if constexpr (fast_slots<Out, K>)
      return a.Scale > fast_notch<Out>.Shift && a.Error != 0 && a.Error != ~std::uint64_t{0}
          && decide_fast<Out, out_rounding<Out>>(a.Value, a.Error, a.Scale, index);
    else
      return false;
  }

  // The slot nearest the approx's midpoint under Out's rounding (the capped escalation's answer).
  template <num_like Out, std::size_t K>
  constexpr auto nearest_index(const approx<K>& a) noexcept
  {
    using I = wide_sint<decide_limbs<Out, K>>;
    return static_cast<I>(
      exact_index<Out, out_rounding<Out>>(scaled_rational<decide_limbs<Out, K>>(a.Value, a.Scale)).Index);
  }

  // store: Out at slot offset `index`.
  // In range it is a raw; out of range the grid point goes through the policy cascade (clamp, wrap or report),
  // as any assignment. Policy is Out's, optionally with an error sink.

  // Whether slot offset i lies in Out's range.
  template <num_like Out, typename I>
  constexpr bool in_slots(const I& i) noexcept
  {
    constexpr I count{static_cast<I>(steps_of<Out>())};
    return !i.negative() && !(count < i);
  }

  template <num_like Out, std::size_t K, typename P>
  constexpr Out store(const wide_sint<K>& index, P&& policy)
  {
    static_assert(integer_storage<Out>); // slots: a lattice
    if (in_slots<Out>(index)) [[likely]]
      return Out::from_raw(raw_of_slot<Out>(index), unsafe);
    // Past Out's range: the grid point (index + Lower/Notch)·Notch, exact,
    // through Out's assignment (its policy clamps, wraps or reports).
    constexpr std::size_t KK{std::max(K, exact_limbs<Out>)};
    using J = wide_sint<KK>;
    return store_exact_into<Out>(
      wide_rational<KK>{(J{index} + static_cast<J>(slot_base<Out>)) * static_cast<J>(grid_numerator(notch_of<Out>)),
                        static_cast<J>(grid_denominator(notch_of<Out>))},
      policy);
  }

  template <num_like Out, std::size_t K>
  constexpr Out store(const wide_sint<K>& index)
  {
    return store<Out>(index, make_policy<policy_of<Out>>());
  }

  // An exact value through Out's policy
  // (an output without slots, or an exact result: rounding an exact value by the mode is correct rounding).
  template <num_like Out, std::size_t K, typename P>
  constexpr Out store_exact(const wide_rational<K>& v, P&& policy)
  {
    // At least the exact paths' minimum width (try_rational's 64-bit bounds need it).
    return store_exact_into<Out>(wide_rational<std::max(K, exact_min_limbs)>{v}, policy);
  }

  // An approx's midpoint as an exact value.
  template <std::size_t K>
  constexpr auto midpoint(const approx<K>& a) noexcept
  {
    return scaled_rational<std::max(K + 1, exact_min_limbs) + 8>(a.Value, a.Scale);
  }

  // evaluate: the Ziv driver.
  // Core is a callable object with a member template `run<W>()` returning an approx within about 2^-W,
  // and optionally `exact()` returning a std::optional wide_rational when the result is an exact rational
  // (taken as is). It starts at W0 and doubles W while the result is undecided, up to Cap.

  // The deep step: a function whose results come close to a grid point by an amount the input bounds
  // (tanh x → 1 as 2e^−2x, sin x → x by x³/6, e^x → 0, atan x → 0 as x) declares deep_extra,
  // the bits past W0 that separate such a result from the point.
  // Still undecided at the cap, the driver runs once at W0 + deep_extra before it falls back to the nearest slot.
  inline constexpr int deep_limit = 2048; // past it a result stays the cap's guess

  template <typename Core, int W0>
  inline constexpr int deep_bits = []
  {
    if constexpr (requires { Core::deep_extra; })
      return W0 + std::min(Core::deep_extra, deep_limit);
    else
      return 0;
  }();

  // Whether math::driver.IntegerOnly sends this call past the fast tiers.
  constexpr bool integer_only() noexcept
  {
#if LIBQ_MATH_INSTRUMENT
    if !consteval
    {
      return driver.IntegerOnly.load(std::memory_order_relaxed);
    }
#endif
    return false;
  }
  // Counts an event on math::driver (the instrumented build, at run time).
  enum class probe { integer_run, deep, guess };
  template <probe C>
  constexpr void note() noexcept
  {
#if LIBQ_MATH_INSTRUMENT
    if !consteval
    {
      auto& count{C == probe::integer_run ? driver.IntegerRuns : C == probe::deep ? driver.Deep : driver.Guesses};
      count.fetch_add(1, std::memory_order_relaxed);
    }
#endif
  }

  // The precision cap for a start precision W0: two doublings.
  // A result still undecided at 4·W0 lies within about 2^-4W0 of a rounding boundary:
  // the cap gives up on it and stores the nearest slot (counted as a guess).
  constexpr int precision_cap(int W0) noexcept { return 4 * W0; }

  // Runs core at precision W, doubling it while the result is undecided, up to Cap:
  // on_slot(index) for a decided slot offset, else on_cap(the last approx).
  template <num_like Out, int W, int Cap, typename Core, typename Slot, typename Capped>
  constexpr auto escalate(const Core& core, const Slot& on_slot, const Capped& on_cap)
  {
    const auto a{core.template run<W>()};
    if (wide_sint<limbs_of<decltype(a.Value)> + 2> j; quick_slot<Out>(a, j)) [[likely]]
      return on_slot(j);
    if (const auto d = decide<Out>(a); d.Decided)
      return on_slot(d.Index);
    if constexpr (2 * W > Cap)
      return on_cap(a);
    else
      return escalate<Out, 2 * W, Cap>(core, on_slot, on_cap);
  }

  template <num_like Out, int W0, typename Core, typename P>
  constexpr Out evaluate(const Core& core, P&& policy)
  {
    if constexpr (requires { core.exact(); })
      if (const auto e = core.exact())
        return store_exact<Out>(*e, policy);
    if constexpr (!notched<Out>)
    {
      // A 64-bit value: keep the denominator a 64-bit power of two.
      const auto    a{core.template run<W0>()};
      constexpr int A{std::max(60 - mag_bits<Out>, 1)};
      if (a.Scale <= A)
        return store_exact<Out>(midpoint(a), policy);
      using I = decltype(a.Value);
      return store_exact<Out>(midpoint(approx<limbs_of<I>>{round_shift(a.Value, a.Scale - A), A, 0}), policy);
    }
    else
    {
      static_assert(anchored<Out>, "q::math: the engine counts Out's slots from 0 (entry::anchoring::evaluate)");
      constexpr int Cap{precision_cap(W0)};
      const auto    slot  = [&](const auto& index) { return store<Out>(index, policy); };
      const auto    guess = [&](const auto& a)
      {
        note<probe::guess>();
        return store<Out>(nearest_index<Out>(a), policy);
      };
      if constexpr (constexpr int Deep{deep_bits<Core, W0>}; Deep > Cap)
        return escalate<Out, W0, Cap>(
          core, slot,
          [&](const auto&)
          {
            note<probe::deep>();
            return escalate<Out, Deep, Deep>(core, slot, guess); // once, then the guess
          });
      else
        return escalate<Out, W0, Cap>(core, slot, guess);
    }
  }

  // The table tier: for an input with few slots, every result is computed at compile time
  // (the same driver, so the same correctly rounded slots) and a call is one load.
  // Only when every result lands inside Out's range:
  // a result the policy would clamp, wrap or report keeps the computed path,
  // as does one that needs the deep step (too costly per slot at compile time)
  // or stays undecided at the cap (so that the run-time counters see it).
  // An input of up to 256 slots takes it, but not in an instrumented build (LIBQ_MATH_INSTRUMENT),
  // where every call computes so that the counters, and the certify tool comparing the tiers, see it.
  inline constexpr int table_slots = LIBQ_MATH_INSTRUMENT ? 0 : 256;

  // A slot offset i of Out, or −1 when it falls outside Out's range.
  template <num_like Out, typename I>
  constexpr std::int64_t slot_in_range(const I& i)
  {
    return in_slots<Out>(i) ? static_cast<std::int64_t>(i) : std::int64_t{-1};
  }

  // Out's slot offset for core's result (escalating as evaluate does),
  // or −1 when it falls outside Out's range or needs the deep step (too costly per slot at compile time) or the guess.
  template <num_like Out, int W0, typename Core>
  constexpr std::int64_t slot_of(const Core& core)
  {
    if constexpr (requires { core.exact(); })
      if (const auto e = core.exact())
        return slot_in_range<Out>(exact_index<Out, out_rounding<Out>>(*e).Index);
    return escalate<Out, W0, precision_cap(W0)>(
      core,
      [](const auto& index) { return slot_in_range<Out>(index); },
      [](const auto&) { return std::int64_t{-1}; });
  }

  template <num_like In>
  inline constexpr bool table_input =
    !wide_valued<In> && notched<In> && grid_of<In>.step_count() < grid_int{table_slots};

  // Outputs whose raw a table can hold: an integer index or value.
  template <num_like Out>
  inline constexpr bool table_output = notched<Out> && !wide_valued<Out>;

  // The slot offset of an input value (0 … step count), modulo 2^64:
  // exact whatever the signs (an input straddling 2^63 has both).
  template <num_like In>
  constexpr std::size_t offset_of(const In& x) noexcept
  {
    return static_cast<std::uint64_t>(value_index<std::int64_t>(x))
           - slot_base<In>.template truncate_to<std::uint64_t>();
  }

  // T's grid point at slot offset k (a notched, integer raw).
  template <num_like T>
  constexpr T at_slot(std::uint64_t k) noexcept
  {
    return T::from_raw(raw_from_offset<T>(k), unsafe);
  }

  // Out's slot for In's slot I, or −1 past Out's range:
  // one constant expression per entry, so each has the compiler's whole evaluation budget.
  template <num_like Out, num_like In, int W0, auto MakeCore, std::size_t I>
  inline constexpr std::int64_t table_slot = slot_of<Out, W0>(MakeCore(at_slot<In>(I)));

  // Out's raw for slot offset I (a table output is an integer raw).
  template <num_like Out>
  constexpr raw_t<Out> table_raw(std::int64_t i) noexcept
  {
    return raw_from_offset<Out>(static_cast<std::uint64_t>(i));
  }

  // Out's raws for every In slot; Valid when all lie in Out's range. MakeCore builds the core from an In value.
  template <num_like Out, num_like In, int W0, auto MakeCore>
  struct result_table
  {
    static constexpr std::size_t N = static_cast<std::size_t>(grid_of<In>.step_count()) + 1;
    struct data
    {
      std::array<raw_t<Out>, N> Raw;
      bool                      Valid;
    };
    // Whether the slots from I on all lie in Out's range,
    // stopping at the first that does not (a table that cannot be built computes no more).
    template <std::size_t I = 0>
    static consteval bool valid_from()
    {
      if constexpr (I == N)
        return true;
      else if constexpr (table_slot<Out, In, W0, MakeCore, I> < 0)
        return false;
      else
        return valid_from<I + 1>();
    }
    static constexpr data Table = []<std::size_t... I>(std::index_sequence<I...>)
    {
      if constexpr (!valid_from())
        return data{{}, false};
      else
        return data{{table_raw<Out>(table_slot<Out, In, W0, MakeCore, I>)...}, true};
    }(std::make_index_sequence<N>{});
  };

  template <num_like Out, int W0, typename Core>
  constexpr Out evaluate(const Core& core)
  {
    return evaluate<Out, W0>(core, make_policy<policy_of<Out>>());
  }

  // The checked form: a result Out's policy reports (out of range without clamp) comes back as its error instead.
  template <num_like Out, int W0, typename Core>
  constexpr std::expected<Out, error> evaluate_checked(const Core& core)
  {
    return try_store<Out, policy_of<Out>>([&](Out& out, auto&& policy) { out = evaluate<Out, W0>(core, policy); });
  }

  // Constants at any precision, computed at compile time with wide integer series.
  // Each is within 1 unit 2^-W of the true value.

  // Guard bits for a series of about W/2 truncated terms.
  constexpr int series_guard(int W) noexcept { return std::bit_width(static_cast<unsigned>(W)) + 4; }

  // Σ_k s^k / ((2k+1)·n^(2k+1)) at scale 2^G, with s = +1 (atanh(1/n)) or −1 (atan(1/n)).
  // Each term truncates once (p) and once (p/(2k+1)).
  template <std::size_t K>
  constexpr wide_sint<K> inverse_series(int n, int sign, int G) noexcept
  {
    using I = wide_sint<K>;
    I p{div_small(I{1} << G, static_cast<std::uint64_t>(n))}; // 2^G / n^(2k+1)
    I sum{0};
    for (int k = 0; !p.is_zero(); ++k)
    {
      const I t{div_small(p, static_cast<std::uint64_t>(2 * k + 1))};
      sum = (k % 2 != 0 && sign < 0) ? sum - t : sum + t;
      p   = div_small(p, static_cast<std::uint64_t>(n) * static_cast<std::uint64_t>(n));
    }
    return sum;
  }

  // ln 2 = 2·atanh(1/3).
  template <int W>
  inline constexpr fixed_t<W + 2> ln2_q = []
  {
    constexpr int G{W + series_guard(W)};
    using I = fixed_t<G + 4>;
    const I v{I{2} * inverse_series<limbs_of<I>>(3, +1, G)};
    return static_cast<fixed_t<W + 2>>(round_shift(v, G - W));
  }();

  // π = 16·atan(1/5) − 4·atan(1/239) (Machin).
  template <int W>
  inline constexpr fixed_t<W + 3> pi_q = []
  {
    constexpr int G{W + series_guard(W) + 4};
    using I = fixed_t<G + 6>;
    const I v{I{16} * inverse_series<limbs_of<I>>(5, -1, G) - I{4} * inverse_series<limbs_of<I>>(239, -1, G)};
    return static_cast<fixed_t<W + 3>>(round_shift(v, G - W));
  }();

  // ln 10 = 3·ln 2 + ln(5/4) = 6·atanh(1/3) + 2·atanh(1/9).
  template <int W>
  inline constexpr fixed_t<W + 4> ln10_q = []
  {
    constexpr int G{W + series_guard(W) + 2};
    using I = fixed_t<G + 6>;
    const I v{I{6} * inverse_series<limbs_of<I>>(3, +1, G) + I{2} * inverse_series<limbs_of<I>>(9, +1, G)};
    return static_cast<fixed_t<W + 4>>(round_shift(v, G - W));
  }();

  // Exact integer helpers.

  // ⌊√t⌋ for one limb: Newton from above.
  constexpr std::uint64_t isqrt64(std::uint64_t t) noexcept
  {
    if (t < 2)
      return t;
    std::uint64_t x{std::uint64_t{1} << ((std::bit_width(t) + 1) / 2)};
    for (;;)
    {
      const std::uint64_t y{(x + t / x) >> 1};
      if (y >= x)
        return x;
      x = y;
    }
  }
  // ⌊∛t⌋ digit by digit, no division (Hacker's Delight 11-2):
  // each step brings down three bits and appends one bit to the root.
  constexpr std::uint64_t icbrt64(std::uint64_t t) noexcept
  {
    std::uint64_t y{0};
    for (int s = 63; s >= 0; s -= 3)
    {
      y <<= 1;
      const std::uint64_t b{3 * y * (y + 1) + 1};
      if ((t >> s) >= b)
      {
        t -= b << s;
        y += 1;
      }
    }
    return y;
  }

  // The N-th root (N = 2, 3) helpers: the 64-bit root,
  // and a shift that keeps `keep` top bits and is a multiple of N (so the root shifts back by sh / N).
  template <int N>
  constexpr std::uint64_t iroot64(std::uint64_t t) noexcept
  {
    if constexpr (N == 2)
      return isqrt64(t);
    else
      return icbrt64(t);
  }
  template <int N>
  constexpr int iroot_shift(int bw, int keep) noexcept
  {
    return N == 2 ? (bw - keep + 1) & ~1 : (bw - keep + 2) / 3 * 3;
  }

#if LIBQ_HAS_INT128
  // ⌊√t⌋ / ⌊∛t⌋ for two limbs: Newton from above on 128-bit words,
  // seeded from the root of the top 62 (√) or 63 (∛) bits; each quotient fits one limb.
  template <int N>
  constexpr std::uint64_t iroot128(unsigned __int128 t) noexcept
  {
    if ((t >> 64) == 0)
      return iroot64<N>(static_cast<std::uint64_t>(t));
    const int         bw{128 - std::countl_zero(static_cast<std::uint64_t>(t >> 64))};
    const int         sh{iroot_shift<N>(bw, N == 2 ? 62 : 63)};
    unsigned __int128 x {static_cast<unsigned __int128>(iroot64<N>(static_cast<std::uint64_t>(t >> sh)) + 1)
                         << (sh / N)};
    for (;;)
    {
      unsigned __int128 y;
      if constexpr (N == 2)
        y = (x + t / x) >> 1;
      else
        y = (2 * x + t / (x * x)) / 3;
      if (!(y < x))
        return static_cast<std::uint64_t>(x);
      x = y;
    }
  }

#endif

  // ⌊√n⌋ (N = 2) or ⌊∛n⌋ (N = 3) for n ≥ 0. Two limbs or fewer directly;
  // wider, the root of the top 126 bits (a shift by a multiple of N) seeds Newton from above
  // with at least 61 (√) or 40 (∛) correct bits, each step doubling them;
  // once they cover the root, powers correct the last unit (Newton from above never lands below the floor root).
  template <int N, std::size_t K>
  constexpr wide_sint<K> iroot(const wide_sint<K>& n) noexcept
  {
    using I = wide_sint<K>;
    if (n.is_zero())
      return n;
    const int bw{bit_width_of(n)};
    if (bw <= 64)
      return I{iroot64<N>(static_cast<std::uint64_t>(n))};
    I   x{};
    int seed{0};
#if !LIBQ_HAS_INT128
    // (No 128-bit integer: the root of the top 61 to 63 bits seeds Newton from above
    // with about 30 (√) or 20 (∛) correct bits.)
    const int sh{iroot_shift<N>(bw, N == 2 ? 62 : 63)};
    x    = (I{iroot64<N>(static_cast<std::uint64_t>(n >> sh))} + I{1}) << (sh / N);
    seed = N == 2 ? 30 : 20;
#else
    if constexpr (K < 2)
      return I{iroot64<N>(static_cast<std::uint64_t>(n))};
    else
    {
      const int               sh {bw > 126 ? iroot_shift<N>(bw, 126) : 0};
      const I                 top{n >> sh};
      const unsigned __int128 t  {(static_cast<unsigned __int128>(static_cast<std::uint64_t>(top.Word[1])) << 64)
                                  | static_cast<std::uint64_t>(top.Word[0])};
      const std::uint64_t     r  {iroot128<N>(t)};
      if (sh == 0)
        return I{r};
      x    = (I{r} + I{1}) << (sh / N); // ≥ the root, within 2^-61 (√) or 2^-40 (∛) of it
      seed = N == 2 ? 61 : 40;
    }
#endif
    for (int bits = seed; bits < bw / N + 2; bits *= 2)
    {
      if constexpr (N == 2)
        x = (x + n / x) >> 1;
      else
        x = (I{2} * x + n / (x * x)) / I{3};
    }
    if constexpr (N == 2)
      while (n < x * x)
        x -= I{1};
    else
      while (n < x * x * x)
        x -= I{1};
    return x;
  }
  template <std::size_t K>
  constexpr wide_sint<K> isqrt(const wide_sint<K>& n) noexcept
  {
    return iroot<2>(n);
  }
  template <std::size_t K>
  constexpr wide_sint<K> icbrt(const wide_sint<K>& n) noexcept
  {
    return iroot<3>(n);
  }

  template <std::size_t K>
  constexpr bool is_zero(const wide_rational<K>& f) noexcept
  {
    return f.Num.is_zero();
  }
  template <std::size_t K>
  constexpr bool is_one(const wide_rational<K>& f) noexcept
  {
    return f.Num == f.Den;
  }
  template <std::size_t K>
  constexpr wide_rational<K> abs(const wide_rational<K>& f) noexcept
  {
    return {abs(f.Num), f.Den};
  }
  // 1/f for f != 0.
  template <std::size_t K>
  constexpr wide_rational<K> inverse(const wide_rational<K>& f) noexcept
  {
    return f.Num.negative() ? wide_rational<K>{-f.Den, -f.Num} : wide_rational<K>{f.Den, f.Num};
  }

  // Polynomial kernels on Q.S values:
  // Taylor polynomials in Horner form with coefficients rounded to scale S at compile time (no divisions at runtime).
  // Each returns the value and an error bound in units 2^-S:
  // the coefficients are within ½ unit, each Horner step truncates once,
  // and the argument's own error passes through the derivative; the bounds below round those sums up generously.
  template <std::size_t K>
  struct fixed_approx
  {
    wide_sint<K>  Value;
    std::uint64_t Error;
  };

  // A positive double as mantissa·2^exponent,
  // so a term bound far below the double range (2^-S for S in the thousands) can still be compared.
  struct scaled_bound
  {
    double Mant = 1;
    int    Exp  = 0;
    constexpr void mul(double f) noexcept
    {
      int e{0};
      Mant = ::q::detail::frexp(Mant * f, &e);
      Exp += e;
    }
    constexpr bool below(int e) const noexcept { return Exp < e; } // < 2^e
  };

  // Terms for Σ_k x^(Step·k + Off)/Den(k) with |x| ≤ R to reach 2^-(S+3):
  // the first omitted term is below that, and so is the rest (each term is at most half the one before it).
  enum class series { exp, sin, cos, atanh, sinh, cosh, log1p };

  template <series Kind, int S>
  inline constexpr int series_terms = []
  {
    constexpr double R{(Kind == series::exp || Kind == series::sinh || Kind == series::cosh) ? 0.36
                     : Kind == series::atanh                                               ? 0.18
                     : Kind == series::log1p                                               ? 0.025
                                                                                           : 0.8};
    // The first term left out, of index k = n + 1, is R^m/m! (R^m/m for atanh and log1p).
    // u carries R^m/m! (R^m) from one n to the next: the same products in the same order as building each afresh.
    constexpr bool factorial{Kind != series::atanh && Kind != series::log1p};
    scaled_bound   u;
    int            factors{0}; // in u
    for (int n = 0;; ++n)
    {
      const int k{n + 1};
      const int m{Kind == series::exp                             ? k
                : Kind == series::log1p                         ? k + 1
                : (Kind == series::cos || Kind == series::cosh) ? 2 * k
                                                                : 2 * k + 1};
      for (; factors < m; ++factors)
        u.mul(factorial ? R / (factors + 1) : R);
      scaled_bound t{u};
      if constexpr (!factorial)
        t.mul(1.0 / m);
      if (t.below(-(S + 3)))
        return n;
    }
  }();

  // The word of a series on Q.S values below 2 (its argument, below 1, and its partial sums).
  template <int S>
  using series_word = wide_uint<limbs_of<fixed_t<S + 2>>>;

  // The coefficients' magnitudes at scale S, within ½ unit: exp 1/k!, sin and sinh 1/(2k+1)!, cos and cosh 1/(2k)!,
  // atanh 1/(2k+1), log1p 1/(k+1).
  template <series Kind, int S>
  inline constexpr auto series_coef = []
  {
    constexpr int N{series_terms<Kind, S>};
    constexpr int G{16}; // guard bits for the running quotient
    using I = fixed_t<S + G + 2>;
    std::array<series_word<S>, N + 1> c{};
    I                                 v{I{1} << (S + G)};
    for (int k = 0; k <= N; ++k)
    {
      if constexpr (Kind == series::atanh)
        v = div_small(I{1} << (S + G), static_cast<std::uint64_t>(2 * k + 1));
      else if constexpr (Kind == series::log1p)
        v = div_small(I{1} << (S + G), static_cast<std::uint64_t>(k + 1));
      else if (k > 0)
      {
        const int d{Kind == series::exp                             ? k
                  : (Kind == series::sin || Kind == series::sinh) ? (2 * k) * (2 * k + 1)
                                                                  : (2 * k - 1) * (2 * k)};
        v = div_small(v, static_cast<std::uint64_t>(d));
      }
      c[static_cast<std::size_t>(k)] = static_cast<series_word<S>>(round_shift(v, G));
    }
    return c;
  }();

  // Σ ±c_k x^k by Horner at scale S, |x| < 1; the signs of sin, cos and log1p alternate (and atan's: Alternate).
  // The sums run on magnitudes, for no sign changes:
  // each step is the next coefficient plus the last sum times |x|, where all terms have one sign,
  // or minus it, where they alternate (an alternating series of x ≥ 0, another of x < 0),
  // and then 0 ≤ p ≤ c_k at every step, as the coefficients never rise with k.
  // (A loop, not std::accumulate: that copies the accumulator every step, +8% on the math_integer workload.)
  template <series Kind, int S, bool Alternate, std::size_t K>
  constexpr wide_sint<K> horner(const wide_sint<K>& x) noexcept
  {
    using U = series_word<S>;
    constexpr auto& c          {series_coef<Kind, S>};
    constexpr bool  alternating{Kind == series::sin || Kind == series::cos || Kind == series::log1p || Alternate};
    const bool      minus      {alternating != x.negative()};
    const fraction  f          {static_cast<U>(magnitude(x)), S};
    U               p          {c[c.size() - 1]};
    for (std::size_t k = c.size() - 1; k-- > 0;)
      p = minus ? c[k] - p * f : c[k] + p * f;
    return static_cast<wide_sint<K>>(p);
  }

  // a·x at scale S for |a| < 2 and |x| < 1 (mul_q's bits).
  template <int S, std::size_t K>
  constexpr wide_sint<K> mul_unit(const wide_sint<K>& a, const wide_sint<K>& x) noexcept
  {
    using U = series_word<S>;
    const auto r{static_cast<wide_sint<K>>(static_cast<U>(magnitude(a)) * fraction{static_cast<U>(magnitude(x)), S})};
    return a.negative() != x.negative() ? -r : r;
  }

  // e^r for |r| ≤ 0.36, r within dr units.
  template <int S, std::size_t K>
  constexpr fixed_approx<K> exp_series(const wide_sint<K>& r, std::uint64_t dr) noexcept
  {
    return {horner<series::exp, S, false>(r), 2 * dr + 8};
  }

  // sin r and cos r for |r| ≤ 0.8, r within dr units.
  template <int S, std::size_t K>
  constexpr fixed_approx<K> sin_series(const wide_sint<K>& r, std::uint64_t dr) noexcept
  {
    return {mul_unit<S>(horner<series::sin, S, false>(mul_unit<S>(r, r)), r), 3 * dr + 12};
  }
  template <int S, std::size_t K>
  constexpr fixed_approx<K> cos_series(const wide_sint<K>& r, std::uint64_t dr) noexcept
  {
    return {horner<series::cos, S, false>(mul_unit<S>(r, r)), 4 * dr + 12};
  }

  // atan x = Σ (−1)^k x^(2k+1)/(2k+1) at scale T from |x| < 1 and x²,
  // until a term vanishes: on magnitudes, then x's sign.
  template <std::size_t K>
  constexpr wide_sint<K> odd_series(const wide_sint<K>& x, const wide_sint<K>& x2, int T) noexcept
  {
    const fraction f{magnitude(x2), T};
    wide_uint<K>   p{magnitude(x)}, sum{0};
    for (int k = 0; !p.is_zero(); ++k)
    {
      const wide_uint<K> term{divmod_small(p, static_cast<std::uint64_t>(2 * k + 1)).Quotient};
      sum = k % 2 != 0 ? sum - term : sum + term;
      p   = p * f;
    }
    const wide_sint<K> r{sum};
    return x.negative() ? -r : r;
  }

  // atan_eighths is one constant up to this scale; past it one per entry,
  // so that each entry has the compiler's whole evaluation budget (GCC's 2^25 operations).
  inline constexpr int whole_table_bits = 400;

  // Entry(0) … Entry(N − 1).
  template <auto Entry, std::size_t J>
  inline constexpr auto table_entry = Entry(static_cast<int>(J));
  template <int S, std::size_t N, auto Entry>
  consteval auto make_table()
  {
    return []<std::size_t... J>(std::index_sequence<J...>)
    {
      if constexpr (S <= whole_table_bits)
        return std::array{Entry(static_cast<int>(J))...};
      else
        return std::array{table_entry<Entry, J>...};
    }(std::make_index_sequence<N>{});
  }

  // log(j/32) and 32/j for j = 22 … 46 at scale S (within 1 and ½ unit).
  inline constexpr int log_tab_lo = 22, log_tab_hi = 46;

  template <int S>
  struct log_entry
  {
    fixed_t<S + 2> Log;
    fixed_t<S + 8> Inv;
  };
  // ½·log((j + 1)/j) = atanh(1/(2j + 1)) at scale T, by divisions by small numbers alone
  // (a constant each, for the evaluation budget).
  template <int T, int J>
  inline constexpr fixed_t<T + 8> log_step = inverse_series<limbs_of<fixed_t<T + 8>>>(2 * J + 1, +1, T);
  // log(j/32) is the sum of the steps from 32 to j.
  template <int S>
  inline constexpr auto log_table = []<int... K>(std::integer_sequence<int, K...>)
  {
    constexpr int T{S + 24};
    using I = fixed_t<T + 8>;
    const std::array<I, sizeof...(K)>       step{log_step<T, log_tab_lo + K>...};
    std::array<log_entry<S>, sizeof...(K) + 1> t{};
    auto set = [&](int j, const I& half)
    {
      t[static_cast<std::size_t>(j - log_tab_lo)] = {
        static_cast<fixed_t<S + 2>>(round_shift(half << 1, T - S)),
        static_cast<fixed_t<S + 8>>(round_shift(div_small(I{32} << T, static_cast<std::uint64_t>(j)), T - S))};
    };
    I half{0};
    set(32, half);
    for (int j = 32; j < log_tab_hi; ++j)
      set(j + 1, half = half + step[static_cast<std::size_t>(j - log_tab_lo)]);
    half = I{0};
    for (int j = 32; j-- > log_tab_lo;)
      set(j, half = half - step[static_cast<std::size_t>(j - log_tab_lo)]);
    return t;
  }(std::make_integer_sequence<int, log_tab_hi - log_tab_lo>{});

  // log m for m in [0.7, 1.42], m within dm units, with no division:
  // j = round(32m), u = m·(32/j) − 1 (|u| ≤ 1/44), log m = log(j/32) + log(1 + u).
  template <int S, std::size_t K>
  constexpr fixed_approx<K> log_series(const wide_sint<K>& m, std::uint64_t dm) noexcept
  {
    using I = wide_sint<K>;
    int j{static_cast<int>(static_cast<std::int64_t>(round_shift(m, S - 5)))};
    j = std::clamp(j, log_tab_lo, log_tab_hi);
    const auto& e{log_table<S>[static_cast<std::size_t>(j - log_tab_lo)]};
    const I     u{mul_q(m, static_cast<I>(e.Inv), S) - one_q<K>(S)}; // within 1.5·dm + 2
    const I     l{mul_unit<S>(horner<series::log1p, S, false>(u), u)};
    return {static_cast<I>(e.Log) + l, 3 * dm + 12};
  }

  // atan u for |u| ≤ 1/16 (the atanh table, sized for 0.18, with alternating signs), u within du units.
  template <int S, std::size_t K>
  constexpr fixed_approx<K> atan_series(const wide_sint<K>& u, std::uint64_t du) noexcept
  {
    return {mul_unit<S>(horner<series::atanh, S, true>(mul_unit<S>(u, u)), u), du + 6};
  }

  // √a for a ≥ 0 at scale S: ⌊√(a·2^S)⌋; an a within da units gives a root within da/2 + 1 units (a ≥ 1/4).
  template <std::size_t K>
  constexpr wide_sint<K> sqrt_q(const wide_sint<K>& a, int S) noexcept
  {
    using D = twice_t<K>;
    return static_cast<wide_sint<K>>(isqrt(D{a} << S));
  }

  // 1/√m for m in [0.7, 4) at scale S, within 4 units, by multiplications only:
  // a 29-bit seed from the top bits (isqrt64), then Newton steps y ← y·(3 − m·y²)/2, each doubling the correct bits.
  template <int S, std::size_t K>
  constexpr wide_sint<K> rsqrt_q(const wide_sint<K>& m) noexcept
  {
    using R = fixed_t<S + 34>;
    const R             mr{m};
    const std::uint64_t mm{static_cast<std::uint64_t>(S >= 60 ? mr >> (S - 60) : mr << (60 - S))}; // m·2^60 < 2^62
    const std::uint64_t sd{isqrt64(mm)}; // √m·2^30, ≥ 2^29
    R                   y    {div_small(R{1} << (S + 30), sd)};
    const R             three{R{3} << S};
    constexpr int       steps = []
    {
      int n{0};
      for (int p = 29; p < S + 4; p *= 2)
        ++n;
      return n;
    }();
    for (int i = 0; i < steps; ++i)
      y = mul_q(y, three - mul_q(mr, mul_q(y, y, S), S), S) >> 1;
    return static_cast<wide_sint<K>>(y);
  }

  // atan(j/8) for j = 0 … 8 at scale S, within 1 unit:
  // three half-angle steps t ← t/(1 + √(1+t²)) bring j/8 below tan(π/32), then the series with no table.
  template <int S>
  inline constexpr auto atan_eighths = make_table<S, 9, [](int j)
  {
    constexpr int T{S + 16};
    using I = fixed_t<T + 8>;
    const I one{one_q<limbs_of<I>>(T)};
    I       t  {(I{j} << T) / I{8}};
    for (int i = 0; i < 3; ++i)
      t = div_q(t, one + sqrt_q(one + mul_q(t, t, T), T), T);
    // |t| ≤ tan(π/32) < 0.1; a plain alternating series.
    const I sum{odd_series(t, mul_q(t, t, T), T)};
    return static_cast<fixed_t<S + 2>>(round_shift(sum << 3, T - S));
  }>();

  // atan t for |t| ≤ 1, t within dt units: c = j/8 nearest t,
  // then atan t = atan c + atan((t − c)/(1 + t·c)) with |(t − c)/(1 + t·c)| ≤ 1/16.
  template <int S, std::size_t K>
  constexpr fixed_approx<K> atan_fixed(const wide_sint<K>& t, std::uint64_t dt) noexcept
  {
    using I = wide_sint<K>;
    const I               one {one_q<K>(S)};
    const I               j   {round_shift(t, S - 3)}; // round(8t), in [−8, 8]
    const int             jj  {static_cast<int>(static_cast<std::int64_t>(j))};
    const I               c   {j << (S - 3)};                          // exact
    const I               u   {div_q(t - c, one + mul_q(t, c, S), S)}; // within dt + 2
    const fixed_approx<K> a   {atan_series<S>(u, dt + 2)};
    const I               base{static_cast<I>(atan_eighths<S>[static_cast<std::size_t>(jj < 0 ? -jj : jj)])};
    return {(jj < 0 ? -base : base) + a.Value, a.Error + 1};
  }

  // ⌊√2·2^S⌋: a value m at scale S is past √2 exactly when m exceeds it.
  template <int S>
  inline constexpr fixed_t<S + 2> sqrt2_q = static_cast<fixed_t<S + 2>>(isqrt(fixed_t<2 * S + 4>{2} << (2 * S)));

  // log a for a ≥ 1 at scale S (so b ≥ 0), a within da units:
  // a = m·2^b with m in [0.7, 1.42], log a = log m + b·ln 2.
  template <int S, std::size_t K>
  constexpr fixed_approx<K> log_fixed(const wide_sint<K>& a, std::uint64_t da) noexcept
  {
    using I = wide_sint<K>;
    int b{bit_width_of(a) - 1 - S}; // 2^b ≤ a/2^S < 2^(b+1)
    I   m{b >= 0 ? a >> b : a << (-b)};
    if (m > static_cast<I>(sqrt2_q<S>))
    {
      ++b;
      m = b >= 0 ? a >> b : a << (-b);
    }
    const std::uint64_t   dm{shr_bound(da, b) + 1};
    const fixed_approx<K> l {log_series<S>(m, dm)};
    return {l.Value + I{b} * static_cast<I>(ln2_q<S>), l.Error + static_cast<std::uint64_t>(b < 0 ? -b : b) + 1};
  }

  // 1/ln 2 and 2/π at scale S (within 1 unit), for range reduction by a product.
  template <int S, std::size_t K>
  constexpr fixed_t<S + 2> inverse_q(const wide_sint<K>& c, int up = 0) noexcept // 2^up/c, c at scale S + 16
  {
    using I = fixed_t<2 * S + 24>;
    return static_cast<fixed_t<S + 2>>((I{1} << (2 * S + 16 + up)) / static_cast<I>(c));
  }
  template <int S>
  inline constexpr fixed_t<S + 2> log2e_q = inverse_q<S>(ln2_q<S + 16>);
  template <int S>
  inline constexpr fixed_t<S + 2> log10e_q = inverse_q<S>(ln10_q<S + 16>);
  template <int S>
  inline constexpr fixed_t<S + 2> two_over_pi_q = inverse_q<S>(pi_q<S + 16>, 1);

  // e^t for t at scale S, within dt units: e^r·2^k for t = k·ln 2 + r, as an approx at scale S − k.
  // k comes from t·(1/ln 2), so |r| ≤ ln 2/2 plus a hair (the series covers 0.36).
  // Past KMax the value lies above 2^(KMax+1) (approx::beyond); below 2^-(S+1), approx::below.
  template <int S, std::size_t K>
  constexpr approx<K> exp_fixed(const wide_sint<K>& t, std::uint64_t dt, int KMax) noexcept
  {
    using I = wide_sint<K>;
    const I k{round_shift(mul_q(t, static_cast<I>(log2e_q<S>), S), S)};
    if (I{KMax} < k)
      return approx<K>::beyond(false, KMax);
    if (k < I{-(S + 2)})
      return approx<K>::below(S);
    const fixed_approx<K> e {exp_series<S>(t - k * static_cast<I>(ln2_q<S>), 0)};
    const int             kk{static_cast<int>(static_cast<std::int64_t>(k))};
    const std::uint64_t   ak{static_cast<std::uint64_t>(kk < 0 ? -kk : kk)};
    return {e.Value, S - kk, e.Error + 2 * (dt + ak + 1)};
  }
} // namespace q::math::detail::engine

#undef LIBQ_ENGINE_COLD

#endif // LIBQ_MATH_DETAIL_ADAPTIVE_HPP
