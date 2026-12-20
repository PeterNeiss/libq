// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Internal: include "q/id.hpp" (the umbrella), not this directly.
#ifndef LIBQ_ID_DETAIL_LIMB_ALGORITHMS_HPP
#define LIBQ_ID_DETAIL_LIMB_ALGORITHMS_HPP

#include <q/id/detail/config.hpp>

#include <algorithm>
#include <bit>
#include <compare>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <limits>

// The library's own integer algorithms: the limb primitives and array kernels shared by wide_int,
// big_rational's magnitudes, the adaptive math tier's fixed-point arrays and the text output;
// and three value algorithms for any of its integer types (Euclid's gcd, stripping a factor, a power by squaring).
namespace q::detail
{
  namespace limb
  {
    template <std::unsigned_integral L>
    inline constexpr int bits = std::numeric_limits<L>::digits;

    template <std::unsigned_integral L>
    struct pair
    {
      L Hi;
      L Lo;
    };

    // a + b + carry; the carry is 0 or 1 in and out.
    template <std::unsigned_integral L>
    constexpr L add_carry(L a, L b, L& carry) noexcept
    {
      const L s {static_cast<L>(a + b)};
      const L s2{static_cast<L>(s + carry)};
      carry = static_cast<L>((s < a) + (s2 < s));
      return s2;
    }

    // a − b − borrow; the borrow is 0 or 1 in and out.
    template <std::unsigned_integral L>
    constexpr L sub_borrow(L a, L b, L& borrow) noexcept
    {
      const L d {static_cast<L>(a - b)};
      const L d2{static_cast<L>(d - borrow)};
      borrow = static_cast<L>((a < b) + (d < borrow));
      return d2;
    }

    // The full product a·b as {hi, lo} from 32-bit halves: mul's path where the target has no
    // unsigned __int128, compiled everywhere so that the tests compare it with the native one.
    constexpr pair<std::uint64_t> mul_split(std::uint64_t a, std::uint64_t b) noexcept
    {
      const std::uint64_t al {a & 0xffffffffu}, ah{a >> 32};
      const std::uint64_t bl {b & 0xffffffffu}, bh{b >> 32};
      const std::uint64_t ll {al * bl}, lh{al * bh}, hl{ah * bl}, hh{ah * bh};
      const std::uint64_t mid{(ll >> 32) + (lh & 0xffffffffu) + (hl & 0xffffffffu)};
      return {hh + (lh >> 32) + (hl >> 32) + (mid >> 32), (ll & 0xffffffffu) | (mid << 32)};
    }

    // One 32-bit quotient digit of {n, next} / d for a normalized d (top bit set) and n < d: estimated
    // from d's top half, corrected at most twice. n becomes the remainder.
    constexpr std::uint64_t div_digit(std::uint64_t& n, std::uint64_t next, std::uint64_t d) noexcept
    {
      const std::uint64_t dh{d >> 32}, dl{d & 0xffffffffu};
      std::uint64_t       q {n / dh}, r{n - q * dh};
      while (q >> 32 != 0 || q * dl > ((r << 32) | next))
      {
        --q;
        r += dh;
        if (r >> 32 != 0)
          break;
      }
      n = (n << 32) + next - q * d; // below d, so the wrap of each term cancels
      return q;
    }

    // {hi, lo} / d and the remainder by 32-bit digits (Knuth's algorithm D, as Hacker's Delight's divlu),
    // for hi < d: div's path where the target has no unsigned __int128, compiled everywhere like mul_split.
    constexpr pair<std::uint64_t> div_split(std::uint64_t hi, std::uint64_t lo, std::uint64_t d) noexcept
    {
      const int s{std::countl_zero(d)};
      d <<= s;
      std::uint64_t       n {s == 0 ? hi : (hi << s) | (lo >> (64 - s))};
      const std::uint64_t l {lo << s};
      const std::uint64_t q1{div_digit(n, l >> 32, d)};
      const std::uint64_t q0{div_digit(n, l & 0xffffffffu, d)};
      return {(q1 << 32) | q0, n >> s};
    }

    // The full product a·b as {hi, lo}: native where the target has unsigned __int128, else mul_split.
    template <std::unsigned_integral L>
    constexpr pair<L> mul(L a, L b) noexcept
    {
      if constexpr (bits<L> <= 32)
      {
        const std::uint64_t p{std::uint64_t{a} * b};
        return {static_cast<L>(p >> bits<L>), static_cast<L>(p)};
      }
      else
      {
        static_assert(bits<L> == 64, "wide_int: limbs are at most 64 bits");
#if LIBQ_HAS_INT128
        const unsigned __int128 p{static_cast<unsigned __int128>(a) * b};
        return {static_cast<L>(p >> 64), static_cast<L>(p)};
#else
        const pair<std::uint64_t> p{mul_split(a, b)};
        return {static_cast<L>(p.Hi), static_cast<L>(p.Lo)};
#endif
      }
    }

    // a·b <=> c·d, exactly (the native 128-bit compare where available).
    constexpr std::strong_ordering
    mul_compare(std::uint64_t a, std::uint64_t b, std::uint64_t c, std::uint64_t d) noexcept
    {
#if LIBQ_HAS_INT128
      return static_cast<unsigned __int128>(a) * b <=> static_cast<unsigned __int128>(c) * d;
#else
      const pair<std::uint64_t> x = mul(a, b), y = mul(c, d);
      return x.Hi != y.Hi ? x.Hi <=> y.Hi : x.Lo <=> y.Lo;
#endif
    }

    // {hi, lo} / d and the remainder, as {quotient, remainder}. Requires hi < d, so the quotient fits L.
    // Native where the target has unsigned __int128, else div_split.
    template <std::unsigned_integral L>
    constexpr pair<L> div(L hi, L lo, L d) noexcept
    {
      if constexpr (bits<L> <= 32)
      {
        const std::uint64_t n{(std::uint64_t{hi} << bits<L>) | lo};
        return {static_cast<L>(n / d), static_cast<L>(n % d)};
      }
      else
      {
        if (hi == 0)
          return {static_cast<L>(lo / d), static_cast<L>(lo % d)}; // one machine division
#if LIBQ_HAS_INT128
        const unsigned __int128 n{(static_cast<unsigned __int128>(hi) << 64) | lo};
        return {static_cast<L>(n / d), static_cast<L>(n % d)};
#else
        const pair<std::uint64_t> qr{div_split(hi, lo, d)};
        return {static_cast<L>(qr.Hi), static_cast<L>(qr.Lo)};
#endif
      }
    }

    // Division by a normalized 64-bit d (top bit set) through its reciprocal v = ⌊(2^128 − 1)/d⌋ − 2^64
    // (Möller and Granlund, "Improved division by invariant integers", 2011):
    // {hi, lo} / d in two multiplications and no divide, for hi < d.
    // One reciprocal serves every limb of a long division.
    template <std::unsigned_integral L>
      requires(bits<L> == 64)
    constexpr L reciprocal(L d) noexcept
    {
      return div(static_cast<L>(~d), static_cast<L>(~L{0}), d).Hi; // ~d < d: d is normalized
    }
    template <std::unsigned_integral L>
      requires(bits<L> == 64)
    constexpr pair<L> div_preinv(L u1, L u0, L d, L v) noexcept
    {
      const pair<L> p {mul(v, u1)};
      const L       q0{static_cast<L>(p.Lo + u0)};
      L             q1{static_cast<L>(p.Hi + u1 + (q0 < p.Lo) + 1)};
      L             r {static_cast<L>(u0 - q1 * d)};
      if (r > q0)
      {
        --q1;
        r += d;
      }
      if (r >= d) [[unlikely]]
      {
        ++q1;
        r -= d;
      }
      return {q1, r};
    }

    // Array kernels over (pointer, length), least significant limb first, in the style of GMP's mpn layer.
    // An output may alias an input of the same position where noted.

    // r[0, n) = a + b (r may alias a or b); the carry out.
    template <std::unsigned_integral L>
    constexpr L add_n(L* r, const L* a, const L* b, std::size_t n) noexcept
    {
      L c{0};
      for (std::size_t i = 0; i < n; ++i)
        r[i] = add_carry(a[i], b[i], c);
      return c;
    }
    // r[0, n) = a − b (r may alias a or b); the borrow out.
    template <std::unsigned_integral L>
    constexpr L sub_n(L* r, const L* a, const L* b, std::size_t n) noexcept
    {
      L br{0};
      for (std::size_t i = 0; i < n; ++i)
        r[i] = sub_borrow(a[i], b[i], br);
      return br;
    }
    // r[0, an) = a + b[0, bn) for an ≥ bn; the carry out.
    template <std::unsigned_integral L>
    constexpr L add(L* r, const L* a, std::size_t an, const L* b, std::size_t bn) noexcept
    {
      L c{add_n(r, a, b, bn)};
      for (std::size_t i = bn; i < an; ++i)
        r[i] = add_carry(a[i], L{0}, c);
      return c;
    }
    // r[0, an) = a − b[0, bn) for an ≥ bn; the borrow out.
    template <std::unsigned_integral L>
    constexpr L sub(L* r, const L* a, std::size_t an, const L* b, std::size_t bn) noexcept
    {
      L br{sub_n(r, a, b, bn)};
      for (std::size_t i = bn; i < an; ++i)
        r[i] = sub_borrow(a[i], L{0}, br);
      return br;
    }
    // r[0, n) = a·q (r may alias a); the top limb.
    template <std::unsigned_integral L>
    constexpr L mul_1(L* r, const L* a, std::size_t n, L q) noexcept
    {
      L carry{0};
      for (std::size_t i = 0; i < n; ++i)
      {
        const pair<L> t{mul(a[i], q)};
        L             c{0};
        r[i]  = add_carry(t.Lo, carry, c);
        carry = static_cast<L>(t.Hi + c);
      }
      return carry;
    }
    // r[0, n) += a·q; the carry out of the top limb.
    template <std::unsigned_integral L>
    constexpr L addmul_1(L* r, const L* a, std::size_t n, L q) noexcept
    {
      L carry{0};
      for (std::size_t i = 0; i < n; ++i)
      {
        const pair<L> p{mul(q, a[i])};
        L             c1{0}, c2{0};
        L             s{add_carry(r[i], p.Lo, c1)};
        s     = add_carry(s, carry, c2);
        r[i]  = s;
        carry = static_cast<L>(p.Hi + c1 + c2); // fits: (b−1)² + 2(b−1) < b²
      }
      return carry;
    }
    // r[0, an + bn) = a·b (schoolbook; r aliases neither).
    template <std::unsigned_integral L>
    constexpr void mul_basecase(L* r, const L* a, std::size_t an, const L* b, std::size_t bn) noexcept
    {
      for (std::size_t i = 0; i < an + bn; ++i)
        r[i] = 0;
      for (std::size_t i = 0; i < an; ++i)
        r[i + bn] = addmul_1(r + i, b, bn, a[i]);
    }
    // q[0, n) = a / d, top down (q may alias a); a mod d.
    template <std::unsigned_integral L>
    constexpr L div_1(L* q, const L* a, std::size_t n, L d) noexcept
    {
      L rem{0};
      for (std::size_t i = n; i-- > 0;)
      {
        const pair<L> t{div(rem, a[i], d)};
        q[i] = t.Hi;
        rem  = t.Lo;
      }
      return rem;
    }
    // r[0, rn) = a[0, an) >> s, the limbs past an read as fill (0, or a sign).
    template <std::unsigned_integral L>
    constexpr void shift_right(L* r, std::size_t rn, const L* a, std::size_t an, int s, L fill = 0) noexcept
    {
      constexpr int     B{bits<L>};
      const std::size_t ws{static_cast<std::size_t>(s / B)};
      const int         bs{s % B};
      for (std::size_t i = 0; i < rn; ++i)
      {
        const std::size_t k{i + ws};
        const L lo = k < an ? a[k] : fill;
        if (bs == 0)
          r[i] = lo;
        else
        {
          const L hi = k + 1 < an ? a[k + 1] : fill;
          r[i] = static_cast<L>(static_cast<L>(lo >> bs) | static_cast<L>(hi << (B - bs)));
        }
      }
    }
    // r[0, rn) = a[0, an) << s, the bits past rn dropped.
    // r starts at 0 (its limbs below the shift are not written) and aliases nothing.
    template <std::unsigned_integral L>
    constexpr void shift_left(L* r, std::size_t rn, const L* a, std::size_t an, int s) noexcept
    {
      constexpr int     B{bits<L>};
      const std::size_t ws{static_cast<std::size_t>(s / B)};
      const int         bs{s % B};
      for (std::size_t i = ws; i < rn; ++i)
      {
        const std::size_t k{i - ws};
        const L lo = k < an ? a[k] : L{0};
        if (bs == 0 || k == 0)
          r[i] = static_cast<L>(lo << bs);
        else
        {
          const L below = k - 1 < an ? a[k - 1] : L{0};
          r[i] = static_cast<L>(static_cast<L>(lo << bs) | static_cast<L>(below >> (B - bs)));
        }
      }
    }
    // The significant length of a[0, n): n without its top zero limbs.
    template <std::unsigned_integral L>
    constexpr std::size_t top_size(const L* a, std::size_t n) noexcept
    {
      while (n > 0 && a[n - 1] == 0)
        --n;
      return n;
    }

    // Knuth's algorithm D (TAOCP 4.3.1): u has m limbs, v has n limbs with v[n−1] != 0 and m >= n.
    // Writes the m−n+1 quotient limbs to q and the n remainder limbs to r;
    // the caller provides the scratch un (m+1) and vn (n).
    template <std::unsigned_integral L>
    constexpr void divmod(const L* u, std::size_t m, const L* v, std::size_t n, L* q, L* r, L* un, L* vn) noexcept
    {
      if (n == 1) // (written out: through div_1, GCC loses that this returns for n == 1)
      {
        if constexpr (bits<L> == 64)
          if (m >= 3)
          {
            // u·2^s / (d·2^s), d normalized on the fly:
            // one reciprocal, then two multiplications per limb; the remainder shifts back.
            const int s  {std::countl_zero(v[0])};
            const L   d  {static_cast<L>(v[0] << s)};
            const L   inv{reciprocal(d)};
            L         rem = s == 0 ? L{0} : static_cast<L>(u[m - 1] >> (64 - s));
            for (std::size_t i = m; i-- > 0;)
            {
              const L lo = s == 0 ? u[i] : static_cast<L>((u[i] << s) | (i > 0 ? u[i - 1] >> (64 - s) : L{0}));
              const pair<L> qr{div_preinv(rem, lo, d, inv)};
              q[i] = qr.Hi;
              rem  = qr.Lo;
            }
            r[0] = static_cast<L>(rem >> s);
            return;
          }
        L rem{0};
        for (std::size_t i = m; i-- > 0;)
        {
          const pair<L> d{div(rem, u[i], v[0])};
          q[i] = d.Hi;
          rem  = d.Lo;
        }
        r[0] = rem;
        return;
      }
      // Normalize: shift so the divisor's top limb has its high bit set.
      const int s{std::countl_zero(v[n - 1])};
      shift_left(vn, n, v, n, s);
      shift_left(un, m + 1, u, m, s);
      // More than one quotient limb: the top divisor limb's reciprocal, once.
      [[maybe_unused]] L inv{0};
      if constexpr (bits<L> == 64)
        if (m - n >= 1)
          inv = reciprocal(vn[n - 1]);

      for (std::size_t j = m - n + 1; j-- > 0;)
      {
        // Estimate q̂ from the top two dividend limbs, then correct it with the next limb (at most two steps).
        L    qhat, rhat;
        bool rhat_big{false}; // r̂ ≥ base: skip the test
        if (un[j + n] == vn[n - 1])
        {
          qhat     = static_cast<L>(~L{0});
          rhat     = static_cast<L>(un[j + n - 1] + vn[n - 1]);
          rhat_big = rhat < vn[n - 1];
        }
        else
        {
          pair<L> d;
          if constexpr (bits<L> == 64)
            d = m - n >= 1 ? div_preinv(un[j + n], un[j + n - 1], vn[n - 1], inv)
                           : div(un[j + n], un[j + n - 1], vn[n - 1]);
          else
            d = div(un[j + n], un[j + n - 1], vn[n - 1]);
          qhat = d.Hi;
          rhat = d.Lo;
        }
        while (!rhat_big)
        {
          const pair<L> p{mul(qhat, vn[n - 2])};
          if (p.Hi < rhat || (p.Hi == rhat && p.Lo <= un[j + n - 2]))
            break;
          --qhat;
          const L old{rhat};
          rhat     = static_cast<L>(rhat + vn[n - 1]);
          rhat_big = rhat < old;
        }
        // Multiply and subtract q̂·vn from un[j .. j+n].
        L carry{0}, borrow{0};
        for (std::size_t i = 0; i < n; ++i)
        {
          const pair<L> p {mul(qhat, vn[i])};
          L             c {0};
          const L       lo{add_carry(p.Lo, carry, c)};
          carry = static_cast<L>(p.Hi + c);
          un[i + j] = sub_borrow(un[i + j], lo, borrow);
        }
        un[j + n] = sub_borrow(un[j + n], carry, borrow);
        if (borrow != 0) // q̂ was one too large: add back
        {
          --qhat;
          un[j + n] = static_cast<L>(un[j + n] + add_n(un + j, un + j, vn, n));
        }
        q[j] = qhat;
      }
      shift_right(r, n, un, n, s); // denormalize the remainder
    }
  } // namespace limb

  // gcd(a, b) of non-negative a and b by Euclid (0 when both are), with rem(a, b) the remainder.
  inline constexpr auto remainder_of = [](const auto& a, const auto& b) { return a % b; };
  template <class I, class Rem = decltype(remainder_of)>
  constexpr I euclid_gcd(I a, I b, Rem rem = remainder_of)
  {
    const auto zero = [](const I& v)
    {
      if constexpr (requires { v.is_zero(); })
        return v.is_zero();
      else
        return v.empty();
    };
    while (!zero(b))
    {
      I t = rem(a, b);
      a = std::move(b);
      b = std::move(t);
    }
    return a;
  }

  // x divided by p as often as p divides it (x ≠ 0), and how often.
  // A wide x (with Word limbs) divides limb-wise; any other integer type by its own % and /.
  template <class I>
  constexpr std::int64_t strip_factor(I& x, std::uint64_t p)
  {
    std::int64_t k{0};
    if constexpr (requires { x.Word; })
    {
      constexpr std::size_t N{sizeof(x.Word) / sizeof(x.Word[0])};
      if (p == 2)
      {
        std::size_t w{0};
        while (w < N && x.Word[w] == 0)
          ++w;
        const int s{static_cast<int>(w) * 64 + (w < N ? std::countr_zero(x.Word[w]) : 0)};
        x = x >> s;
        return s;
      }
      for (;;)
      {
        std::uint64_t       q[N];
        const std::uint64_t r{limb::div_1(q, x.Word, N, p)};
        if (r != 0)
          return k;
        std::copy_n(q, N, x.Word);
        ++k;
      }
    }
    else
    {
      const I d{p};
      for (; x % d == I{0}; x = x / d)
        ++k;
      return k;
    }
  }

  // x^n for n ≥ 0 by squaring.
  // For exact multiplication only: a rounded product would round differently from the repeated product.
  template <class T>
  constexpr T pow_by_squaring(T x, unsigned n)
  {
    T r{1};
    while (n != 0)
    {
      if (n & 1u)
        r = r * x;
      n >>= 1;
      if (n != 0)
        x = x * x;
    }
    return r;
  }
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_LIMB_ALGORITHMS_HPP
