// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Internal: include <q/id.hpp>, not this.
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

// The limb primitives and array kernels behind wide_int, big_rational, the math engine's fixed-point arrays and the
// text output, and three algorithms for any integer type: Euclid's gcd, stripping a factor, and a power by squaring.
namespace q::detail
{
  namespace limb
  {
    // The gcd of two 64-bit integers, by the binary algorithm: with both odd, the difference replaces the larger one,
    // its zeros shifted out. No step branches on the values. (std::gcd does, and mispredicts every third time,
    // which takes twice as long.)
    constexpr std::uint64_t gcd(std::uint64_t a, std::uint64_t b) noexcept
    {
      if (a == 0 || b == 0)
        return a | b;
      const int shift{std::countr_zero(a | b)};
      a >>= std::countr_zero(a);
      b >>= std::countr_zero(b);
      while (a != b)
      {
        const std::uint64_t d   {a - b};
        const bool          less{a < b};
        b = less ? a : b;
        a = (less ? 0 - d : d) >> std::countr_zero(d);
      }
      return a << shift;
    }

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

    // a·b as {hi, lo} from 32-bit halves, for a target without unsigned __int128.
    // Compiled everywhere, so that the tests compare it with the native product.
    constexpr pair<std::uint64_t> mul_split(std::uint64_t a, std::uint64_t b) noexcept
    {
      const std::uint64_t al {a & 0xffffffffu}, ah{a >> 32};
      const std::uint64_t bl {b & 0xffffffffu}, bh{b >> 32};
      const std::uint64_t ll {al * bl}, lh{al * bh}, hl{ah * bl}, hh{ah * bh};
      const std::uint64_t mid{(ll >> 32) + (lh & 0xffffffffu) + (hl & 0xffffffffu)};
      return {hh + (lh >> 32) + (hl >> 32) + (mid >> 32), (ll & 0xffffffffu) | (mid << 32)};
    }

    // One 32-bit quotient digit of {n, next} / d for a normalized d and n < d:
    // estimated from d's top half, corrected at most twice. n becomes the remainder.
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

    // {hi, lo} / d by 32-bit digits (Knuth's algorithm D), for hi < d, on a target without unsigned __int128.
    // Compiled everywhere, like mul_split.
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

    // a·b as {hi, lo}.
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

    // The low limb of a·b. (Written a * b, two 16-bit limbs would multiply as int and overflow.)
    template <std::unsigned_integral L>
    constexpr L mul_low(L a, L b) noexcept
    {
      return static_cast<L>(std::uint64_t{a} * b);
    }

    // a·b <=> c·d, exactly.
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

    // {hi, lo} / d as {quotient, remainder}. Pre: hi < d, so that the quotient fits L.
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

    // Division by a normalized d (its top bit set) through its reciprocal v = ⌊(b² − 1)/d⌋ − b, b the limbs' base
    // (Möller and Granlund, "Improved division by invariant integers", 2011): two multiplications and no divide,
    // for hi < d. One reciprocal serves every limb of a long division.
    template <std::unsigned_integral L>
    constexpr L reciprocal(L d) noexcept
    {
      return div(static_cast<L>(~d), static_cast<L>(~L{0}), d).Hi; // ~d < d: d is normalized
    }
    template <std::unsigned_integral L>
    constexpr pair<L> div_preinv(L u1, L u0, L d, L v) noexcept
    {
      const pair<L> p {mul(v, u1)};
      const L       q0{static_cast<L>(p.Lo + u0)};
      L             q1{static_cast<L>(p.Hi + u1 + (q0 < p.Lo) + 1)};
      L             r {static_cast<L>(u0 - mul_low(q1, d))};
      if (r > q0)
      {
        --q1;
        r = static_cast<L>(r + d);
      }
      if (r >= d) [[unlikely]]
      {
        ++q1;
        r = static_cast<L>(r - d);
      }
      return {q1, r};
    }
    // The same for a divisor of two limbs, their algorithms 6 and 4: v = ⌊(b³ − 1)/{d1, d0}⌋ − b, and one quotient limb
    // of {u2, u1, u0}, for {u2, u1} < {d1, d0}. The remainder replaces {u2, u1}.
    template <std::unsigned_integral L>
    constexpr L reciprocal(L d1, L d0) noexcept
    {
      L v{reciprocal(d1)};
      L p{static_cast<L>(mul_low(d1, v) + d0)};
      if (p < d0)
      {
        --v;
        if (p >= d1)
        {
          --v;
          p = static_cast<L>(p - d1);
        }
        p = static_cast<L>(p - d1);
      }
      const pair<L> t{mul(v, d0)};
      p = static_cast<L>(p + t.Hi);
      if (p < t.Hi)
      {
        --v;
        if (p > d1 || (p == d1 && t.Lo >= d0))
          --v;
      }
      return v;
    }
    template <std::unsigned_integral L>
    constexpr L div_preinv(L& u2, L& u1, L u0, L d1, L d0, L v) noexcept
    {
      const pair<L> p {mul(v, u2)};
      const L       q0{static_cast<L>(p.Lo + u1)};
      L             q {static_cast<L>(p.Hi + u2 + (q0 < p.Lo))};
      const pair<L> t {mul(d0, q)};
      L             b1{0}, b2{0};
      L             r0{sub_borrow(u0, d0, b1)};
      L             r1{static_cast<L>(u1 - mul_low(d1, q) - d1 - b1)};
      r0 = sub_borrow(r0, t.Lo, b2);
      r1 = static_cast<L>(r1 - t.Hi - b2);
      ++q;
      if (r1 >= q0)
      {
        --q;
        L c{0};
        r0 = add_carry(r0, d0, c);
        r1 = static_cast<L>(r1 + d1 + c);
      }
      if (r1 > d1 || (r1 == d1 && r0 >= d0)) [[unlikely]]
      {
        ++q;
        L b{0};
        r0 = sub_borrow(r0, d0, b);
        r1 = static_cast<L>(r1 - d1 - b);
      }
      u2 = r1;
      u1 = r0;
      return q;
    }

    // Array kernels over (pointer, length), least significant limb first, after GMP's mpn layer.
    // An output may alias an input where noted.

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
    // r[0, n) −= a·q; what the limb above still has to give.
    template <std::unsigned_integral L>
    constexpr L submul_1(L* r, const L* a, std::size_t n, L q) noexcept
    {
      L carry{0}, borrow{0};
      for (std::size_t i = 0; i < n; ++i)
      {
        const pair<L> p {mul(q, a[i])};
        L             c {0};
        const L       lo{add_carry(p.Lo, carry, c)};
        carry = static_cast<L>(p.Hi + c);
        r[i]  = sub_borrow(r[i], lo, borrow);
      }
      return static_cast<L>(carry + borrow);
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
    // q[0, n) = a / d, top down (q may alias a); a mod d. With flip_a all ones the dividend is ~a, with flip_q the
    // quotient is written as ~q.
    template <std::unsigned_integral L>
    constexpr L div_1(L* q, const L* a, std::size_t n, L d, L flip_a = 0, L flip_q = 0) noexcept
    {
      L rem{0};
      if (n < 3) // too short to earn a reciprocal
      {
        for (std::size_t i = n; i-- > 0;)
        {
          const pair<L> t{div(rem, static_cast<L>(a[i] ^ flip_a), d)};
          q[i] = static_cast<L>(t.Hi ^ flip_q);
          rem  = t.Lo;
        }
        return rem;
      }
      const int s{std::countl_zero(d)}, back{bits<L> - 1 - s}; // (>> 1 >> back: s may be 0)
      d = static_cast<L>(d << s);
      const L inv {reciprocal(d)};
      L       high{static_cast<L>(a[n - 1] ^ flip_a)};
      rem = static_cast<L>(static_cast<L>(high >> 1) >> back);
      for (std::size_t i = n; i-- > 0;)
      {
        const L       low{i > 0 ? static_cast<L>(a[i - 1] ^ flip_a) : L{0}};
        const L       u  {static_cast<L>(static_cast<L>(high << s) | static_cast<L>(static_cast<L>(low >> 1) >> back))};
        const pair<L> t  {div_preinv(rem, u, d, inv)};
        q[i] = static_cast<L>(t.Hi ^ flip_q);
        rem  = t.Lo;
        high = low;
      }
      return static_cast<L>(rem >> s);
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
    // a[0, n) << s in place, for s below a limb's bits; the bits shifted out.
    template <std::unsigned_integral L>
    constexpr L shift_up(L* a, std::size_t n, int s) noexcept
    {
      if (s == 0)
        return 0;
      const int back{bits<L> - s};
      const L   out {static_cast<L>(a[n - 1] >> back)};
      for (std::size_t i = n; i-- > 1;)
        a[i] = static_cast<L>(static_cast<L>(a[i] << s) | static_cast<L>(a[i - 1] >> back));
      a[0] = static_cast<L>(a[0] << s);
      return out;
    }
    // r[0, rn) = a[0, an) << s, the bits past rn dropped. Pre: r is 0 and aliases nothing.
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

    // Long division (Knuth's algorithm D, TAOCP 4.3.1, each quotient limb from the divisor's top two limbs):
    // u has m limbs and room for one more, v has n limbs, 2 ≤ n ≤ m, with v[n−1] != 0.
    // Writes m−n+1 quotient limbs to q and n remainder limbs to r, and overwrites u and v.
    template <std::unsigned_integral L>
    constexpr void div_n(L* u, std::size_t m, L* v, std::size_t n, L* q, L* r) noexcept
    {
      const int s{std::countl_zero(v[n - 1])}; // normalize: the divisor's top bit set
      shift_up(v, n, s);
      const L d1{v[n - 1]}, d0{v[n - 2]}, inv{reciprocal(d1, d0)};
      L       top{shift_up(u, m, s)};
      for (std::size_t j = m - n + 1; j-- > 0;)
      {
        L* const w{u + j}; // {top, w[n−1], …, w[0]} less than b·v: one quotient limb
        L        qhat;
        if (top == d1 && w[n - 1] == d0) [[unlikely]]
        {
          qhat = static_cast<L>(~L{0});
          submul_1(w, v, n, qhat);
          top = w[n - 1];
        }
        else
        {
          L next{w[n - 1]};
          qhat = div_preinv(top, next, w[n - 2], d1, d0, inv);
          const L below{submul_1(w, v, n - 2, qhat)};
          L       b1{0}, b2{0};
          w[n - 2] = sub_borrow(next, below, b1);
          top      = sub_borrow(top, b1, b2);
          if (b2 != 0) [[unlikely]] // one too large: add back
          {
            --qhat;
            top = static_cast<L>(top + d1 + add_n(w, w, v, n - 1));
          }
        }
        q[j] = qhat;
      }
      u[n - 1] = top;
      shift_right(r, n, u, n, s); // denormalize the remainder
    }

    // The limb a negative number's sign repeats: all ones, else 0.
    template <std::unsigned_integral L>
    constexpr L sign_limb(bool negative) noexcept
    {
      return negative ? static_cast<L>(~L{0}) : L{0};
    }
    // a = −a, of n limbs.
    template <std::unsigned_integral L>
    [[gnu::always_inline]] constexpr void negate(L* a, std::size_t n) noexcept
    {
      L carry{1};
#pragma GCC unroll 4
      for (std::size_t i = 0; i < n; ++i)
        a[i] = add_carry(static_cast<L>(~a[i]), L{0}, carry);
    }

    // a / d for a divisor of one limb, without a negation of the operands: a negative a reads as ~a = |a| − 1, and what
    // that misses is one more in the remainder. fa and fq are the signs of a and the quotient, as limbs.
    template <std::unsigned_integral L>
    [[gnu::always_inline]] constexpr void divide_by_limb(L* q, L* r, const L* a, L fa, L d, L fq,
                                                         std::size_t size) noexcept
    {
      std::size_t n{size};
      while (n > 0 && a[n - 1] == fa)
        q[--n] = fq;
      L          rem{static_cast<L>(div_1(q, a, n, d, fa, fq) + (fa & 1))};
      const bool full{rem == d};
      if (full)
        rem = 0;
      // The quotient is x + full, and q holds x or ~x: −(x + full) = ~x + 1 − full.
      for (std::size_t i = 0, carry = full != (fq != 0); carry != 0 && i < size; ++i)
        carry = (q[i] = static_cast<L>(q[i] + 1)) == 0;
      const L fr{rem != 0 ? fa : L{0}};
      r[0] = static_cast<L>((rem ^ fr) + (fr & 1));
      for (std::size_t i = 1; i < size; ++i)
        r[i] = fr;
    }

    // The truncated quotient q and remainder r of a and b ≠ 0, all of size limbs, a and b negative where said.
    // u (size + 1 limbs) and v are scratch. Inlined with a small constant size, its limbs stay in registers.
    template <std::unsigned_integral L>
    [[gnu::always_inline]] constexpr void divide(L* q, L* r, const L* a, bool a_negative, const L* b, bool b_negative,
                                                 std::size_t size, L* u, L* v) noexcept
    {
      const L fa{sign_limb<L>(a_negative)}, fb{sign_limb<L>(b_negative)};
      const L d {static_cast<L>((b[0] ^ fb) + (fb & 1))}; // |b|, where it has one limb
      L       above{d == 0};
#pragma GCC unroll 4
      for (std::size_t i = 1; i < size; ++i)
        above |= static_cast<L>(b[i] ^ fb);
      if (above == 0)
        return divide_by_limb(q, r, a, fa, d, static_cast<L>(fa ^ fb), size);
#pragma GCC unroll 4
      for (std::size_t i = 0; i < size; ++i)
      {
        u[i] = a[i];
        v[i] = b[i];
        q[i] = r[i] = 0;
      }
      if (a_negative) // (the least number reads correctly as an unsigned magnitude)
        negate(u, size);
      if (b_negative)
        negate(v, size);
      const std::size_t m{top_size(u, size)}, n{top_size(v, size)};
      if (m < n)
      {
#pragma GCC unroll 4
        for (std::size_t i = 0; i < size; ++i)
          r[i] = a[i];
        return;
      }
      div_n(u, m, v, n, q, r);
      if (a_negative != b_negative)
        negate(q, size);
      if (a_negative)
        negate(r, size);
    }

    // The same as one function for every size (inlined, it was 1 to 3 KB for each). Its work follows the limbs in use.
    template <std::unsigned_integral L>
    [[gnu::noinline]] constexpr void divide_any(L* q, L* r, const L* a, bool a_negative, const L* b, bool b_negative,
                                                std::size_t size, L* u, L* v) noexcept
    {
      // The top limbs that only repeat the signs drop out, but for one: −bᵏ has k limbs below its sign, bᵏ has k + 1.
      const L     fa{sign_limb<L>(a_negative)}, fb{sign_limb<L>(b_negative)};
      std::size_t used{size};
      while (used > 1 && a[used - 1] == fa && b[used - 1] == fb)
        --used;
      if (used < size)
        ++used;
      divide(q, r, a, a_negative, b, b_negative, used, u, v);
      if (used == size)
        return;
      const L fq{sign_limb<L>(q[used - 1] >> (bits<L> - 1) != 0)}, fr{sign_limb<L>(r[used - 1] >> (bits<L> - 1) != 0)};
      for (std::size_t i = used; i < size; ++i)
      {
        q[i] = fq;
        r[i] = fr;
      }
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

  // x^n for n ≥ 0 by squaring. For exact multiplication only: a rounded product would differ from the repeated one.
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
