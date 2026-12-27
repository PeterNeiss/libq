// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_MATH_INTEGER_HPP
#define LIBQ_MATH_INTEGER_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>
#include <q/math/detail/functions.hpp> // the call forms

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <iterator>
#include <numeric>

// Counting and number theory, exact:
//   factorial(n)              n!
//   binomial(n, k)            C(n, k): 0 for k > n
//   falling_factorial(n, k)   n·(n−1)···(n−k+1), the k-permutations: 0 for k > n
//   rising_factorial(n, k)    n·(n+1)···(n+k−1): 1 for k = 0
//   multinomial(k1, …, km)    (k1 + … + km)! / (k1!···km!)
//   gcd(a, b), lcm(a, b)      as std::gcd and std::lcm: ≥ 0, gcd(0, 0) = 0, lcm(0, b) = 0
// Each result type is the range its inputs can produce, worked out at compile time:
// [1, 20!] for factorial of an id<"[0..20]">. A result whose limit would pass max_count_bits has no type.
// A count (n, k) is a num on the integers from 0, of any size; gcd and lcm take lattices of any sign and size.
namespace q::math
{
  namespace detail
  {
    using namespace q::detail;

    // The bits a counting result's limit may have (16384: 1754!, C(16000, 8000)).
    inline constexpr int max_count_bits = 16384;

    // A count: a num on the integers from 0, of any size.
    template <class N>
    concept count = num_like<N> && integer_lattice<N> && lower_of<N> >= 0;

    template <num_like N>
    inline constexpr grid_int count_lower = grid_numerator(lower_of<N>);
    template <num_like N>
    inline constexpr grid_int count_upper = grid_numerator(upper_of<N>);
    // A count at run time: a builtin up to 64 bits, else a wide integer.
    template <int Bits>
    using count_work_t = std::conditional_t<(Bits <= 64), std::uint64_t, wide_uint<limbs_for_bits(Bits)>>;
    template <num_like N>
    using count_t = count_work_t<bit_width_of(count_upper<N>)>;

    // The value of a num on an integer lattice as W, which is wide enough for it.
    template <class W, num_like X>
    constexpr W integer_value(const X& x)
    {
      if constexpr (values_fit_int64<X>)
        return static_cast<W>(to_value(x));
      else
      {
        const auto e{exact_of(x)}; // an integer: the denominator divides
        return static_cast<W>(e.Num / e.Den);
      }
    }

    template <num_like N>
    constexpr count_t<N> count_value(const N& n)
    {
      if constexpr (values_fit_int64<N>)
        return static_cast<std::uint64_t>(to_value(n));
      else
        return static_cast<count_t<N>>(integer_value<wide_sint<limbs_for_bits(bit_width_of(count_upper<N>) + 1)>>(n));
    }

    // Compile time: the limits of the results, as magnitudes.
    // Each product stops once it passes max_count_bits (Fits false), so a grid far too large fails fast.
    struct counted
    {
      big::mag Value{std::uint64_t{1}};
      bool     Fits = true;
    };

    constexpr void check_fits(counted& c)
    {
      if (big::bit_width(c.Value) > max_count_bits)
        c.Fits = false;
    }
    // A one-limb factor takes the short multiplication.
    constexpr void times(counted& c, const big::mag& q)
    {
      if (q.empty() || c.Value.empty())
      {
        c.Value.clear();
        return;
      }
      if (q.size() == 1)
      {
        if (const std::uint64_t carry = limb::mul_1(c.Value.data(), c.Value.data(), c.Value.size(), q[0]))
          c.Value.push_back(carry);
      }
      else
        c.Value = big::mul(c.Value, q);
      check_fits(c);
    }
    constexpr void divided_by(counted& c, std::uint64_t q)
    {
      limb::div_1(c.Value.data(), c.Value.data(), c.Value.size(), q);
      big::trim(c.Value);
    }
    constexpr big::mag mag_of(std::uint64_t v) { return v == 0 ? big::mag{} : big::mag{v}; }
    constexpr big::mag plus(const big::mag& a, std::uint64_t b) { return big::add(a, mag_of(b)); }
    constexpr bool     less(const big::mag& a, const big::mag& b) { return big::compare(a, b) < 0; }

    // lo · (lo + 1) ··· (lo + count − 1), 1 for count 0 (lo ≥ 1).
    constexpr counted product(const big::mag& lo, const big::mag& count)
    {
      counted c;
      for (std::uint64_t i = 0; less(mag_of(i), count) && c.Fits; ++i)
        times(c, plus(lo, i));
      return c;
    }
    constexpr counted factorial_count(const big::mag& n)
    {
      return less(n, big::mag{2}) ? counted{} : product(big::mag{2}, big::sub(n, big::mag{1}));
    }
    constexpr counted falling_count(const big::mag& n, const big::mag& k)
    {
      if (less(n, k))
        return counted{big::mag{}, true};
      return product(plus(big::sub(n, k), 1), k);
    }
    constexpr counted rising_count(const big::mag& n, const big::mag& k)
    {
      if (k.empty())
        return counted{};
      if (n.empty())
        return counted{big::mag{}, true};
      return product(n, k);
    }
    // r · C(s, k), by the multiplicative rule over t = min(k, s − k) steps:
    // each intermediate r·C(s − t + i − 1, i − 1)·(s − t + i) is a multiple of i.
    constexpr void times_binomial(counted& r, const big::mag& s, const big::mag& k)
    {
      const big::mag rest = big::sub(s, k), t = less(rest, k) ? rest : k, base = big::sub(s, t);
      for (std::uint64_t i = 1; !less(t, mag_of(i)) && r.Fits; ++i)
      {
        times(r, plus(base, i));
        divided_by(r, i);
      }
    }
    constexpr counted binomial_count(const big::mag& n, const big::mag& k)
    {
      if (less(n, k))
        return counted{big::mag{}, true};
      counted c;
      times_binomial(c, n, k);
      return c;
    }
    template <std::size_t M>
    constexpr counted multinomial_count(const std::array<big::mag, M>& ks)
    {
      counted  r;
      big::mag s;
      for (const big::mag& k : ks)
      {
        s = big::add(s, k);
        times_binomial(r, s, k);
      }
      return r;
    }

    // The integer grid [lo, hi]; Fits false when hi passes max_count_bits.
    struct count_grid
    {
      grid Grid{grid_number{0}};
      bool Fits = true;
    };
    consteval count_grid make_count_grid(const counted& lo, const counted& hi)
    {
      if (!lo.Fits || !hi.Fits)
        return {grid{grid_number{0}}, false};
      const grid_number l{big_int::from_mag(lo.Value, false)};
      const grid_number h{big_int::from_mag(hi.Value, false)};
      if (l == h)
        return {grid{l}, true};
      return {grid{interval{l, h}, grid_number{1}}, true};
    }

    // factorial is increasing in n.
    template <count N>
    inline constexpr count_grid factorial_grid =
      make_count_grid(factorial_count(count_lower<N>.magnitude()), factorial_count(count_upper<N>.magnitude()));

    // falling_factorial is increasing in n and, while k ≤ n, in k;
    // the corner (lowest n, highest k) is 0 when k can pass n there.
    // (A consteval function, not an immediately invoked lambda: GCC 16 takes the address of such a lambda's invoker.)
    consteval count_grid falling_grid_of(const grid_int& a, const grid_int& b, const grid_int& c, const grid_int& d)
    {
      const counted hi{b < c ? counted{big::mag{}, true} : falling_count(b.magnitude(), std::min(d, b).magnitude())};
      const counted lo{a < d ? counted{big::mag{}, true} : falling_count(a.magnitude(), c.magnitude())};
      return make_count_grid(lo, hi);
    }
    template <count N, count K>
    inline constexpr count_grid falling_grid =
      falling_grid_of(count_lower<N>, count_upper<N>, count_lower<K>, count_upper<K>);

    // rising_factorial is increasing in both for n ≥ 1; rising(0, k ≥ 1) is 0.
    consteval count_grid rising_grid_of(const grid_int& a, const grid_int& b, const grid_int& c, const grid_int& d)
    {
      const grid_int zero{0};
      const counted  lo{a == zero && zero < d ? counted{big::mag{}, true}
                                              : rising_count(a.magnitude(), c.magnitude())};
      const counted  hi{zero < b    ? rising_count(b.magnitude(), d.magnitude())
                      : c == zero ? counted{}
                                  : counted{big::mag{}, true}};
      return make_count_grid(lo, hi);
    }
    template <count N, count K>
    inline constexpr count_grid rising_grid =
      rising_grid_of(count_lower<N>, count_upper<N>, count_lower<K>, count_upper<K>);

    // binomial is increasing in n for k ≤ n, and in k unimodal with its peak at n/2: the largest at the highest n
    // and the k nearest the peak, the smallest at the lowest n and an end of k's range (0 when k can pass n).
    consteval count_grid binomial_grid_of(const grid_int& a, const grid_int& b, const grid_int& c, const grid_int& d)
    {
      counted hi{big::mag{}, true};
      if (c <= b)
        hi = binomial_count(b.magnitude(), std::clamp(b / grid_int{2}, c, std::min(d, b)).magnitude());
      counted lo{big::mag{}, true};
      if (d <= a)
      {
        const counted x{binomial_count(a.magnitude(), c.magnitude())},
                      y{binomial_count(a.magnitude(), d.magnitude())};
        lo = big::compare(x.Value, y.Value) <= 0 ? x : y;
      }
      return make_count_grid(lo, hi);
    }
    template <count N, count K>
    inline constexpr count_grid binomial_grid =
      binomial_grid_of(count_lower<N>, count_upper<N>, count_lower<K>, count_upper<K>);

    // multinomial is increasing in each count.
    template <count... Ks>
    inline constexpr count_grid multinomial_grid =
      make_count_grid(multinomial_count(std::array<big::mag, sizeof...(Ks)>{count_lower<Ks>.magnitude()...}),
                      multinomial_count(std::array<big::mag, sizeof...(Ks)>{count_upper<Ks>.magnitude()...}));
    // The sum of the counts' limits: the run-time sum's width.
    template <count... Ks>
    inline constexpr int sum_bits = bit_width_of((count_upper<Ks> + ...));

    // The lattices of gcd and lcm: every value of X is a multiple of its unit u (gcd of Lower and Notch,
    // |Lower| for a point), so every gcd is a multiple of gcd(u_a, u_b) and every lcm of lcm(u_a, u_b).
    template <num_like X>
    inline constexpr bool holds_zero = grid_of<X>.representable(grid_number{0});
    // The least |v| over X's values.
    template <num_like X>
    consteval grid_number least_magnitude()
    {
      const grid_number lo{lower_of<X>}, hi{upper_of<X>};
      if (lo >= 0)
        return lo;
      if (hi <= 0)
        return -hi;
      const grid_number n {notch_of<X>};
      const grid_number up{lo + grid_round<round_mode::ceil>(-lo / n) * n}; // the first value ≥ 0
      const grid_number dn{up - n};                                         // the last ≤ 0
      return up < -dn ? up : -dn;
    }
    consteval grid lattice_grid(const grid_number& lo, const grid_number& hi, const grid_number& unit_value)
    {
      if (lo == hi)
        return grid{lo};
      return grid{interval{lo, hi}, unit_value};
    }
    template <num_like A, num_like B>
    consteval grid gcd_grid_of()
    {
      const grid_number g{gcd(q::detail::unit_of<A>, q::detail::unit_of<B>)};
      if (point_grid<A> && point_grid<B>) // the gcd itself
        return grid{g};
      if (g == 0) // both the point 0
        return grid{grid_number{0}};
      const grid_number ma{abs_bound<A>}, mb{abs_bound<B>};
      grid_number       hi{ma < mb ? ma : mb};
      if (holds_zero<A> && hi < mb)
        hi = mb;
      if (holds_zero<B> && hi < ma)
        hi = ma;
      hi = grid_round<round_mode::floor>(hi / g) * g;
      const grid_number lo{holds_zero<A> && holds_zero<B> ? grid_number{0} : g};
      return lattice_grid(lo, hi, g);
    }
    template <num_like A, num_like B>
    inline constexpr grid gcd_grid = gcd_grid_of<A, B>();
    // What gcd and lcm take: a lattice or a point.
    // Every value is a whole number of gcd_unit, the gcd of the value units.
    template <num_like X>
    inline constexpr bool has_lattice = notched<X> || point_grid<X>;
    template <num_like A, num_like B>
    inline constexpr grid_number gcd_unit = gcd(q::detail::unit_of<A>, q::detail::unit_of<B>);
    template <num_like A, num_like B>
    inline constexpr bool integer_operands = integer_lattice<A> && integer_lattice<B>;

    // lcm(x, y) = |x·y| / gcd(x, y): at most |x·y| on integers, |x·y| / gcd_unit on fractions.
    template <num_like A, num_like B>
    inline constexpr grid_number lcm_upper =
      integer_operands<A, B> ? abs_bound<A> * abs_bound<B>
                             : abs_bound<A> * abs_bound<B> / gcd_unit<A, B>;
    template <num_like A, num_like B>
    consteval grid lcm_grid_of()
    {
      const grid_number ua{q::detail::unit_of<A>}, ub{q::detail::unit_of<B>};
      if (ua == 0 || ub == 0) // a point 0: every lcm is 0
        return grid{grid_number{0}};
      const grid_number l{ua / gcd(ua, ub) * ub};
      if (point_grid<A> && point_grid<B>) // the lcm itself
        return grid{l};
      const grid_number hi{lcm_upper<A, B>};
      if (holds_zero<A> || holds_zero<B>)
        return lattice_grid(grid_number{0}, hi, l);
      const grid_number la{least_magnitude<A>()}, lb{least_magnitude<B>()};
      const grid_number lo{grid_round<round_mode::ceil>((la < lb ? lb : la) / l) * l};
      return lattice_grid(lo, hi, l);
    }
    template <num_like A, num_like B>
    inline constexpr grid lcm_grid = lcm_grid_of<A, B>();
    template <num_like A, num_like B>
    inline constexpr bool lcm_fits = bit_width_of(grid_numerator(lcm_upper<A, B>)) <= max_count_bits;

    // Run time: the counts in a work integer W, sized from the result's limit,
    // plus a factor's bits where a step multiplies first. The number of factors is never wide:
    // a result within max_count_bits has at most that many factors of 2 or more.
    template <class W, class Q>
    constexpr void times(W& w, const Q& q) noexcept
    {
      if constexpr (wide_integer<W> && std::integral<Q>)
        limb::mul_1(w.Word, w.Word, std::size(w.Word), q);
      else if constexpr (wide_integer<W>)
        w = w * static_cast<W>(q);
      else
        w *= static_cast<std::uint64_t>(q); // a factor of a 64-bit result fits 64 bits
    }
    template <class W>
    constexpr void divided_by(W& w, std::uint64_t q) noexcept
    {
      if constexpr (wide_integer<W>)
        limb::div_1(w.Word, w.Word, std::size(w.Word), q);
      else
        w /= q;
    }
    template <class W, class C>
    constexpr W product(const C& lo, std::uint64_t count) noexcept
    {
      W w{1};
      for (std::uint64_t i = 0; i < count; ++i)
        times(w, lo + static_cast<C>(i));
      return w;
    }
    template <class W, class C>
    constexpr void times_binomial(W& r, const C& s, const C& k) noexcept
    {
      const std::uint64_t t{static_cast<std::uint64_t>(std::min(k, s - k))};
      for (std::uint64_t i = 1; i <= t; ++i)
      {
        times(r, s - static_cast<C>(t) + static_cast<C>(i));
        divided_by(r, i);
      }
    }

    // The num of R that holds the integer v, which the caller proves lies in R. (A caller returns a point itself.)
    template <num_like R, class W>
    constexpr R lattice_num(const W& v) noexcept
    {
      static_assert(!point_storage<R>);
      if constexpr (notch_of<R> == 1)
        return integer_num<R>(v);
      else if constexpr (wide_integer<W>)
      {
        constexpr W lo{static_cast<W>(grid_numerator(lower_of<R>))};
        constexpr W n {static_cast<W>(grid_numerator(notch_of<R>))};
        return R::from_raw(raw_of_slot<R>(W::divmod(v - lo, n).Quotient), unsafe);
      }
      else
        return R::from_raw(raw_from_offset<R>((static_cast<std::uint64_t>(v)
                                               - static_cast<std::uint64_t>(lower_int64<R>))
                                              / notch64<R>.Num),
                           unsafe);
    }

    template <num_like R>
    inline constexpr int result_bits = bit_width_of(grid_numerator(upper_of<R>));

    // i! for i ≤ Hi, when Hi! fits 64 bits: one load.
    template <std::uint64_t Hi>
    inline constexpr auto factorial_table = []
    {
      std::array<std::uint64_t, Hi + 1> t{};
      std::uint64_t                     f{1};
      for (std::uint64_t i = 0; i <= Hi; ++i)
      {
        f *= i < 2 ? 1 : i;
        t[i] = f;
      }
      return t;
    }();

#define LIBQ_WHY_count(fn) "q::math::" #fn ": the counts are nums on the integers from 0 (id<\"[0..20]\">)"
#define LIBQ_WHY_too_large(fn)                                                                      \
  "q::math::" #fn ": the result would pass 16384 bits (math::detail::max_count_bits) - narrow the " \
  "input grids"

    template <num_like N>
      requires detail::count<N> && (detail::factorial_grid<N>.Fits)
    [[nodiscard]] constexpr auto factorial_of([[maybe_unused]] N n) noexcept
    {
      using R = id<key{detail::factorial_grid<N>.Grid}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else
      {
        // A result within max_count_bits has n ≤ 1754: a builtin count.
        const std::uint64_t v{static_cast<std::uint64_t>(detail::count_value(n))};
        if constexpr (detail::result_bits<R> <= 64)
          return detail::lattice_num<R>(
            detail::factorial_table<static_cast<std::uint64_t>(detail::count_upper<N>)>[v]);
        else
        {
          using W = detail::count_work_t<detail::result_bits<R>>;
          return detail::lattice_num<R>(v < 2 ? W{1} : detail::product<W>(std::uint64_t{2}, v - 1));
        }
      }
    }

    template <num_like N, num_like K>
      requires detail::count<N> && detail::count<K> && (detail::falling_grid<N, K>.Fits)
    [[nodiscard]] constexpr auto falling_factorial_of([[maybe_unused]] N n, [[maybe_unused]] K k) noexcept
    {
      using R = id<key{detail::falling_grid<N, K>.Grid}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else
      {
        using W = detail::count_work_t<detail::result_bits<R>>;
        using C =
          detail::count_work_t<std::max(bit_width_of(detail::count_upper<N>), bit_width_of(detail::count_upper<K>))>;
        const C a{detail::count_value(n)}, b{detail::count_value(k)};
        // b ≤ a: a nonzero result within max_count_bits has few factors.
        return detail::lattice_num<R>(b > a ? W{0}
                                               : detail::product<W>(a - b + C{1}, static_cast<std::uint64_t>(b)));
      }
    }

    template <num_like N, num_like K>
      requires detail::count<N> && detail::count<K> && (detail::rising_grid<N, K>.Fits)
    [[nodiscard]] constexpr auto rising_factorial_of([[maybe_unused]] N n, [[maybe_unused]] K k) noexcept
    {
      using R = id<key{detail::rising_grid<N, K>.Grid}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else
      {
        using W = detail::count_work_t<detail::result_bits<R>>;
        using C = detail::count_t<N>;
        const C    a{detail::count_value(n)};
        const auto b{detail::count_value(k)};
        // a ≥ 1 and b ≥ 1: a result within max_count_bits has few factors.
        return detail::lattice_num<R>(b == decltype(b){0} ? W{1}
                                       : a == C{0}         ? W{0}
                                                           : detail::product<W>(a, static_cast<std::uint64_t>(b)));
      }
    }

    template <num_like N, num_like K>
      requires detail::count<N> && detail::count<K> && (detail::binomial_grid<N, K>.Fits)
    [[nodiscard]] constexpr auto binomial_of([[maybe_unused]] N n, [[maybe_unused]] K k) noexcept
    {
      using R = id<key{detail::binomial_grid<N, K>.Grid}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else
      {
        // c·(n − t + i) before the division by i.
        using W = detail::count_work_t<detail::result_bits<R> + bit_width_of(detail::count_upper<N>)>;
        using C =
          detail::count_work_t<std::max(bit_width_of(detail::count_upper<N>), bit_width_of(detail::count_upper<K>))>;
        const C a{detail::count_value(n)}, b{detail::count_value(k)};
        W       c{static_cast<std::uint64_t>(b > a ? 0 : 1)};
        if (b <= a)
          detail::times_binomial(c, a, b);
        if constexpr (detail::wide_integer<W> && detail::result_bits<R> <= 64)
          return detail::lattice_num<R>(static_cast<std::uint64_t>(c));
        else
          return detail::lattice_num<R>(c);
      }
    }

    template <num_like... Ks>
      requires(sizeof...(Ks) >= 1) && (detail::count<Ks> && ...) && (detail::multinomial_grid<Ks...>.Fits)
    [[nodiscard]] constexpr auto multinomial_of([[maybe_unused]] Ks... ks) noexcept
    {
      using R = id<key{detail::multinomial_grid<Ks...>.Grid}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else
      {
        // r·(s − t + i) before the division by i.
        using W = detail::count_work_t<detail::result_bits<R> + detail::sum_bits<Ks...>>;
        using C = detail::count_work_t<detail::sum_bits<Ks...>>;
        W r{1};
        C s{0};
        for (const C k : {static_cast<C>(detail::count_value(ks))...})
        {
          s = s + k;
          detail::times_binomial(r, s, k);
        }
        if constexpr (detail::wide_integer<W> && detail::result_bits<R> <= 64)
          return detail::lattice_num<R>(static_cast<std::uint64_t>(r));
        else
          return detail::lattice_num<R>(r);
      }
    }

    // For fractional lattices: x's value in units of gcd_unit, as a magnitude in an unsigned type
    // that holds both operands', and the R of n such units.
    template <num_like A, num_like B, int Bits, class X>
    constexpr auto magnitude_in_units(const X& x)
    {
      using S = int_for_bits_t<Bits, true>;
      const S v{value_in_units<S, gcd_unit<A, B>>(x)};
      return static_cast<count_work_t<Bits>>(v < S{0} ? -v : v);
    }
    template <num_like R, num_like A, num_like B, class W>
    constexpr R from_units(const W& n)
    {
      return from_value_in_units<R, gcd_unit<A, B>>(n);
    }

    // The gcd and the lcm of two magnitudes of one unsigned type, builtin or wide (lcm: both nonzero).
    template <class U>
    constexpr U any_gcd(const U& a, const U& b)
    {
      if constexpr (wide_integer<U>)
        return wide_gcd(a, b);
      else if constexpr (sizeof(U) == sizeof(std::uint64_t))
        return limb::gcd(a, b);
      else
        return std::gcd(a, b);
    }
    template <class U>
    constexpr U any_lcm(const U& a, const U& b)
    {
      return a / any_gcd(a, b) * b;
    }

    // gcd and lcm of two lattices: of integers as std::gcd and std::lcm; of fractions x = a·u and y = b·u,
    // u·gcd(a, b) and u·lcm(a, b).
    template <num_like A, num_like B>
      requires detail::has_lattice<A> && detail::has_lattice<B>
    [[nodiscard]] constexpr auto gcd_of([[maybe_unused]] A a, [[maybe_unused]] B b) noexcept
    {
      using R = id<key{detail::gcd_grid<A, B>}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else if constexpr (!detail::integer_operands<A, B>)
      {
        constexpr grid_number u{detail::gcd_unit<A, B>};
        constexpr int         bits{std::max(bit_width_of(grid_numerator(abs_bound<A> / u)),
                                            bit_width_of(grid_numerator(abs_bound<B> / u)))};
        const auto ux{detail::magnitude_in_units<A, B, bits>(a)}, uy{detail::magnitude_in_units<A, B, bits>(b)};
        return detail::from_units<R, A, B>(detail::any_gcd(ux, uy));
      }
      else
      {
        // Magnitudes in one unsigned type that holds both.
        constexpr int bits{std::max(bit_width_of(grid_numerator(abs_bound<A>)),
                                    bit_width_of(grid_numerator(abs_bound<B>)))};
        using S = detail::int_for_bits_t<bits, true>;
        using U = detail::count_work_t<bits>;
        const S x{detail::integer_value<S>(a)}, y{detail::integer_value<S>(b)};
        const U ux{static_cast<U>(x < S{0} ? -x : x)}, uy{static_cast<U>(y < S{0} ? -y : y)};
        return detail::lattice_num<R>(detail::any_gcd(ux, uy));
      }
    }

    template <num_like A, num_like B>
      requires detail::has_lattice<A> && detail::has_lattice<B> && detail::lcm_fits<A, B>
    [[nodiscard]] constexpr auto lcm_of([[maybe_unused]] A a, [[maybe_unused]] B b) noexcept
    {
      using R = id<key{detail::lcm_grid<A, B>}>;
      if constexpr (detail::point_grid<R>) // its one value
        return R{};
      else if constexpr (!detail::integer_operands<A, B>)
      {
        // |a| / gcd · |b| in units of u, in a type that holds the limit's units.
        constexpr int bits{bit_width_of(grid_numerator(detail::lcm_upper<A, B> / detail::gcd_unit<A, B>))};
        const auto    ux{detail::magnitude_in_units<A, B, bits>(a)}, uy{detail::magnitude_in_units<A, B, bits>(b)};
        using U = decltype(ux);
        if (ux == U{0} || uy == U{0})
          return detail::from_units<R, A, B>(U{0});
        return detail::from_units<R, A, B>(detail::any_lcm(ux, uy));
      }
      else
      {
        // |a| / gcd · |b|, in a type that holds the product's limit.
        constexpr int bits{bit_width_of(grid_numerator(detail::lcm_upper<A, B>))};
        using S = detail::int_for_bits_t<bits, true>;
        using U = detail::count_work_t<bits>;
        const S x{detail::integer_value<S>(a)}, y{detail::integer_value<S>(b)};
        const U ux{static_cast<U>(x < S{0} ? -x : x)}, uy{static_cast<U>(y < S{0} ? -y : y)};
        if (ux == U{0} || uy == U{0})
          return detail::lattice_num<R>(U{0});
        return detail::lattice_num<R>(detail::any_lcm(ux, uy));
      }
    }

    // The tags (math/detail/functions.hpp), each deduced output the result's own grid.
#define LIBQ_COUNT_TAG(fn)                                                                              \
  struct fn##_fn                                                                                        \
  {                                                                                                     \
    static constexpr bool rounds = false;                                                               \
    template <class... In>                                                                              \
    static constexpr bool takes = (num_like<In> && ...) && requires(const In&... x) { fn##_of(x...); }; \
    template <class... In>                                                                              \
    using result = decltype(fn##_of(std::declval<const In&>()...));                                     \
    template <class Out, class... In>                                                                   \
    [[nodiscard]] static constexpr Out eval(const In&... x)                                             \
    {                                                                                                   \
      return Out{fn##_of(x...)};                                                                        \
    }                                                                                                   \
  };
    LIBQ_COUNT_TAG(factorial)
    LIBQ_COUNT_TAG(falling_factorial)
    LIBQ_COUNT_TAG(rising_factorial)
    LIBQ_COUNT_TAG(binomial)
    LIBQ_COUNT_TAG(multinomial)
    LIBQ_COUNT_TAG(gcd)
    LIBQ_COUNT_TAG(lcm)
#undef LIBQ_COUNT_TAG
  } // namespace detail

  LIBQ_MATH_FUNCTION(factorial, detail::factorial_fn)
  LIBQ_MATH_FUNCTION(falling_factorial, detail::falling_factorial_fn)
  LIBQ_MATH_FUNCTION(rising_factorial, detail::rising_factorial_fn)
  LIBQ_MATH_FUNCTION(binomial, detail::binomial_fn)
  LIBQ_MATH_FUNCTION(multinomial, detail::multinomial_fn)
  LIBQ_MATH_FUNCTION(gcd, detail::gcd_fn)
  LIBQ_MATH_FUNCTION(lcm, detail::lcm_fn)

  // The cases a function does not take, with the reason.
#define LIBQ_WHY_integers(fn) \
  "q::math::" #fn ": the operands need a lattice (a notch or a point); a continuous grid has none"
  template <auto... Spec, num_like N>
    requires(!detail::count<N>)
  auto factorial(const N&) = delete (LIBQ_WHY_count(factorial));
  template <auto... Spec, num_like N>
    requires detail::count<N> && (!detail::factorial_grid<N>.Fits)
  auto factorial(const N&) = delete (LIBQ_WHY_too_large(factorial));
  template <auto... Spec, num_like N, num_like K>
    requires(!detail::count<N> || !detail::count<K>)
  auto falling_factorial(const N&, const K&) = delete (LIBQ_WHY_count(falling_factorial));
  template <auto... Spec, num_like N, num_like K>
    requires detail::count<N> && detail::count<K> && (!detail::falling_grid<N, K>.Fits)
  auto falling_factorial(const N&, const K&) = delete (LIBQ_WHY_too_large(falling_factorial));
  template <auto... Spec, num_like N, num_like K>
    requires(!detail::count<N> || !detail::count<K>)
  auto rising_factorial(const N&, const K&) = delete (LIBQ_WHY_count(rising_factorial));
  template <auto... Spec, num_like N, num_like K>
    requires detail::count<N> && detail::count<K> && (!detail::rising_grid<N, K>.Fits)
  auto rising_factorial(const N&, const K&) = delete (LIBQ_WHY_too_large(rising_factorial));
  template <auto... Spec, num_like N, num_like K>
    requires(!detail::count<N> || !detail::count<K>)
  auto binomial(const N&, const K&) = delete (LIBQ_WHY_count(binomial));
  template <auto... Spec, num_like N, num_like K>
    requires detail::count<N> && detail::count<K> && (!detail::binomial_grid<N, K>.Fits)
  auto binomial(const N&, const K&) = delete (LIBQ_WHY_too_large(binomial));
  template <auto... Spec, num_like... Ks>
    requires(sizeof...(Ks) >= 1) && (!(detail::count<Ks> && ...))
  auto multinomial(const Ks&...) = delete (LIBQ_WHY_count(multinomial));
  template <auto... Spec, num_like... Ks>
    requires(sizeof...(Ks) >= 1) && (detail::count<Ks> && ...) && (!detail::multinomial_grid<Ks...>.Fits)
  auto multinomial(const Ks&...) = delete (LIBQ_WHY_too_large(multinomial));
  template <auto... Spec, num_like A, num_like B>
    requires(!detail::has_lattice<A> || !detail::has_lattice<B>)
  auto gcd(const A&, const B&) = delete (LIBQ_WHY_integers(gcd));
  template <auto... Spec, num_like A, num_like B>
    requires(!detail::has_lattice<A> || !detail::has_lattice<B>)
  auto lcm(const A&, const B&) = delete (LIBQ_WHY_integers(lcm));
  template <auto... Spec, num_like A, num_like B>
    requires detail::has_lattice<A> && detail::has_lattice<B> && (!detail::lcm_fits<A, B>)
  auto lcm(const A&, const B&) = delete (LIBQ_WHY_too_large(lcm));

#undef LIBQ_WHY_count
#undef LIBQ_WHY_too_large
#undef LIBQ_WHY_integers
} // namespace q::math

#endif // LIBQ_MATH_INTEGER_HPP
