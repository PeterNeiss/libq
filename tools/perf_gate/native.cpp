// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The kernels of docs/advanced/native-speed.md, each in up to three forms over 1024 valid inputs:
//   _native   what one writes in plain C++, without a thought for range or rounding
//   _careful  plain C++ that keeps the library's promises: the same result for every input
//   _libq     the library
// Where _careful costs what _libq does, the promise costs it. native.py runs and tabulates them.
// The last line of a run is a hash of the results: _careful and _libq must agree.
#include <q/id.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/math.hpp>

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <expected>
#include <random>
#include <string_view>
#include <vector>

namespace q::units { // (where a unit's text finds it)
inline constexpr auto full_turn = unit<"tr", 2_q * pi * si::radian>;
}

using namespace q;
using i16  = std::int16_t;
using i32  = std::int32_t;
using i64  = std::int64_t;
using i128 = __int128;
using u8   = std::uint8_t;
using u16  = std::uint16_t;
using u32  = std::uint32_t;
using u64  = std::uint64_t;

constexpr int count = 1024;
#define EACH(i) for (int i = 0; i < count; ++i)
#define KERNEL [[gnu::noinline]]
#define RESTRICT __restrict

// add: a sum into its own type
using byte = id<"[0..100]">;
using pair = id<"[0..200]">;
KERNEL void add_native(const u8* RESTRICT a, const u8* RESTRICT b, u8* RESTRICT c) { EACH(i) c[i] = static_cast<u8>(a[i] + b[i]); }
KERNEL void add_libq(const byte* RESTRICT a, const byte* RESTRICT b, pair* RESTRICT c) { EACH(i) c[i] = a[i] + b[i]; }

// check: a sum that may not fit
KERNEL bool check_careful(const u8* RESTRICT a, const u8* RESTRICT b, u8* RESTRICT c) {
    u8 failed = 0;
    EACH(i) {
        const u8 s = static_cast<u8>(a[i] + b[i]);
        const u8 past = s > 100;
        failed |= past;
        c[i] = past ? c[i] : s;
    }
    return failed != 0;
}
KERNEL bool check_libq(const byte* RESTRICT a, const byte* RESTRICT b, byte* RESTRICT c) {
    error_set failed;
    EACH(i) c[i].on_error(failed) = a[i] + b[i];
    return !failed.empty();
}

// nine and words: the same where the sum needs nine bits, and with the whole int16 range
using byte200 = id<"[0..200]">;
using word    = id<"[-32768..32767]">;
template <class T, class Wide, i32 Lo, i32 Hi>
[[gnu::always_inline]] inline bool checked_sums(const T* RESTRICT a, const T* RESTRICT b, T* RESTRICT c) {
    T failed = 0;
    EACH(i) {
        const Wide s = static_cast<Wide>(a[i] + b[i]);
        const bool past = s < Lo || s > Hi;
        failed |= past;
        c[i] = past ? c[i] : static_cast<T>(s);
    }
    return failed != 0;
}
KERNEL bool nine_careful(const u8* RESTRICT a, const u8* RESTRICT b, u8* RESTRICT c) { return checked_sums<u8, i16, 0, 200>(a, b, c); }
KERNEL bool nine_libq(const byte200* RESTRICT a, const byte200* RESTRICT b, byte200* RESTRICT c) {
    error_set failed;
    EACH(i) c[i].on_error(failed) = a[i] + b[i];
    return !failed.empty();
}
KERNEL bool words_careful(const i16* RESTRICT a, const i16* RESTRICT b, i16* RESTRICT c) { return checked_sums<i16, i32, -32768, 32767>(a, b, c); }
KERNEL bool words_libq(const word* RESTRICT a, const word* RESTRICT b, word* RESTRICT c) {
    error_set failed;
    EACH(i) c[i].on_error(failed) = a[i] + b[i];
    return !failed.empty();
}

// total: a running total that keeps its value when a step fails
using sum_t = id<"[0..200000]">;
KERNEL i32 total_native(const u8* a) {
    i32 s = 0;
    EACH(i) s += a[i];
    return s;
}
KERNEL i32 total_careful(const u8* a, bool& failed) {
    i32 s = 0;
    EACH(i) {
        const i32 t = s + a[i];
        if (t > 200000) [[unlikely]]
            failed = true;
        else
            s = t;
    }
    return s;
}
KERNEL sum_t total_libq(const byte* a, error& ec) {
    sum_t s{};
    EACH(i) s.on_error(ec) += a[i];
    return s;
}
KERNEL auto total_sum(const std::vector<byte>& a) { return sum<sum_t>(a); }

// dot: the exact sum of Q15 products
using q15 = id<"[-1..1) 1/32768">;
using dot_t = id<"[-0x1p16..0x1p16] 0x1p-30 unsafe">;
KERNEL i32 dot_native(const i16* a, const i16* b) { // 32 bits: it overflows
    u32 s = 0;
    EACH(i) s += static_cast<u32>(a[i] * b[i]);
    return static_cast<i32>(s);
}
KERNEL i64 dot_careful(const i16* a, const i16* b) {
    i64 s = 0;
    EACH(i) s += a[i] * b[i];
    return s;
}
KERNEL dot_t dot_libq(const q15* a, const q15* b) {
    dot_t s{};
    EACH(i) s += a[i] * b[i];
    return s;
}

// wide: a product of two 52-bit numbers, rounded
using w50 = id<"[-2..2] 0x1p-50 clamp|round_half_away">;
KERNEL void wide_native(const double* RESTRICT a, const double* RESTRICT b, double* RESTRICT c) { EACH(i) c[i] = a[i] * b[i]; }
KERNEL void wide_careful(const i64* RESTRICT a, const i64* RESTRICT b, i64* RESTRICT c) {
    constexpr i64 most = i64{1} << 51;
    EACH(i) {
        const i128 p = static_cast<i128>(a[i]) * b[i];
        c[i] = std::clamp(static_cast<i64>((p + (i128{1} << 49) + (p >> 127)) >> 50), -most, most);
    }
}
KERNEL void wide_libq(const w50* RESTRICT a, const w50* RESTRICT b, w50* RESTRICT c) { EACH(i) c[i] = mul<w50>(a[i], b[i]); }

// full: the sign of a sum of two full 64-bit integers
using whole = id<"[-9223372036854775808..9223372036854775807]">;
KERNEL i64 full_native(const i64* a, const i64* b) { // it wraps
    i64 n = 0;
    EACH(i) n += static_cast<i64>(static_cast<u64>(a[i]) + static_cast<u64>(b[i])) > 0;
    return n;
}
KERNEL i64 full_careful(const i64* a, const i64* b) {
    i64 n = 0;
    EACH(i) n += static_cast<i128>(a[i]) + b[i] > 0;
    return n;
}
KERNEL i64 full_libq(const whole* a, const whole* b) {
    i64 n = 0;
    EACH(i) n += a[i] + b[i] > 0;
    return n;
}

// floor and near: a Q15 product back onto Q15; tenths: the same onto 1/1000
using q15_floor = id<"[-1..1) 1/32768 clamp|round_floor">;
using q15_near  = id<"[-1..1) 1/32768 clamp|round_half_away">;
KERNEL void floor_native(const i16* RESTRICT a, const i16* RESTRICT b, i16* RESTRICT c) { EACH(i) c[i] = static_cast<i16>((a[i] * b[i]) >> 15); }
KERNEL void floor_careful(const i16* RESTRICT a, const i16* RESTRICT b, i16* RESTRICT c) { EACH(i) c[i] = static_cast<i16>(std::min((a[i] * b[i]) >> 15, 32767)); }
KERNEL void floor_libq(const q15* RESTRICT a, const q15* RESTRICT b, q15_floor* RESTRICT c) { EACH(i) c[i] = mul<q15_floor>(a[i], b[i]); }
KERNEL void near_careful(const i16* RESTRICT a, const i16* RESTRICT b, i16* RESTRICT c) {
    EACH(i) {
        const i32 p = a[i] * b[i];
        c[i] = static_cast<i16>(std::min((p + 0x4000 + (p >> 31)) >> 15, 32767));
    }
}
KERNEL void near_libq(const q15* RESTRICT a, const q15* RESTRICT b, q15_near* RESTRICT c) { EACH(i) c[i] = mul<q15_near>(a[i], b[i]); }
using milli  = id<"[-10..10] 1/1000">;
using millis = id<"[-100..100] 1/1000 round_half_away">;
KERNEL void decimal_careful(const i16* RESTRICT a, const i16* RESTRICT b, i32* RESTRICT c) {
    EACH(i) {
        const i32 p = a[i] * b[i];
        c[i] = (p + (p < 0 ? -500 : 500)) / 1000;
    }
}
KERNEL void decimal_libq(const milli* RESTRICT a, const milli* RESTRICT b, millis* RESTRICT c) { EACH(i) c[i] = mul<millis>(a[i], b[i]); }

// saturate: a sum of the whole int16 range
using s16 = id<"[-32768..32767] clamp">;
KERNEL void saturate_native(const i16* RESTRICT a, const i16* RESTRICT b, i16* RESTRICT c) { EACH(i) c[i] = static_cast<i16>(a[i] + b[i]); }
KERNEL void saturate_careful(const i16* RESTRICT a, const i16* RESTRICT b, i16* RESTRICT c) { EACH(i) c[i] = static_cast<i16>(std::clamp(a[i] + b[i], -32768, 32767)); }
KERNEL void saturate_libq(const s16* RESTRICT a, const s16* RESTRICT b, s16* RESTRICT c) { EACH(i) c[i] = a[i] + b[i]; }

// quotient: onto 1/1024, rounded down; fraction: exactly
using share      = id<"[1..60000]">;
using ratio     = id<"[0..60000] 1/1024 round_floor">;
using fraction  = decltype(share{1} / share{1});
KERNEL void quotient_native(const double* RESTRICT a, const double* RESTRICT b, double* RESTRICT c) { EACH(i) c[i] = a[i] / b[i]; }
KERNEL void quotient_careful(const u16* RESTRICT a, const u16* RESTRICT b, u32* RESTRICT c) {
    // (Exact: a dividend below 2^53 has no quotient that the double's rounding lifts to the next integer.)
    EACH(i) c[i] = static_cast<u32>(static_cast<i32>(static_cast<double>(a[i] * 1024) / static_cast<double>(b[i])));
}
KERNEL void quotient_libq(const share* RESTRICT a, const share* RESTRICT b, ratio* RESTRICT c) { EACH(i) c[i] = div<ratio>(a[i], b[i]); }
struct reduced { u16 Num, Den; };
KERNEL void fraction_careful(const u16* RESTRICT a, const u16* RESTRICT b, reduced* RESTRICT c) {
    EACH(i) {
        const u16 g = std::gcd(a[i], b[i]);
        c[i] = {static_cast<u16>(a[i] / g), static_cast<u16>(b[i] / g)};
    }
}
KERNEL void fraction_libq(const share* RESTRICT a, const share* RESTRICT b, fraction* RESTRICT c) { EACH(i) c[i] = a[i] / b[i]; }

// sin, exp and atan, onto 2^-20 and 2^-52
using angle = id<"[-4..4] 0x1p-20">;
constexpr auto sin20 = [](angle x) { return math::sin<per<(1 << 20)>>(x, round_half_away); };
constexpr auto sin52 = [](angle x) { return math::sin<per<(std::int64_t{1} << 52)>>(x, round_half_away); };
constexpr auto exp20 = [](angle x) { return math::exp<per<(1 << 20)>>(x, round_half_away); };
constexpr auto exp52 = [](angle x) { return math::exp<per<(std::int64_t{1} << 52)>>(x, round_half_away); };
constexpr auto atan20 = [](angle x) { return math::atan<per<(1 << 20)>>(x, round_half_away); };
constexpr auto atan52 = [](angle x) { return math::atan<per<(std::int64_t{1} << 52)>>(x, round_half_away); };
KERNEL void exp_native(const double* RESTRICT a, double* RESTRICT c) { EACH(i) c[i] = std::exp(a[i]); }
KERNEL void exp20_libq(const angle* RESTRICT a, decltype(exp20(angle{}))* RESTRICT c) { EACH(i) c[i] = exp20(a[i]); }
KERNEL void exp52_libq(const angle* RESTRICT a, decltype(exp52(angle{}))* RESTRICT c) { EACH(i) c[i] = exp52(a[i]); }
KERNEL void atan_native(const double* RESTRICT a, double* RESTRICT c) { EACH(i) c[i] = std::atan(a[i]); }
KERNEL void atan20_libq(const angle* RESTRICT a, decltype(atan20(angle{}))* RESTRICT c) { EACH(i) c[i] = atan20(a[i]); }
KERNEL void atan52_libq(const angle* RESTRICT a, decltype(atan52(angle{}))* RESTRICT c) { EACH(i) c[i] = atan52(a[i]); }
KERNEL void sin_native(const double* RESTRICT a, double* RESTRICT c) { EACH(i) c[i] = std::sin(a[i]); }
KERNEL void sin20_libq(const angle* RESTRICT a, decltype(sin20(angle{}))* RESTRICT c) { EACH(i) c[i] = sin20(a[i]); }
KERNEL void sin52_libq(const angle* RESTRICT a, decltype(sin52(angle{}))* RESTRICT c) { EACH(i) c[i] = sin52(a[i]); }

// amplitude: a product in steps of 1/10000 · 2^-50, rounded onto 2^-36
using amplitude = id<"[-30000..30000] 1/10000">;
using arcs      = id<"[-60000..60000] 0x1p-36 clamp|round_half_away">;
KERNEL void amplitude_careful(const i32* RESTRICT a, const i64* RESTRICT b, i64* RESTRICT c) {
    constexpr i128 half = i128{5000} << 14; // of 10000·2^14
    EACH(i) {
        const i128 p = static_cast<i128>(a[i]) * b[i];
        const u64  m = static_cast<u64>((p < 0 ? half - p : p + half) >> 18) / 625;
        c[i] = p < 0 ? -static_cast<i64>(m) : static_cast<i64>(m);
    }
}
KERNEL void amplitude_libq(const amplitude* RESTRICT a, const w50* RESTRICT b, arcs* RESTRICT c) { EACH(i) c[i] = mul<arcs>(a[i], b[i]); }

// fine: a double onto 1e-17, to the nearest by its exact value
using fine = id<"[-50..50] 1e-17 clamp|round_half_away">;
KERNEL void fine_libq(const double* RESTRICT a, fine* RESTRICT c) { EACH(i) c[i] = fine::try_make(a[i]).value_or(fine{}); }

// phase: the sine of an angle in turns
using phase = id<"[0..1) 0x1p-50 [tr] wrap">;
constexpr auto phase50 = [](phase x) { return math::sin<per<(std::int64_t{1} << 50)>>(x, round_half_away); };
KERNEL void phase_native(const double* RESTRICT a, double* RESTRICT c) { EACH(i) c[i] = std::sin(6.283185307179586 * a[i]); }
KERNEL void phase50_libq(const phase* RESTRICT a, decltype(phase50(phase{}))* RESTRICT c) { EACH(i) c[i] = phase50(a[i]); }

// tens: a − a mod 10, which the reader sees stays in range, and the intervals do not
using small = id<"[0..200]">;
using small_clamp = id<"[0..200] clamp">;
KERNEL void tens_native(const u8* RESTRICT a, u8* RESTRICT c) { EACH(i) c[i] = static_cast<u8>(a[i] - a[i] % 10); }
KERNEL void tens_careful(const u8* RESTRICT a, u8* RESTRICT c) { EACH(i) c[i] = static_cast<u8>(std::clamp(a[i] - a[i] % 10, 0, 200)); }
KERNEL void tens_libq(const small* RESTRICT a, small_clamp* RESTRICT c) { EACH(i) c[i] = a[i] - a[i] % 10_q; }

// call: a sum that may not fit, returned by a function that is not inlined; plain: one that always fits
KERNEL u8 plain_call_native(u8 a, u8 b) { return static_cast<u8>(a + b); }
KERNEL auto plain_call_libq(byte a, byte b) { return a + b; }
KERNEL bool call_careful(u8 a, u8 b, u8& c) {
    const u32 s = u32{a} + b;
    if (s > 100)
        return false;
    c = static_cast<u8>(s);
    return true;
}
KERNEL std::expected<byte, error> call_libq(byte a, byte b) { return byte::try_make(a + b); }

// in: a double onto 1/100, to the nearest by its exact value, the limits kept; out: a number as a double
using cent = id<"[-1000..1000] 1/100">;
using cent_clamp = id<"[-1000..1000] 1/100 clamp|round_half_away">;
KERNEL void in_native(const double* RESTRICT a, i32* RESTRICT c) { EACH(i) c[i] = static_cast<i32>(a[i] * 100 + (a[i] < 0 ? -0.5 : 0.5)); }
KERNEL void in_careful(const double* RESTRICT a, i32* RESTRICT c) {
    EACH(i) {
        const double v = std::fabs(a[i]);
        if (!(v <= 1000)) {
            c[i] = a[i] < 0 ? -100000 : a[i] > 0 ? 100000 : 0;
            continue;
        }
        const double p = v * 100, e = std::fma(v, 100, -p); // v·100 = p + e
        i32          t = static_cast<i32>(p);
        const double f = p - t;
        t += f > 0.5 || (f == 0.5 && e >= 0);
        c[i] = a[i] < 0 ? -t : t;
    }
}
KERNEL void in_libq(const double* RESTRICT a, cent_clamp* RESTRICT c) { EACH(i) c[i] = cent_clamp::try_make(a[i]).value_or(cent_clamp{}); }
KERNEL void out_native(const i32* RESTRICT a, double* RESTRICT c) { EACH(i) c[i] = a[i] / 100.0; }
KERNEL void out_libq(const cent* RESTRICT a, double* RESTRICT c) { EACH(i) c[i] = a[i].to<double>(); }

namespace {
std::mt19937_64 random_bits{11};
template <class T>
std::vector<T> integers(i64 lo, i64 hi) {
    std::vector<T> v(count);
    for (T& x : v)
        x = static_cast<T>(lo + static_cast<i64>(random_bits() % (static_cast<u64>(hi) - static_cast<u64>(lo) + 1)));
    return v;
}
// The nums whose value is x notches of T.
template <class T, class X>
std::vector<T> nums(const std::vector<X>& v) {
    std::vector<T> r;
    for (const X x : v)
        r.push_back(T::from_raw(detail::raw_from_offset<T>(static_cast<u64>(static_cast<i64>(x))
                                                           - detail::slot_base<T>.template truncate_to<u64>()), unsafe));
    return r;
}
template <class T>
u64 bits_of(const T& x) {
    if constexpr (std::floating_point<T>)
        return std::bit_cast<u64>(x);
    else if constexpr (std::integral<T>)
        return static_cast<u64>(static_cast<i64>(x));
    else if constexpr (std::same_as<T, reduced>)
        return u64{x.Num} * 65536 + x.Den;
    else if constexpr (std::same_as<T, fraction>)
        return static_cast<u64>(x.numerator().template to<i64>()) * 65536
             + static_cast<u64>(x.denominator().template to<i64>());
    else
        return static_cast<u64>(detail::value_index<i64>(x));
}
template <class T>
u64 hash_of(const std::vector<T>& v) {
    u64 h = 0;
    for (const T& x : v)
        h = h * 31 + bits_of(x);
    return h;
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 3)
        return 1;
    const std::string_view kernel = argv[1];
    const int              repeat = std::atoi(argv[2]);
    u64                    hash   = 0;
    bool                   known  = false;
// Runs the named kernel `repeat` times, the results read each time.
#define RUN(name, call, result)                   \
    if (kernel == #name) {                        \
        for (int r = 0; r < repeat; ++r) {        \
            call;                                 \
            asm volatile("" ::: "memory");        \
        }                                         \
        hash  = result;                           \
        known = true;                             \
    }
#define MAP(name, a, b, T)                                                    \
    if (kernel == #name) {                                                    \
        std::vector<T> c(count);                                              \
        RUN(name, name((a).data(), (b).data(), c.data()), hash_of(c))         \
    }
#define MAP1(name, a, T)                                                      \
    if (kernel == #name) {                                                    \
        std::vector<T> c(count);                                              \
        RUN(name, name((a).data(), c.data()), hash_of(c))                     \
    }
    u64 n = 0;
    {
        const auto a = integers<u8>(0, 50), b = integers<u8>(0, 50);
        const auto x = nums<byte>(a), y = nums<byte>(b);
        MAP(add_native, a, b, u8) MAP(add_libq, x, y, pair) MAP(check_careful, a, b, u8) MAP(check_libq, x, y, byte)
        bool  failed = false;
        error ec{};
        RUN(total_native, n = bits_of(total_native(a.data())), n)
        RUN(total_careful, n = bits_of(total_careful(a.data(), failed)), n)
        RUN(total_libq, n = bits_of(total_libq(x.data(), ec)), n)
        RUN(total_sum, n = bits_of(*total_sum(x)), n)
        RUN(plain_call_native, n = 0; EACH(i) n += plain_call_native(a[i], b[i]), n)
        RUN(plain_call_libq, n = 0; EACH(i) n += bits_of(plain_call_libq(x[i], y[i])), n)
        RUN(call_careful, n = 0; EACH(i) { u8 c; if (call_careful(a[i], b[i], c)) n += c; }, n)
        RUN(call_libq, n = 0; EACH(i) if (const auto c = call_libq(x[i], y[i])) n += bits_of(*c), n)
    }
    {
        const auto a = integers<i16>(-32768, 32767), b = integers<i16>(-32768, 32767);
        const auto x = nums<q15>(a), y = nums<q15>(b);
        const auto s = nums<s16>(a), t = nums<s16>(b);
        RUN(dot_native, n = bits_of(dot_native(a.data(), b.data())), n)
        RUN(dot_careful, n = bits_of(dot_careful(a.data(), b.data())), n)
        RUN(dot_libq, n = bits_of(dot_libq(x.data(), y.data())), n)
        const auto v = nums<word>(a), w = nums<word>(b);
        MAP(words_careful, a, b, i16) MAP(words_libq, v, w, word)
        MAP(floor_native, a, b, i16) MAP(floor_careful, a, b, i16) MAP(floor_libq, x, y, q15_floor)
        MAP(near_careful, a, b, i16) MAP(near_libq, x, y, q15_near)
        MAP(saturate_native, a, b, i16) MAP(saturate_careful, a, b, i16) MAP(saturate_libq, s, t, s16)
    }
    {
        const auto a = integers<i16>(-10000, 10000), b = integers<i16>(-10000, 10000);
        const auto x = nums<milli>(a), y = nums<milli>(b);
        MAP(decimal_careful, a, b, i32) MAP(decimal_libq, x, y, millis)
    }
    {
        constexpr i64 most = i64{1} << 51;
        const auto    a = integers<i64>(-most, most), b = integers<i64>(-most, most);
        const auto    x = nums<w50>(a), y = nums<w50>(b);
        const std::vector<double> d(a.begin(), a.end()), e(b.begin(), b.end());
        MAP(wide_native, d, e, double) MAP(wide_careful, a, b, i64) MAP(wide_libq, x, y, w50)
    }
    {
        std::vector<i64> a(count), b(count);
        for (int i = 0; i < count; ++i) {
            a[static_cast<std::size_t>(i)] = static_cast<i64>(random_bits());
            b[static_cast<std::size_t>(i)] = static_cast<i64>(random_bits());
        }
        const auto x = nums<whole>(a), y = nums<whole>(b);
        RUN(full_native, n = bits_of(full_native(a.data(), b.data())), n)
        RUN(full_careful, n = bits_of(full_careful(a.data(), b.data())), n)
        RUN(full_libq, n = bits_of(full_libq(x.data(), y.data())), n)
    }
    {
        const auto a = integers<u16>(1, 60000), b = integers<u16>(1, 60000);
        const auto x = nums<share>(a), y = nums<share>(b);
        const std::vector<double> d(a.begin(), a.end()), e(b.begin(), b.end());
        MAP(quotient_native, d, e, double) MAP(quotient_careful, a, b, u32) MAP(quotient_libq, x, y, ratio)
        MAP(fraction_careful, a, b, reduced) MAP(fraction_libq, x, y, fraction)
    }
    {
        const auto          x = nums<angle>(integers<i32>(-(4 << 20), 4 << 20));
        std::vector<double> d;
        for (const angle v : x)
            d.push_back(v.to<double>());
        MAP1(exp_native, d, double) MAP1(exp20_libq, x, decltype(exp20(angle{}))) MAP1(exp52_libq, x, decltype(exp52(angle{})))
        MAP1(atan_native, d, double) MAP1(atan20_libq, x, decltype(atan20(angle{}))) MAP1(atan52_libq, x, decltype(atan52(angle{})))
        MAP1(sin_native, d, double) MAP1(sin20_libq, x, decltype(sin20(angle{}))) MAP1(sin52_libq, x, decltype(sin52(angle{})))
    }
    {
        const auto a = integers<u8>(0, 200);
        const auto x = nums<small>(a);
        const auto b = integers<u8>(0, 200);
        const auto z = nums<byte200>(b), u = nums<byte200>(a);
        MAP(nine_careful, a, b, u8) MAP(nine_libq, u, z, byte200)
        MAP1(tens_native, a, u8) MAP1(tens_careful, a, u8) MAP1(tens_libq, x, small_clamp)
        const auto cents = integers<i32>(-100000, 100000);
        const auto y     = nums<cent>(cents);
        MAP1(out_native, cents, double) MAP1(out_libq, y, double)
        std::vector<double> d(count);
        for (double& v : d)
            v = static_cast<double>(random_bits() >> 11) * 0x1p-53 * 2000 - 1000;
        MAP1(in_native, d, i32) MAP1(in_careful, d, i32) MAP1(in_libq, d, cent_clamp)
    }
    {
        constexpr i64 most = i64{1} << 51;
        const auto    d = integers<i32>(-300000000, 300000000);
        const auto    e = integers<i64>(-most, most);
        const auto    u = nums<amplitude>(d);
        const auto    v = nums<w50>(e);
        MAP(amplitude_careful, d, e, i64) MAP(amplitude_libq, u, v, arcs)
        std::vector<double> f(count), g(count);
        std::vector<phase>  p;
        for (std::size_t i = 0; i < f.size(); ++i) {
            g[i] = static_cast<double>(random_bits() >> 14) * 0x1p-50;
            f[i] = g[i] * 100 - 50;
            p.push_back(phase{phase::rep::try_make(g[i]).value(), units::full_turn});
        }
        MAP1(fine_libq, f, fine) MAP1(phase_native, g, double) MAP1(phase50_libq, p, decltype(phase50(phase{})))
    }
    if (!known)
        return 1;
    std::printf("%016llx\n", static_cast<unsigned long long>(hash));
}
