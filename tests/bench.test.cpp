// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//---------------------------------------------------------------------------
// num microbenchmarks, measured by tests/bench_harness.hpp.
//
// Every group is one table with the NATIVE implementation as its first row,
// so the `relative` column reads directly as "num costs X% of native" (100% =
// parity, >100% = faster than native). Hardware perf counters (instructions,
// cycles, branches) appear when the kernel grants perf_event access;
// otherwise the table has the time columns only.
//
//   ./libq.bench                # tables to stdout
//   ./libq.bench <file.md>      # write tables to <file.md> (docs/performance.md)
//
// The `libq.perf_report` CMake target (LIBQ_BUILD_TOOLS=ON) regenerates docs/performance.md with it.
//---------------------------------------------------------------------------
#include "bench_harness.hpp"

#include <q/dynid.hpp>
#include <q/id.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/math.hpp>

#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using namespace q;
using namespace q::detail;
using bench::do_not_optimize;

namespace {
std::ostream* g_out = &std::cout;

// One table per operation; the first row is the native baseline for the
// `relative` column. minIters pins enough work per epoch that sub-ns rows
// measure stably even on a laptop governor (batched groups pass a small
// count: their unit of work is already `batch` elements).
bench::table group(const char* title, std::uint64_t minIters = 300'000) {
    return bench::table{g_out, title, minIters};
}

//-------------------------------------------------------------------------
// checked_u8: minimal exception-checked bounded integer [0, 200] — the
// "hand-rolled safety" baseline.
//-------------------------------------------------------------------------
struct checked_u8 {
    std::uint8_t value{};
    checked_u8() = default;
    explicit checked_u8(int v) {
        if (v < 0 || v > 200)
            throw std::out_of_range("checked_u8");
        value = static_cast<std::uint8_t>(v);
    }
    friend checked_u8 operator+(checked_u8 a, checked_u8 b) {
        int sum = a.value + b.value;
        if (sum > 200)
            throw std::out_of_range("checked_u8 +");
        checked_u8 r;
        r.value = static_cast<std::uint8_t>(sum);
        return r;
    }
    friend checked_u8 operator*(checked_u8 a, checked_u8 b) {
        int prod = a.value * b.value;
        if (prod > 200)
            throw std::out_of_range("checked_u8 *");
        checked_u8 r;
        r.value = static_cast<std::uint8_t>(prod);
        return r;
    }
};

using u200          = id<"[0..200] unsafe">;
using u200k         = id<"[0..200'000] unsafe">;
using u200k_checked = id<"[0..200'000]">;
using s100k         = id<"[-100'000..100'000] unsafe">;
using s9k           = id<"[-500..9000] unsafe">;
using u255          = id<"[0..255] unsafe">;

// The checked rows' channel: a store the grids cannot prove reports into an
// error (nothing throws), so the checked rows store through this one, and
// main checks it after the run. The inputs below are in range: it stays 0.
error g_checked_ec{};

// A run-time value stored into T through that channel: the benchmarks'
// inputs, and the checked rows' stores.
template <class T, class V>
T input(const V& v) {
    return T{v, make_policy<detail::none>(g_checked_ec)};
}

// Cycling input pool — defeats constant folding in the scalar groups (the
// old bench used literal constants, which let both sides fold).
constexpr std::size_t kMask = 1023;
struct scalar_inputs {
    std::vector<int> a, b;
    scalar_inputs(int alo, int ahi, int blo, int bhi) {
        for (std::size_t i = 0; i <= kMask; ++i) {
            a.push_back(alo + static_cast<int>((i * 7 + 3) % static_cast<std::size_t>(ahi - alo + 1)));
            b.push_back(blo + static_cast<int>((i * 13 + 5) % static_cast<std::size_t>(bhi - blo + 1)));
        }
    }
};
} // namespace

//---------------------------------------------------------------------------
// scalar integer ops (u8 [0,200] value range) — native / clamped / checked /
// num. Operand pairs are chosen so no overflow/throw ever fires.
//---------------------------------------------------------------------------
static void bench_scalar_u8() {
    static const scalar_inputs in{0, 90, 0, 90}; // sum ≤ 180, in range
    std::size_t                i = 0;

    auto bench = group("construct (u8 [0,200])");
    bench.run("native uint8", [&] {
        ++i;
        auto v = static_cast<std::uint8_t>(in.a[i & kMask]);
        do_not_optimize(v);
    });
    bench.run("native clamped", [&] {
        ++i;
        auto v = static_cast<std::uint8_t>(std::clamp(in.a[i & kMask], 0, 200));
        do_not_optimize(v);
    });
    bench.run("checked (exceptions)", [&] {
        ++i;
        checked_u8 v(in.a[i & kMask]);
        do_not_optimize(v.value);
    });
    bench.run("num<unsafe>", [&] {
        ++i;
        u200 v(in.a[i & kMask]);
        do_not_optimize(v.raw());
    });

    auto add = group("add (u8 [0,200])");
    add.run("native uint8", [&] {
        ++i;
        auto c = static_cast<std::uint8_t>(in.a[i & kMask] + in.b[i & kMask]);
        do_not_optimize(c);
    });
    add.run("native clamped", [&] {
        ++i;
        auto c = static_cast<std::uint8_t>(std::clamp(in.a[i & kMask] + in.b[i & kMask], 0, 200));
        do_not_optimize(c);
    });
    add.run("checked (exceptions)", [&] {
        ++i;
        checked_u8 a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize((a + b).value);
    });
    add.run("num<unsafe>", [&] {
        ++i;
        u200 a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize((a + b).raw());
    });

    static const scalar_inputs sub_in{100, 190, 0, 90}; // difference in [10, 190]
    auto                       sub = group("sub (u8 [0,200])");
    sub.run("native uint8", [&] {
        ++i;
        auto c = static_cast<std::uint8_t>(sub_in.a[i & kMask] - sub_in.b[i & kMask]);
        do_not_optimize(c);
    });
    sub.run("num<unsafe>", [&] {
        ++i;
        u200 a(sub_in.a[i & kMask]), b(sub_in.b[i & kMask]);
        do_not_optimize((a - b).raw());
    });

    static const scalar_inputs min{1, 14, 1, 14}; // product ≤ 196
    auto                       mul = group("mul (u8 [0,200])");
    mul.run("native uint8", [&] {
        ++i;
        auto c = static_cast<std::uint8_t>(min.a[i & kMask] * min.b[i & kMask]);
        do_not_optimize(c);
    });
    mul.run("checked (exceptions)", [&] {
        ++i;
        checked_u8 a(min.a[i & kMask]), b(min.b[i & kMask]);
        do_not_optimize((a * b).value);
    });
    mul.run("num<unsafe>", [&] {
        ++i;
        u200 a(min.a[i & kMask]), b(min.b[i & kMask]);
        do_not_optimize((a * b).raw());
    });
    mul.run("num mul<u200>", [&] {
        ++i;
        u200 a(min.a[i & kMask]), b(min.b[i & kMask]);
        do_not_optimize(q::mul<u200>(a, b).raw());
    });

    static const scalar_inputs din{20, 200, 1, 9};
    auto                       dv = group("div (u8 [0,200])");
    dv.run("native uint8", [&] {
        ++i;
        auto c = static_cast<std::uint8_t>(din.a[i & kMask] / din.b[i & kMask]);
        do_not_optimize(c);
    });
    dv.run("num a / b (rational result)", [&] {
        ++i;
        u200 a(din.a[i & kMask]), b(din.b[i & kMask]);
        do_not_optimize((a / b)->raw());
    });
    dv.run("num div(a, b, round_toward_zero)", [&] {
        ++i;
        u200 a(din.a[i & kMask]), b(din.b[i & kMask]);
        do_not_optimize(div(a, b, round_toward_zero)->raw());
    });
    using q16 = id<"[0..200] 1/16 round_half_away">;
    dv.run("num div<1/16> (divisor excludes 0)", [&] {
        ++i;
        u200                   a(din.a[i & kMask]);
        id<"[1..9] unsafe"> b(din.b[i & kMask]);
        do_not_optimize(div<q16>(a, b).raw());
    });
    dv.run("num div<1/16> (expected)", [&] {
        ++i;
        u200 a(din.a[i & kMask]), b(din.b[i & kMask]);
        do_not_optimize(div<q16>(a, b)->raw());
    });

    // divisor grid [1,9] excludes zero -> `%` returns a plain num; a [0,200]
    // divisor keeps the zero check and the expected vocabulary.
    using d9 = id<"[1..9] unsafe">;
    auto md  = group("mod (u8 [20,200] % [1,9])");
    md.run("native %", [&] {
        ++i;
        auto c = static_cast<std::uint8_t>(din.a[i & kMask] % din.b[i & kMask]);
        do_not_optimize(c);
    });
    md.run("num % (divisor excludes 0)", [&] {
        ++i;
        u200 a(din.a[i & kMask]);
        d9   b(din.b[i & kMask]);
        do_not_optimize((a % b).raw());
    });
    md.run("num mod(a, b, round_toward_zero) (zero-checked)", [&] {
        ++i;
        u200 a(din.a[i & kMask]), b(din.b[i & kMask]);
        do_not_optimize(mod(a, b, round_toward_zero)->raw());
    });
}

//---------------------------------------------------------------------------
// compound ops — ++/-- and /= (Tier-1 optimization targets).
//---------------------------------------------------------------------------
static void bench_compound() {
    // A counter in a register, 1000 steps per run from a pool start: a
    // static counter measured how its stores forward through memory, which
    // depended on how GCC laid out each lambda, not on ++.
    static const scalar_inputs cin{0, 199'999, 0, 0};
    std::size_t                ci  = 0;
    auto                       inc = group("increment 1000 (u32 [0,200000], per step)", 300);
    inc.batch(1000);
    inc.run("native ++", [&] {
        auto v = static_cast<std::uint32_t>(cin.a[++ci & kMask]);
        for (int k = 0; k < 1000; ++k) {
            ++v;
            if (v > 199'999)
                v = 0;
        }
        do_not_optimize(v);
    });
    inc.run("num ++", [&] {
        u200k v{cin.a[++ci & kMask]};
        for (int k = 0; k < 1000; ++k) {
            ++v;
            if (v.raw() > 199'999)
                v = 0;
        }
        do_not_optimize(v.raw());
    });

    static const scalar_inputs sub_in{100, 190, 0, 90}; // difference in [10, 190]
    std::size_t                i = 0;

    auto sba = group("compound -= (u8 [0,200])");
    sba.run("native -=", [&] {
        ++i;
        auto a = static_cast<std::uint8_t>(sub_in.a[i & kMask]);
        a      = static_cast<std::uint8_t>(a - static_cast<std::uint8_t>(sub_in.b[i & kMask]));
        do_not_optimize(a);
    });
    sba.run("num -=", [&] {
        ++i;
        u200 a(sub_in.a[i & kMask]);
        a -= u200(sub_in.b[i & kMask]);
        do_not_optimize(a.raw());
    });

    // Q8.8 is index-backed: negating the rhs shifts its Lower, so `-= (+= -rhs)`
    // cannot ride the raw-level += fast path — the row this table pins.
    using fp88 = id<key{grid{{0, 255}, 1.0 / 256}, unsafe}>;
    auto sbq   = group("compound -= (Q8.8)");
    sbq.run("native int32 -=", [&] {
        ++i;
        std::int32_t a = sub_in.a[i & kMask] << 8;
        a -= sub_in.b[i & kMask] << 8;
        do_not_optimize(a);
    });
    sbq.run("num -=", [&] {
        ++i;
        fp88 a(sub_in.a[i & kMask]);
        a -= fp88(sub_in.b[i & kMask]);
        do_not_optimize(a.raw());
    });

    static const scalar_inputs min_in{1, 14, 1, 14}; // product ≤ 196
    auto                       mla = group("compound *= (u8 [0,200])");
    mla.run("native *=", [&] {
        ++i;
        auto a = static_cast<std::uint8_t>(min_in.a[i & kMask]);
        a      = static_cast<std::uint8_t>(a * static_cast<std::uint8_t>(min_in.b[i & kMask]));
        do_not_optimize(a);
    });
    mla.run("num *=", [&] {
        ++i;
        u200 a(min_in.a[i & kMask]);
        a *= u200(min_in.b[i & kMask]);
        do_not_optimize(a.raw());
    });

    static const scalar_inputs din{20, 200, 2, 9};
    auto                       dva = group("compound /= (u8 [0,200])");
    dva.run("native /=", [&] {
        ++i;
        auto a = static_cast<std::uint8_t>(din.a[i & kMask]);
        a      = static_cast<std::uint8_t>(a / static_cast<std::uint8_t>(din.b[i & kMask]));
        do_not_optimize(a);
    });
    dva.run("num /=", [&] {
        ++i;
        u200 a(din.a[i & kMask]);
        a /= u200(din.b[i & kMask]);
        do_not_optimize(a.raw());
    });
}

//---------------------------------------------------------------------------
// accumulation over 1000 elements (per-element rates via batch()).
//---------------------------------------------------------------------------
static void bench_accumulate() {
    constexpr std::size_t      SZ = 1000;
    std::vector<std::uint32_t> nv(SZ);
    std::vector<u200k>         bv(SZ);
    std::vector<u200k_checked> bvc(SZ);
    for (std::size_t i = 0; i < SZ; ++i) {
        nv[i]  = static_cast<std::uint32_t>(i % 5);
        bv[i]  = static_cast<int>(i % 5);
        bvc[i] = input<u200k_checked>(static_cast<int>(i % 5));
    }

    auto bench = group("accumulate 1000 (u32 [0,200000], per element)", 300);
    bench.batch(SZ);
    bench.run("native loop", [&] {
        std::uint32_t sum = 0;
        for (auto v : nv)
            sum += v;
        do_not_optimize(sum);
    });
    bench.run("num<unsafe> loop", [&] {
        u200k sum{0};
        for (auto v : bv)
            sum += v;
        do_not_optimize(sum.raw());
    });
    bench.run("num<checked> loop", [&] {
        u200k_checked sum{0};
        for (auto v : bvc)
            sum.on_error(g_checked_ec) += v; // a checked += names its channel
        do_not_optimize(sum.raw());
    });
    bench.run("q::sum<checked> (bulk check)", [&] { do_not_optimize(q::sum<u200k_checked>(bvc)->raw()); });
    bench.run("std::accumulate native",
              [&] { do_not_optimize(std::accumulate(nv.begin(), nv.end(), std::uint32_t{0})); });
    bench.run("std::accumulate num",
              [&] { do_not_optimize(std::accumulate(bv.begin(), bv.end(), u200k{0}, std::plus<>{}).raw()); });
}

//---------------------------------------------------------------------------
// an element-wise checked store over 1000 elements, c[i] = a[i] + b[i] onto
// [0, 200]: into an error& (the first error kept, a branch per element) and
// into an error_set (a select and an or, which vectorize).
//---------------------------------------------------------------------------
static void bench_checked_map() {
    constexpr std::size_t     SZ = 1000;
    using u200_checked           = id<"[0..200]">;
    std::vector<std::uint8_t> na(SZ), nb(SZ), nc(SZ);
    std::vector<u200_checked> a(SZ), b(SZ), c(SZ);
    for (std::size_t i = 0; i < SZ; ++i) {
        na[i] = static_cast<std::uint8_t>(i % 90);
        nb[i] = static_cast<std::uint8_t>((i * 7) % 90);
        a[i]  = input<u200_checked>(static_cast<int>(na[i]));
        b[i]  = input<u200_checked>(static_cast<int>(nb[i]));
    }

    auto bench = group("checked map 1000 (u8 [0,200], c = a + b, per element)", 300);
    bench.batch(SZ);
    bench.run("native clamped", [&] {
        // (Through pointers: a store to a uint8_t may alias the vectors' own pointers, which would keep it scalar.)
        const std::uint8_t* pa{na.data()};
        const std::uint8_t* pb{nb.data()};
        std::uint8_t*       pc{nc.data()};
        for (std::size_t i = 0; i < SZ; ++i)
            pc[i] = static_cast<std::uint8_t>(std::min(pa[i] + pb[i], 200));
        do_not_optimize(pc);
    });
    bench.run("num<checked> into an error&", [&] {
        for (std::size_t i = 0; i < SZ; ++i)
            c[i].on_error(g_checked_ec) = a[i] + b[i];
        do_not_optimize(c.data());
    });
    bench.run("num<checked> into an error_set", [&] {
        error_set errors;
        for (std::size_t i = 0; i < SZ; ++i)
            c[i].on_error(errors) = a[i] + b[i];
        do_not_optimize(c.data());
        do_not_optimize(errors);
    });
}

//---------------------------------------------------------------------------
// signed scalar / accumulate ([-100k, 100k]) — negative values throughout.
//---------------------------------------------------------------------------
static void bench_signed() {
    static const scalar_inputs in{-500, 500, -500, 500};
    std::size_t                i = 0;

    auto add = group("add (signed [-100k,100k])");
    add.run("native int", [&] {
        ++i;
        int c = in.a[i & kMask] + in.b[i & kMask];
        do_not_optimize(c);
    });
    add.run("num<unsafe>", [&] {
        ++i;
        s100k a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize((a + b).raw());
    });

    static const scalar_inputs min{-14, 14, -14, 14};
    auto                       mul = group("mul (signed [-100k,100k])");
    mul.run("native int", [&] {
        ++i;
        int c = min.a[i & kMask] * min.b[i & kMask];
        do_not_optimize(c);
    });
    mul.run("num<unsafe>", [&] {
        ++i;
        s100k a(min.a[i & kMask]), b(min.b[i & kMask]);
        do_not_optimize((a * b).raw());
    });

    auto sb = group("sub (signed [-100k,100k])");
    sb.run("native int", [&] {
        ++i;
        int c = in.a[i & kMask] - in.b[i & kMask];
        do_not_optimize(c);
    });
    sb.run("num<unsafe>", [&] {
        ++i;
        s100k a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize((a - b).raw());
    });

    auto ng = group("negate (signed [-100k,100k])");
    ng.run("native int", [&] {
        ++i;
        int c = -in.a[i & kMask];
        do_not_optimize(c);
    });
    ng.run("num unary -", [&] {
        ++i;
        s100k a(in.a[i & kMask]);
        do_not_optimize((-a).raw());
    });

    // mixed integer-grid + quarter-notch-grid add (Tier-3 fast path): the
    // native pairing is the same math on a hand-scaled 1/4 fixed-point lattice.
    using whole    = id<"[0..100] unsafe">;
    using quarters = id<"[0..1] 1/4 unsafe">;
    auto mixed     = group("add (mixed integer + 1/4-notch grids)");
    mixed.run("native int<<2 + q2", [&] {
        ++i;
        std::int32_t a = in.a[i & kMask] << 2, b = static_cast<std::int32_t>(i & 3);
        do_not_optimize(a + b);
    });
    mixed.run("num", [&] {
        ++i;
        whole    a(in.a[i & kMask]);
        quarters b = quarters::from_raw(static_cast<quarters::raw_type>(i & 3), unsafe);
        do_not_optimize((a + b).raw());
    });

    constexpr std::size_t SZ = 1000;
    std::vector<int>      iv(SZ);
    std::vector<s100k>    bv(SZ);
    for (std::size_t j = 0; j < SZ; ++j) {
        int val = static_cast<int>(j % 11) - 5;
        iv[j]   = val;
        bv[j]   = val;
    }
    auto acc = group("accumulate 1000 (signed, per element)", 300);
    acc.batch(SZ);
    acc.run("native loop", [&] {
        int sum = 0;
        for (auto v : iv)
            sum += v;
        do_not_optimize(sum);
    });
    acc.run("num<unsafe> loop", [&] {
        s100k sum{0};
        for (auto v : bv)
            sum += v;
        do_not_optimize(sum.raw());
    });
}

//---------------------------------------------------------------------------
// fixed point — Q8.8, signed Q1.14, Q16.16, and the checked Q8.8 variant.
//---------------------------------------------------------------------------
static void bench_fixed_point() {
    using fp   = id<key{grid{{0, 255}, 1.0 / 256}, unsafe}>;
    using fp_c = id<key{grid{{0, 255}, 1.0 / 256}, checked}>;
    static const scalar_inputs in{0, 90, 0, 90};
    std::size_t                i = 0;

    auto ctor = group("Q8.8 construct");
    ctor.run("native int<<8", [&] {
        ++i;
        std::int32_t v = in.a[i & kMask] << 8;
        do_not_optimize(v);
    });
    ctor.run("num<unsafe>", [&] {
        ++i;
        fp v(in.a[i & kMask]);
        do_not_optimize(v.raw());
    });
    ctor.run("num<checked>", [&] {
        ++i;
        const auto v = input<fp_c>(in.a[i & kMask]);
        do_not_optimize(v.raw());
    });

    auto add = group("Q8.8 add");
    add.run("native", [&] {
        ++i;
        std::int32_t a = in.a[i & kMask] << 8, b = in.b[i & kMask] << 8;
        do_not_optimize(a + b);
    });
    add.run("num<unsafe>", [&] {
        ++i;
        fp a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize((a + b).raw());
    });
    add.run("num<checked>", [&] {
        ++i;
        const auto a = input<fp_c>(in.a[i & kMask]), b = input<fp_c>(in.b[i & kMask]);
        do_not_optimize((a + b).raw());
    });

    static const scalar_inputs sub_in{100, 190, 0, 90};
    auto                       subq = group("Q8.8 sub");
    subq.run("native", [&] {
        ++i;
        std::int32_t a = sub_in.a[i & kMask] << 8, b = sub_in.b[i & kMask] << 8;
        do_not_optimize(a - b);
    });
    subq.run("num<unsafe>", [&] {
        ++i;
        fp a(sub_in.a[i & kMask]), b(sub_in.b[i & kMask]);
        do_not_optimize((a - b).raw());
    });

    static const scalar_inputs min{1, 15, 1, 15};
    auto                       mul = group("Q8.8 mul");
    mul.run("native (a*b)>>8", [&] {
        ++i;
        std::int32_t a = min.a[i & kMask] << 8, b = min.b[i & kMask] << 8;
        do_not_optimize((a * b) >> 8);
    });
    mul.run("num<unsafe>", [&] {
        ++i;
        fp a(min.a[i & kMask]), b(min.b[i & kMask]);
        do_not_optimize((a * b).raw());
    });
    mul.run("num mul<Q8.8>(a, b, round_half_away)", [&] {
        ++i;
        fp a(min.a[i & kMask]), b(min.b[i & kMask]);
        do_not_optimize(q::mul<id<key{grid{{0, 255}, 1.0 / 256}, round_half_away}>>(a, b)->raw());
    });

    static const scalar_inputs din{16, 200, 1, 8};
    auto                       dv = group("Q8.8 div (toward zero)");
    dv.run("native (a<<8)/b", [&] {
        ++i;
        std::int32_t a = din.a[i & kMask] << 8, b = din.b[i & kMask] << 8;
        do_not_optimize((a << 8) / b);
    });
    dv.run("num div(a, b, round_toward_zero)", [&] {
        ++i;
        fp a(din.a[i & kMask]), b(din.b[i & kMask]);
        do_not_optimize(div(a, b, round_toward_zero)->raw());
    });

    constexpr std::size_t     SZ = 1000;
    std::vector<std::int32_t> nv(SZ);
    std::vector<fp>           bv(SZ);
    for (std::size_t j = 0; j < SZ; ++j) {
        int val = static_cast<int>(j % 5);
        nv[j]   = val << 8;
        bv[j]   = val;
    }
    auto acc = group("Q8.8 accumulate 1000 (per element)", 300);
    acc.batch(SZ);
    acc.run("native loop", [&] {
        std::int32_t sum = 0;
        for (auto v : nv)
            sum += v;
        do_not_optimize(sum);
    });
    acc.run("num<unsafe> loop", [&] {
        fp sum{0};
        for (auto v : bv)
            sum += v;
        do_not_optimize(sum.raw());
    });

    // signed Q1.14 audio grid
    using q14 = id<"[-1..1] 1/16384 unsafe">;
    static_assert(sizeof(q14) == 2);
    auto q14g = group("Q1.14 signed add");
    q14g.run("native int", [&] {
        ++i;
        std::int32_t a = 5000, b = -3000 + static_cast<int>(i & 63);
        do_not_optimize(a + b);
    });
    q14g.run("num (raw-level)", [&] {
        auto a = q14::from_raw(5000, unsafe);
        ++i;
        auto b = q14::from_raw(static_cast<std::int16_t>(-3000 + static_cast<int>(i & 63)), unsafe);
        do_not_optimize((a + b).raw());
    });

    // Q16.16
    using q16 = id<"[0..65535] 1/65536 unsafe">;
    static_assert(sizeof(q16) == 4);
    auto q16g = group("Q16.16 add");
    q16g.run("native int64", [&] {
        ++i;
        std::int64_t a = static_cast<std::int64_t>(in.a[i & kMask]) << 16;
        std::int64_t b = static_cast<std::int64_t>(in.b[i & kMask]) << 16;
        do_not_optimize(a + b);
    });
    q16g.run("num<unsafe>", [&] {
        ++i;
        q16 a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize((a + b).raw());
    });
}

//---------------------------------------------------------------------------
// stores & conversions — double/fraction sources, rounding, cross-grid,
// casts, comparison (Tier-2 measurement lives here).
//---------------------------------------------------------------------------
static void bench_store_convert() {
    std::size_t i = 0;

    using celsius_trunc = id<"[-40..60] 0.5 round_toward_zero">;
    using celsius_round = id<"[-40..60] 0.5 round_half_away">;
    auto assign         = group("assign from double ([-40,60] step 0.5)");
    assign.run("truncate (round_toward_zero)", [&] {
        ++i;
        double     val = -40.0 + static_cast<double>(i % 200) * 0.5 + 0.3;
        const auto c   = input<celsius_trunc>(val);
        do_not_optimize(c.raw());
    });
    assign.run("round_half_away", [&] {
        ++i;
        double     val = -40.0 + static_cast<double>(i % 200) * 0.5 + 0.3;
        const auto c   = input<celsius_round>(val);
        do_not_optimize(c.raw());
    });

    using fp   = id<key{grid{{0, 255}, 1.0 / 256}, round_half_away}>;
    auto store = group("Q8.8 store");
    store.run("from fraction (rational)", [&] {
        ++i;
        rational   q{static_cast<std::int64_t>(i & 0xFFF), 256};
        const auto v = input<fp>(q);
        do_not_optimize(v.raw());
    });
    store.run("from double", [&] {
        ++i;
        double     d = static_cast<double>(i & 0xFFF) / 256.0;
        const auto v = input<fp>(d);
        do_not_optimize(v.raw());
    });

    // cross-grid assignment
    using narrow   = id<"[0..100] unsafe">;
    using tenths   = id<"[0..100] 1/10 unsafe">;
    using quarters = id<"[0..100] 1/4 round_half_away">;
    auto cga       = group("cross-grid assign");
    cga.run("same-grid copy", [&] {
        ++i;
        s9k a(static_cast<int>(i % 9000) - 500);
        s9k b = a;
        do_not_optimize(b.raw());
    });
    cga.run("integer mapping ([0,100] -> [-500,9000])", [&] {
        ++i;
        narrow a(static_cast<int>(i % 101));
        s9k    b = a;
        do_not_optimize(b.raw());
    });
    // The sources are built beforehand: constructing each from a rational
    // cost more than the rounding measured.
    std::vector<tenths> tv(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j)
        tv[j] = rational{static_cast<std::int64_t>((j * 7) % 1000), 10};
    cga.run("non-integer round_toward_zero (1/10 -> 1/4 grid)", [&] {
        ++i;
        quarters b = tv[i & kMask].with(round_toward_zero);
        do_not_optimize(b.raw());
    });

    // comparison
    using q14a = id<"[-8..8] 1/16384 unsafe">;
    using q14b = id<"[-4..12] 1/16384 unsafe">;
    std::vector<std::int16_t> ni(kMask + 1);
    std::vector<s9k>          bi(kMask + 1);
    std::vector<q14a>         ia(kMask + 1);
    std::vector<q14b>         ib(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j) {
        auto v = static_cast<std::int16_t>((j * 7 + 13) % 9501 - 500);
        ni[j]  = v;
        bi[j]  = static_cast<int>(v);
        ia[j]  = rational{static_cast<std::int64_t>(j % 200) - 100, 16};
        ib[j]  = rational{static_cast<std::int64_t>((j * 3) % 200) - 60, 16};
    }
    auto cmp = group("comparison <");
    cmp.run("native int16", [&] {
        ++i;
        bool r = ni[i & kMask] < ni[(i + 7) & kMask];
        do_not_optimize(r);
    });
    cmp.run("num same grid", [&] {
        ++i;
        bool r = bi[i & kMask] < bi[(i + 7) & kMask];
        do_not_optimize(r);
    });
    cmp.run("num index raw, same notch, cross interval", [&] {
        ++i;
        bool r = ia[i & kMask] < ib[i & kMask];
        do_not_optimize(r);
    });

    // equality — same-grid raw compare, plus the num-vs-raw-scalar overloads
    // (value-raw compares in int64; index-raw Q8.8 goes through rational).
    using fp_u = id<key{grid{{0, 255}, 1.0 / 256}, unsafe}>;
    std::vector<fp_u> qv(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j)
        qv[j] = static_cast<int>(j % 250);
    auto eq = group("comparison ==");
    eq.run("native int16", [&] {
        ++i;
        bool r = ni[i & kMask] == ni[(i + 7) & kMask];
        do_not_optimize(r);
    });
    eq.run("num same grid", [&] {
        ++i;
        bool r = bi[i & kMask] == bi[(i + 7) & kMask];
        do_not_optimize(r);
    });
    eq.run("num == int scalar (value raw)", [&] {
        ++i;
        bool r = bi[i & kMask] == 42;
        do_not_optimize(r);
    });
    eq.run("num Q8.8 == int scalar (index raw)", [&] {
        ++i;
        bool r = qv[i & kMask] == 42;
        do_not_optimize(r);
    });

    // casts
    auto casts = group("casts (s9k value into u200)");
    casts.run("native clamp", [&] {
        ++i;
        int  v = static_cast<int>(i % 9000) - 500;
        auto c = static_cast<std::uint8_t>(std::clamp(v, 0, 200));
        do_not_optimize(c);
    });
    casts.run("the clamp constructor", [&] {
        ++i;
        s9k v(static_cast<int>(i % 9000) - 500);
        do_not_optimize(u200{v, clamp}.raw());
    });
    casts.run("checked construction (in range)", [&] {
        ++i;
        using u200c = id<"[0..200]">;
        s9k v(static_cast<int>(i % 200));
        do_not_optimize(input<u200c>(v).raw());
    });

    auto wrp = group("the wrap constructor (s9k value into u200)");
    wrp.run("native euclidean mod", [&] {
        ++i;
        int  v = static_cast<int>(i % 9000) - 500;
        auto c = static_cast<std::uint8_t>((v % 201 + 201) % 201);
        do_not_optimize(c);
    });
    wrp.run("the wrap constructor", [&] {
        ++i;
        s9k v(static_cast<int>(i % 9000) - 500);
        do_not_optimize(u200{v, wrap}.raw());
    });

    // conversions OUT of num — the API-boundary direction (stores are above).
    using dyadic_real = id<"[-8..8] 1/16384 round_half_away">;
    std::vector<dyadic_real> rv(kMask + 1);
    std::vector<u200>        uv(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j) {
        rv[j] = input<dyadic_real>(rational{static_cast<std::int64_t>(j * 16) - 8192, 16384});
        uv[j] = static_cast<int>(j % 201);
    }
    auto conv = group("convert out (num -> scalar)");
    conv.run("native int passthrough", [&] {
        ++i;
        int v = ni[i & kMask];
        do_not_optimize(v);
    });
    conv.run("as<int64_t> (integer grid)", [&] {
        ++i;
        do_not_optimize(bi[i & kMask].to<std::int64_t>());
    });
    conv.run("to<uint8_t> (expected)", [&] {
        ++i;
        do_not_optimize(uv[i & kMask].to<std::uint8_t>());
    });
    conv.run("static_cast<double> (dyadic index)", [&] {
        ++i;
        do_not_optimize(to<double>(rv[i & kMask]));
    });
    conv.run("numerator() (Q8.8)", [&] {
        ++i;
        do_not_optimize(qv[i & kMask].numerator());
    });

    // dot
    static const scalar_inputs din{-90, 90, -90, 90};
    auto                       dg = group("dot (2D, signed)");
    dg.run("native int", [&] {
        ++i;
        int ax = din.a[i & kMask], ay = din.b[i & kMask];
        int bx = din.b[(i + 3) & kMask], by = din.a[(i + 5) & kMask];
        do_not_optimize(ax * bx + ay * by);
    });
    dg.run("q::dot", [&] {
        using c100 = id<"[-100..100] unsafe">;
        ++i;
        c100 ax(din.a[i & kMask]), ay(din.b[i & kMask]);
        c100 bx(din.b[(i + 3) & kMask]), by(din.a[(i + 5) & kMask]);
        do_not_optimize((ax * bx + ay * by).raw());
    });
}

//---------------------------------------------------------------------------
// boundaries: where a number enters or leaves, with a check or a rounding.
// Each native row does the same work by hand.
//---------------------------------------------------------------------------
static void bench_boundaries() {
    static const scalar_inputs in{0, 200, 0, 59};
    std::size_t                i = 0;

    using u200 = id<"[0..200]">;
    auto tm    = group("try_make (int into [0,200])");
    tm.run("native range check", [&] {
        ++i;
        const int n = in.a[i & kMask];
        do_not_optimize(n < 0 || n > 200 ? -1 : n);
    });
    tm.run("num try_make", [&] {
        ++i;
        do_not_optimize(u200::try_make(in.a[i & kMask]));
    });

    // Seconds into whole minutes: an integer onto a notch of 60.
    using minutes_in_s = id<"[0..36000] 60 round_floor">;
    auto coarse        = group("store onto a notch of 60 (floor)");
    coarse.run("native n / 60", [&] {
        ++i;
        const int n = in.a[i & kMask] * 60 + in.b[i & kMask];
        do_not_optimize(n < 0 || n > 36000 ? -1 : n / 60);
    });
    coarse.run("num try_make", [&] {
        ++i;
        do_not_optimize(minutes_in_s::try_make(in.a[i & kMask] * 60 + in.b[i & kMask]));
    });

    using q88 = id<"[0..255] 1/256">;
    std::vector<q88>           qv(kMask + 1);
    std::vector<std::uint16_t> nq(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j) {
        nq[j] = static_cast<std::uint16_t>((j * 37) % 65000);
        qv[j] = q88::from_raw(nq[j], unsafe);
    }
    auto out = group("convert out with rounding (Q8.8 -> int, half away)");
    out.run("native (r + 128) >> 8", [&] {
        ++i;
        do_not_optimize((nq[i & kMask] + 128) >> 8);
    });
    out.run("num to<int>(round_half_away)", [&] {
        ++i;
        do_not_optimize(qv[i & kMask].to<int>(round_half_away));
    });

    using s100k = id<"[-100000..100000]">;
    std::vector<s100k> sv(kMask + 1);
    std::vector<int>   ns(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j) {
        ns[j] = static_cast<int>(j % 256);
        sv[j] = s100k::from_raw(static_cast<raw_t<s100k>>(ns[j]), unsafe);
    }
    auto narrow = group("convert out with a check ([-100k,100k] -> uint8_t)");
    narrow.run("native range check", [&] {
        ++i;
        const int n = ns[i & kMask];
        do_not_optimize(n < 0 || n > 255 ? -1 : n);
    });
    narrow.run("num to<uint8_t> (expected)", [&] {
        ++i;
        do_not_optimize(sv[i & kMask].to<std::uint8_t>());
    });

    // A phase accumulator: the sum of two values is at most one period past.
    using deg = id<"[0..359] wrap">;
    static const scalar_inputs din{0, 359, 0, 359};
    auto                       wr = group("wrap += (degrees [0,359])");
    wr.run("native conditional subtract", [&] {
        ++i;
        int s = din.a[i & kMask] + din.b[i & kMask];
        do_not_optimize(s > 359 ? s - 360 : s);
    });
    wr.run("num +=", [&] {
        ++i;
        deg a{din.a[i & kMask], unsafe};
        a += deg{din.b[i & kMask], unsafe};
        do_not_optimize(a.raw());
    });
}

//---------------------------------------------------------------------------
// generic helpers — min/max (same + mixed grid), midpoint, lerp, cross,
// sums and products of several operands.
//---------------------------------------------------------------------------
static void bench_helpers() {
    static const scalar_inputs in{-90, 90, -90, 90};
    std::size_t                i = 0;
    using c100                   = id<"[-100..100] unsafe">;

    auto mn = group("min / max (same grid)");
    mn.run("native std::min", [&] {
        ++i;
        do_not_optimize(std::min(in.a[i & kMask], in.b[i & kMask]));
    });
    mn.run("q::min", [&] {
        ++i;
        c100 a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize(q::min(a, b).raw());
    });
    mn.run("q::max", [&] {
        ++i;
        c100 a(in.a[i & kMask]), b(in.b[i & kMask]);
        do_not_optimize(q::max(a, b).raw());
    });

    // mixed grids: both operands convert into the hull type ([0,100] 1/10 grid).
    using narrow = id<"[0..100] unsafe">;
    using tenths = id<"[0..100] 1/10 unsafe">;
    static const scalar_inputs pin{0, 100, 0, 100};
    std::vector<tenths>        tv(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j)
        tv[j] = rational{static_cast<std::int64_t>((j * 13 + 5) % 1001), 10};
    auto mm = group("min (mixed grids -> hull)");
    mm.run("native int on 1/10 lattice", [&] {
        ++i;
        int a = pin.a[i & kMask] * 10, b = static_cast<int>((i * 13 + 5) % 1001);
        do_not_optimize(std::min(a, b));
    });
    mm.run("q::min(narrow, tenths)", [&] {
        ++i;
        narrow a(pin.a[i & kMask]);
        do_not_optimize(q::min(a, tv[i & kMask]).raw());
    });

    static const scalar_inputs uin{0, 90, 0, 90};
    auto                       mp = group("midpoint (u8 [0,200])");
    mp.run("native (a+b)/2", [&] {
        ++i;
        do_not_optimize((uin.a[i & kMask] + uin.b[i & kMask]) / 2);
    });
    mp.run("q::midpoint", [&] {
        ++i;
        u200 a(uin.a[i & kMask]), b(uin.b[i & kMask]);
        do_not_optimize(q::midpoint(a, b).raw());
    });

    // lerp on Q8.8 endpoints with a [0,1] 1/256 parameter.
    using fp88 = id<key{grid{{0, 255}, 1.0 / 256}, unsafe}>;
    using t256 = id<"[0..1] 1/256 unsafe">;
    auto lp    = group("lerp (Q8.8, t in [0,1])");
    lp.run("native a + (((b-a)*t)>>8)", [&] {
        ++i;
        std::int32_t a = uin.a[i & kMask] << 8, b = uin.b[i & kMask] << 8;
        std::int32_t t = static_cast<std::int32_t>(i & 255);
        do_not_optimize(a + (((b - a) * t) >> 8));
    });
    lp.run("q::lerp", [&] {
        ++i;
        fp88 a(uin.a[i & kMask]), b(uin.b[i & kMask]);
        t256 t = t256::from_raw(static_cast<t256::raw_type>(i & 255), unsafe);
        do_not_optimize(q::lerp(a, b, t).raw());
    });

    auto cg = group("cross (2D, signed)");
    cg.run("native int", [&] {
        ++i;
        int ax = in.a[i & kMask], ay = in.b[i & kMask];
        int bx = in.b[(i + 3) & kMask], by = in.a[(i + 5) & kMask];
        do_not_optimize(ax * by - ay * bx);
    });
    cg.run("q::cross", [&] {
        ++i;
        c100 ax(in.a[i & kMask]), ay(in.b[i & kMask]);
        c100 bx(in.b[(i + 3) & kMask]), by(in.a[(i + 5) & kMask]);
        do_not_optimize((ax * by - ay * bx).raw());
    });

    auto aa = group("a + b + c + d");
    aa.run("native a+b+c+d", [&] {
        ++i;
        do_not_optimize(in.a[i & kMask] + in.b[i & kMask] + in.a[(i + 3) & kMask] + in.b[(i + 5) & kMask]);
    });
    aa.run("q a+b+c+d", [&] {
        ++i;
        c100 a(in.a[i & kMask]), b(in.b[i & kMask]);
        c100 c(in.a[(i + 3) & kMask]), d(in.b[(i + 5) & kMask]);
        do_not_optimize((a + b + c + d).raw());
    });

    using c15 = id<"[1..15] unsafe">;
    static const scalar_inputs min_in{1, 14, 1, 14};
    auto                       ma = group("a * b * c");
    ma.run("native a*b*c", [&] {
        ++i;
        do_not_optimize(min_in.a[i & kMask] * min_in.b[i & kMask] * min_in.a[(i + 3) & kMask]);
    });
    ma.run("q a*b*c", [&] {
        ++i;
        c15 a(min_in.a[i & kMask]), b(min_in.b[i & kMask]), c(min_in.a[(i + 3) & kMask]);
        do_not_optimize((a * b * c).raw());
    });
}

//---------------------------------------------------------------------------
// Dyadic-grid arithmetic on integer raws next to the same values in native
// double.
//---------------------------------------------------------------------------
static void bench_dyadic() {
    using dyadic_real = id<"[-8..8] 1/16384 round_half_away">;
    std::vector<dyadic_real> va(kMask + 1), vb(kMask + 1);
    std::vector<double>      da(kMask + 1), db(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j) {
        rational qa{static_cast<std::int64_t>((j * 16) & 0x3FFF) - 8192, 16384};
        rational qb{static_cast<std::int64_t>((j * 48 + 16) & 0x3FFF) - 8192, 16384};
        va[j] = input<dyadic_real>(qa);
        vb[j] = input<dyadic_real>(qb);
        da[j] = static_cast<double>(qa);
        db[j] = static_cast<double>(qb);
    }
    std::size_t i = 0;

    auto add = group("dyadic add (1/16384 grid)");
    add.run("native double", [&] {
        ++i;
        do_not_optimize(da[i & kMask] + db[i & kMask]);
    });
    add.run("num (index raw)", [&] {
        ++i;
        do_not_optimize((va[i & kMask] + vb[i & kMask]).raw());
    });

    auto mul = group("dyadic mul (1/16384 grid)");
    mul.run("native double", [&] {
        ++i;
        do_not_optimize(da[i & kMask] * db[i & kMask]);
    });
    mul.run("num (index raw)", [&] {
        ++i;
        do_not_optimize((va[i & kMask] * vb[i & kMask]).raw());
    });
}

//---------------------------------------------------------------------------
// rational computations — the exact path. Native baseline is a hand-rolled
// reduced int64 fraction (cross-multiply + gcd), i.e. the code a user would
// write for the same exactness guarantee.
//---------------------------------------------------------------------------
namespace {
struct fraction64 {
    std::int64_t num{0}, den{1};
};

fraction64 fraction_reduce(std::int64_t n, std::int64_t d) {
    if (d < 0) {
        n = -n;
        d = -d;
    }
    std::int64_t g = std::gcd(n < 0 ? -n : n, d);
    if (g == 0)
        g = 1;
    return {n / g, d / g};
}

fraction64 fraction_add(fraction64 a, fraction64 b) {
    return fraction_reduce(a.num * b.den + b.num * a.den, a.den * b.den);
}

fraction64 fraction_mul(fraction64 a, fraction64 b) { return fraction_reduce(a.num * b.num, a.den * b.den); }

fraction64 fraction_div(fraction64 a, fraction64 b) { return fraction_reduce(a.num * b.den, a.den * b.num); }
} // namespace

static void bench_rational() {
    using continuous = id<"[-8..8] <1024>">; // a rational raw
    using positive   = id<"[1/1024..8] <1024>">;
    std::vector<continuous> ea(kMask + 1), eb(kMask + 1);
    std::vector<positive>   ep(kMask + 1);
    std::vector<rational>   qa(kMask + 1), qb(kMask + 1);
    std::vector<fraction64> fa(kMask + 1), fb(kMask + 1), fp_(kMask + 1);
    std::vector<double>     da(kMask + 1), db(kMask + 1);
    std::vector<s9k>        ib(kMask + 1);
    for (std::size_t j = 0; j <= kMask; ++j) {
        std::int64_t ka = static_cast<std::int64_t>((j * 7 + 3) % 16384) - 8192;
        std::int64_t kb = static_cast<std::int64_t>((j * 13 + 5) % 16384) - 8192;
        std::int64_t kp = static_cast<std::int64_t>((j * 11 + 7) % 8191) + 1; // positive divisor
        ea[j]           = input<continuous>(rational{ka, 1024});
        eb[j]           = input<continuous>(rational{kb, 1024});
        ep[j]           = input<positive>(rational{kp, 1024});
        qa[j]           = rational{ka, 1024};
        qb[j]           = rational{kb, 1024};
        fa[j]           = fraction_reduce(ka, 1024);
        fb[j]           = fraction_reduce(kb, 1024);
        fp_[j]          = fraction_reduce(kp, 1024);
        da[j]           = static_cast<double>(qa[j]);
        db[j]           = static_cast<double>(qb[j]);
        ib[j]           = static_cast<int>(j % 200);
    }
    std::size_t             i      = 0;
    constexpr std::uint64_t kIters = 100'000;

    auto add = group("rational add (continuous grid)", kIters);
    add.run("native fraction", [&] {
        ++i;
        do_not_optimize(fraction_add(fa[i & kMask], fb[i & kMask]).num);
    });
    add.run("std double (reference)", [&] {
        ++i;
        do_not_optimize(da[i & kMask] + db[i & kMask]);
    });
    add.run("num (continuous)", [&] {
        ++i;
        do_not_optimize((ea[i & kMask] + eb[i & kMask]).raw().Num);
    });

    auto mul = group("rational mul (continuous grid)", kIters);
    mul.run("native fraction", [&] {
        ++i;
        do_not_optimize(fraction_mul(fa[i & kMask], fb[i & kMask]).num);
    });
    mul.run("num (continuous)", [&] {
        ++i;
        do_not_optimize((ea[i & kMask] * eb[i & kMask]).raw().Num);
    });

    auto dv = group("rational div (continuous grid)", kIters);
    dv.run("native fraction", [&] {
        ++i;
        do_not_optimize(fraction_div(fa[i & kMask], fp_[i & kMask]).num);
    });
    dv.run("num (continuous)", [&] {
        ++i;
        do_not_optimize((ea[i & kMask] / ep[i & kMask]).raw().Num);
    });

    auto cp = group("rational compare < (continuous grid)", kIters);
    cp.run("native fraction cross-multiply", [&] {
        ++i;
        fraction64 a = fa[i & kMask], b = fb[i & kMask];
        do_not_optimize(a.num * b.den < b.num * a.den);
    });
    cp.run("num (continuous)", [&] {
        ++i;
        do_not_optimize(ea[i & kMask] < eb[i & kMask]);
    });

    // rational-raw operand meets an integer-backed num: the residual rational
    // branch the Tier-3 integer gates deliberately exclude.
    auto mx = group("mixed continuous + integer-grid add", kIters);
    mx.run("native fraction + int", [&] {
        ++i;
        fraction64   a = fa[i & kMask];
        std::int64_t n = static_cast<std::int64_t>(ib[i & kMask].raw());
        do_not_optimize(fraction_add(a, fraction64{n, 1}).num);
    });
    mx.run("num continuous + num integer grid", [&] {
        ++i;
        do_not_optimize((ea[i & kMask] + ib[i & kMask]).raw().Num);
    });

    // rational directly — the primitive every slow path sits on (the library's
    // run-time 64-bit steps; a rational's operators are compile time only).
    auto ra = group("rational engine add", kIters);
    ra.run("native fraction", [&] {
        ++i;
        do_not_optimize(fraction_add(fa[i & kMask], fb[i & kMask]).num);
    });
    ra.run("rational", [&] {
        ++i;
        do_not_optimize(q::detail::try_add(qa[i & kMask], qb[i & kMask])->Num);
    });

    auto rm = group("rational engine mul", kIters);
    rm.run("native fraction", [&] {
        ++i;
        do_not_optimize(fraction_mul(fa[i & kMask], fb[i & kMask]).num);
    });
    rm.run("rational", [&] {
        ++i;
        do_not_optimize(q::detail::try_mul(qa[i & kMask], qb[i & kMask])->Num);
    });

    auto rc = group("rational engine compare <", kIters);
    rc.run("native fraction cross-multiply", [&] {
        ++i;
        fraction64 a = fa[i & kMask], b = fb[i & kMask];
        do_not_optimize(a.num * b.den < b.num * a.den);
    });
    rc.run("rational", [&] {
        ++i;
        do_not_optimize(qa[i & kMask] < qb[i & kMask]);
    });
}

//---------------------------------------------------------------------------
// num_range iteration — materialize every grid value into an array (a sum
// would let the compiler close-form the whole loop on both sides).
//---------------------------------------------------------------------------
static void bench_range() {
    using int_range  = num_range<id<"[0..999] unsafe">>;
    using frac_range = num_range<id<"[0..4] 1/256 unsafe">>; // 1025 slots

    std::vector<std::int16_t> out_n(1000);
    std::vector<std::int16_t> out_b(1000);
    auto                      rg = group("iterate num_range 1000 (per element)", 300);
    rg.batch(1000);
    rg.run("native counting loop", [&] {
        std::size_t k = 0;
        for (int v = 0; v <= 999; ++v)
            out_n[k++] = static_cast<std::int16_t>(v);
        do_not_optimize(out_n[0]);
    });
    rg.run("num_range integer grid", [&] {
        std::size_t k = 0;
        for (auto b : int_range{})
            out_b[k++] = static_cast<std::int16_t>(b.raw());
        do_not_optimize(out_b[0]);
    });

    std::vector<std::int16_t> qout_n(frac_range::slot_count);
    std::vector<std::int16_t> qout_b(frac_range::slot_count);
    auto                      rq = group("iterate num_range Q-grid 1/256 (per element)", 300);
    rq.batch(frac_range::slot_count);
    rq.run("native counting loop", [&] {
        std::size_t k = 0;
        for (int v = 0; v < static_cast<int>(frac_range::slot_count); ++v)
            qout_n[k++] = static_cast<std::int16_t>(v);
        do_not_optimize(qout_n[0]);
    });
    rq.run("num_range 1/256 grid", [&] {
        std::size_t k = 0;
        for (auto b : frac_range{})
            qout_b[k++] = static_cast<std::int16_t>(b.raw());
        do_not_optimize(qout_b[0]);
    });
}

//---------------------------------------------------------------------------
// cmath — num math engines vs std double, per function. Inputs pre-built.
//---------------------------------------------------------------------------
static void bench_cmath() {
    using algeb_t    = id<"[-8..8] 1/16384 round_half_away">;
    using sqrt_in_t  = id<"[0..4] 1/65536 round_half_away">;
    using exp2_in_t  = id<"[-4..4] 1/16384 round_half_away">;
    using log2_in_t  = id<"[0x1p-8..256] 1/16384 round_half_away">;
    using exp_in_t   = id<"[-10..10] 1/16384 round_half_away">;
    using log_in_t   = id<"[0x1p-8..256] 1/256 round_half_away">;
    using pow_in_t   = id<"[-9..9] 1/16384 round_half_away">;
    using angle_t    = id<"[-8..8] 1/16384 round_half_away">;
    using tan_in_t   = id<"[-0.75..0.75] 1/16384 round_half_away">;
    using atan2_in_t = id<"[-1..1] 1/16384 round_half_away">;
    using fmod_x_t   = id<"[-8..8] 1/16384 round_half_away">;
    using fmod_y_t   = id<"[0.25..4] 1/16384 round_half_away">;
    using pow_b_t    = id<"[1..16] 1/65536 round_half_away">;
    using pow_e_t    = id<"[-2..2] 1/16384 round_half_away">;

    constexpr std::size_t   M = 4096;
    std::vector<algeb_t>    v_alg, v_alg2;
    std::vector<sqrt_in_t>  v_sqrt;
    std::vector<exp2_in_t>  v_exp2;
    std::vector<log2_in_t>  v_log2;
    std::vector<exp_in_t>   v_exp;
    std::vector<log_in_t>   v_log;
    std::vector<pow_in_t>   v_pow;
    std::vector<angle_t>    v_ang;
    std::vector<tan_in_t>   v_tan;
    std::vector<atan2_in_t> v_aty, v_atx;
    std::vector<fmod_x_t>   v_fmx;
    std::vector<fmod_y_t>   v_fmy;
    std::vector<pow_b_t>    v_powb;
    std::vector<pow_e_t>    v_powe;
    std::vector<double>     d_qs, d_q, fp_log2, fp_log, fp_tan, d_aty, d_atx, d_fmy, d_powb, d_powe;
    for (std::size_t j = 0; j < M; ++j) {
        std::int64_t k  = static_cast<std::int64_t>((j * 16) & 0xFFFF);
        rational     q  = rational{k, 16384};
        rational     qs = rational{k - 32768, 16384};
        rational     rl2{(k % 65472) + 64, 16384}; // [1/256, 4): log2's grid starts at 1/256
        rational     rl{(k % 65535) + 1, 256};
        rational     rt{(k % 24576) - 12288, 16384};
        rational     ry{(k % 32768) - 16384, 16384};
        rational     rx{((k + 1) % 32768) - 16384, 16384};
        rational     rfy{(k % 60) + 4, 16}; // [0.25, 4): fmod_y_t's grid
        v_alg.push_back(input<algeb_t>(qs));
        v_alg2.push_back(input<algeb_t>(q));
        v_sqrt.push_back(input<sqrt_in_t>(q));
        v_exp2.push_back(input<exp2_in_t>(qs));
        v_log2.push_back(input<log2_in_t>(rl2));
        v_exp.push_back(input<exp_in_t>(qs));
        v_log.push_back(input<log_in_t>(rl));
        v_pow.push_back(input<pow_in_t>(qs));
        v_ang.push_back(input<angle_t>(qs));
        v_tan.push_back(input<tan_in_t>(rt));
        v_aty.push_back(input<atan2_in_t>(ry));
        v_atx.push_back(input<atan2_in_t>(rx));
        v_fmx.push_back(input<fmod_x_t>(qs));
        v_fmy.push_back(input<fmod_y_t>(rfy));
        rational rpb{65536 + (k % 65536), 65536}; // base in [1, 2)
        v_powb.push_back(input<pow_b_t>(rpb));
        v_powe.push_back(input<pow_e_t>(qs));
        d_powb.push_back(static_cast<double>(rpb));
        d_powe.push_back(static_cast<double>(qs));
        d_qs.push_back(static_cast<double>(qs));
        d_q.push_back(static_cast<double>(q));
        fp_log2.push_back(static_cast<double>(rl2));
        fp_log.push_back(static_cast<double>(rl));
        fp_tan.push_back(static_cast<double>(rt));
        d_aty.push_back(static_cast<double>(ry));
        d_atx.push_back(static_cast<double>(rx));
        d_fmy.push_back(static_cast<double>(rfy));
    }

    std::size_t           i = 0;
    constexpr std::size_t J = M - 1;

    // std double first (native baseline), num second.
#define LIBQ_CMATH_GROUP(title, std_expr, num_expr) \
    {                                               \
        auto bench = group(title, 50'000);          \
        bench.run("std double", [&] {               \
            ++i;                                    \
            do_not_optimize(std_expr);              \
        });                                         \
        bench.run("q::math num", [&] {              \
            ++i;                                    \
            do_not_optimize(num_expr);              \
        });                                         \
    }

    LIBQ_CMATH_GROUP("math: abs", std::abs(d_qs[i & J]), q::math::abs(v_alg[i & J]).raw())
    LIBQ_CMATH_GROUP("math: floor", std::floor(d_qs[i & J]), q::math::floor(v_alg[i & J]).raw())
    LIBQ_CMATH_GROUP("math: round", std::round(d_qs[i & J]), q::math::round(v_alg[i & J]).raw())
    LIBQ_CMATH_GROUP("math: sqrt", std::sqrt(d_q[i & J]), q::math::sqrt(v_sqrt[i & J]).raw())
    LIBQ_CMATH_GROUP("math: exp2", std::exp2(d_qs[i & J]), q::math::exp2(v_exp2[i & J]).raw())
    LIBQ_CMATH_GROUP("math: log2", std::log2(fp_log2[i & J]), q::math::log2(v_log2[i & J]).raw())
    LIBQ_CMATH_GROUP("math: exp", std::exp(d_qs[i & J]), q::math::exp(v_exp[i & J]).raw())
    LIBQ_CMATH_GROUP("math: log", std::log(fp_log[i & J]), q::math::log(v_log[i & J]).raw())
    LIBQ_CMATH_GROUP("math: pow10", std::pow(10.0, d_qs[i & J]), q::math::pow_base<10>(v_pow[i & J]).raw())
    LIBQ_CMATH_GROUP("math: sin", std::sin(d_qs[i & J]), q::math::sin(v_ang[i & J]).raw())
    LIBQ_CMATH_GROUP("math: cos", std::cos(d_qs[i & J]), q::math::cos(v_ang[i & J]).raw())
    LIBQ_CMATH_GROUP("math: tan", std::tan(fp_tan[i & J]), q::math::tan(v_tan[i & J]))
    LIBQ_CMATH_GROUP(
        "math: atan2", std::atan2(d_aty[i & J], d_atx[i & J]), q::math::atan2(v_aty[i & J], v_atx[i & J]).raw())
    LIBQ_CMATH_GROUP(
        "math: fmod", std::fmod(d_qs[i & J], d_fmy[i & J]), q::math::fmod(v_fmx[i & J], v_fmy[i & J]).raw())
    LIBQ_CMATH_GROUP("math: asin", std::asin(d_aty[i & J]), q::math::asin(v_aty[i & J]).raw())
    LIBQ_CMATH_GROUP("math: tanh", std::tanh(d_qs[i & J]), q::math::tanh(v_exp[i & J]).raw())
    LIBQ_CMATH_GROUP("math: cbrt", std::cbrt(d_qs[i & J]), q::math::cbrt(v_alg[i & J]).raw())
    LIBQ_CMATH_GROUP(
        "math: hypot", std::hypot(d_qs[i & J], d_q[i & J]), q::math::hypot(v_alg[i & J], v_alg2[i & J]).raw())
    LIBQ_CMATH_GROUP("math: ceil", std::ceil(d_qs[i & J]), q::math::ceil(v_alg[i & J]).raw())
    LIBQ_CMATH_GROUP("math: atan", std::atan(d_aty[i & J]), q::math::atan(v_aty[i & J]).raw())
    LIBQ_CMATH_GROUP("math: acos", std::acos(d_aty[i & J]), q::math::acos(v_aty[i & J]).raw())
    LIBQ_CMATH_GROUP("math: sinh", std::sinh(d_qs[i & J]), q::math::sinh(v_exp[i & J]).raw())
    LIBQ_CMATH_GROUP("math: log10", std::log10(fp_log[i & J]), q::math::log10(v_log[i & J]).raw())
    LIBQ_CMATH_GROUP(
        "math: pown<3>", d_qs[i & J] * d_qs[i & J] * d_qs[i & J], q::math::pown<3>(v_alg[i & J]).raw())
    LIBQ_CMATH_GROUP("math: pow (expected)",
                       std::pow(d_powb[i & J], d_powe[i & J]),
                       q::math::pow(v_powb[i & J], v_powe[i & J]).raw())
#undef LIBQ_CMATH_GROUP
}

//---------------------------------------------------------------------------
// exp of multivectors: a complex number (the even part of G(2,0)) against
// std::exp(std::complex<double>), and a rotor from a bivector of G(3,0)
// against sqrt + sin + cos + 3 multiplies in doubles. Every part correctly
// rounded onto a 2^-20 grid (the double tier) and a 2^-52 grid (the quick
// pass). log and sqrt of a complex number against <complex>, and of a
// quaternion against the closed forms in doubles.
//---------------------------------------------------------------------------
namespace q::units::ga { // (in q::units, where a unit's text finds them)
inline constexpr auto e1 = q::basis_vector<"e₁", q::geometric<+1>, {.ascii = "e1"}>;
inline constexpr auto e2 = q::basis_vector<"e₂", q::geometric<+1>, {.ascii = "e2"}>;
inline constexpr auto e3 = q::basis_vector<"e₃", q::geometric<+1>, {.ascii = "e3"}>;
inline constexpr auto i  = q::unit<"i", e1 * e2>;
inline constexpr auto j  = q::unit<"j", e3 * e1>;
inline constexpr auto k  = q::unit<"k", e2 * e3>;
} // namespace q::units::ga

static void bench_geoalg() {
    using q::multivector;
    using in_t  = id<"[-4..4] 1/16384 round_half_away">;
    using o20_t = id<"[-64..64] 1/1048576 round_half_away">;
    using o52_t = id<key{grid{{-64, 64}, per<(std::int64_t{1} << 52)>}, round_half_away}>;
    using cdom  = multivector<in_t, id<quantity_key<ga::i, in_t>>>;
    using c20   = multivector<o20_t, id<quantity_key<ga::i, o20_t>>>;
    using c52   = multivector<o52_t, id<quantity_key<ga::i, o52_t>>>;
    using bdom  = multivector<id<quantity_key<ga::i, in_t>>, id<quantity_key<ga::j, in_t>>, id<quantity_key<ga::k, in_t>>>;
    using r20   = multivector<o20_t, id<quantity_key<ga::i, o20_t>>, id<quantity_key<ga::j, o20_t>>, id<quantity_key<ga::k, o20_t>>>;
    using r52   = multivector<o52_t, id<quantity_key<ga::i, o52_t>>, id<quantity_key<ga::j, o52_t>>, id<quantity_key<ga::k, o52_t>>>;
    using qdom =
        multivector<in_t, id<quantity_key<ga::i, in_t>>, id<quantity_key<ga::j, in_t>>, id<quantity_key<ga::k, in_t>>>;
    struct rotor { // the native rotor: cos λ + (sin λ / λ)·(u i + v j + w k)
        double s, i, j, k;
    };
    constexpr std::size_t              M = 4096;
    std::vector<cdom>                  v_c;
    std::vector<bdom>                  v_b;
    std::vector<qdom>                  v_q;
    std::vector<std::complex<double>>  d_c;
    std::vector<std::array<double, 3>> d_b;
    std::vector<rotor>                 d_q;
    for (std::size_t n = 0; n < M; ++n) {
        const std::int64_t a = static_cast<std::int64_t>((n * 16) & 0xFFFF) - 32768;
        const std::int64_t b = static_cast<std::int64_t>((n * 40503) & 0xFFFF) - 32768;
        const std::int64_t c = static_cast<std::int64_t>((n * 25171) & 0xFFFF) - 32768;
        const rational     ra{a, 8192}, rb{b, 8192}, rc{c, 8192};
        v_c.push_back(cdom{input<in_t>(ra) + input<in_t>(rb) * ga::i});
        d_c.emplace_back(static_cast<double>(ra), static_cast<double>(rb));
        v_b.push_back(bdom{input<in_t>(ra) * ga::i + input<in_t>(rb) * ga::j + input<in_t>(rc) * ga::k});
        d_b.push_back({static_cast<double>(ra), static_cast<double>(rb), static_cast<double>(rc)});
        const rational rs{static_cast<std::int64_t>((n * 30011) & 0xFFFF) - 32768, 8192};
        v_q.push_back(qdom{input<in_t>(rs) + v_b.back()});
        d_q.push_back({static_cast<double>(rs), d_b.back()[0], d_b.back()[1], d_b.back()[2]});
    }
    const auto native_log = [](const rotor& x) {
        const double z = x.i * x.i + x.j * x.j + x.k * x.k, l = std::sqrt(z);
        const double f = l == 0 ? 0 : std::atan2(l, x.s) / l;
        return rotor{0.5 * std::log(x.s * x.s + z), f * x.i, f * x.j, f * x.k};
    };
    const auto native_sqrt = [](const rotor& x) {
        const double z = x.i * x.i + x.j * x.j + x.k * x.k;
        const double w = std::sqrt(0.5 * (std::sqrt(x.s * x.s + z) + std::fabs(x.s)));
        const double l = std::sqrt(z), f = x.s >= 0 ? 0.5 / w : w / l;
        return rotor{x.s >= 0 ? w : 0.5 * l / w, f * x.i, f * x.j, f * x.k};
    };
    const auto native_rotor = [](const std::array<double, 3>& y) {
        const double l = std::sqrt(y[0] * y[0] + y[1] * y[1] + y[2] * y[2]);
        const double s = l == 0 ? 1 : std::sin(l) / l;
        return rotor{std::cos(l), s * y[0], s * y[1], s * y[2]};
    };
    std::size_t           i = 0;
    constexpr std::size_t J = M - 1;
#define LIBQ_GA_GROUP(title, std_expr, num_expr) \
    {                                            \
        auto bench = group(title, 50'000);       \
        bench.run("std double", [&] {            \
            ++i;                                 \
            do_not_optimize(std_expr);           \
        });                                      \
        bench.run("q::math num", [&] {           \
            ++i;                                 \
            do_not_optimize(num_expr);           \
        });                                      \
    }
    LIBQ_GA_GROUP(
        "math: exp of a complex number (onto 2^-20)", std::exp(d_c[i & J]), (q::math::exp<c20>(v_c[i & J])))
    LIBQ_GA_GROUP(
        "math: exp of a complex number (onto 2^-52)", std::exp(d_c[i & J]), (q::math::exp<c52>(v_c[i & J])))
    LIBQ_GA_GROUP(
        "math: exp of a bivector, a rotor (onto 2^-20)", native_rotor(d_b[i & J]), (q::math::exp<r20>(v_b[i & J])))
    LIBQ_GA_GROUP(
        "math: exp of a bivector, a rotor (onto 2^-52)", native_rotor(d_b[i & J]), (q::math::exp<r52>(v_b[i & J])))
    LIBQ_GA_GROUP(
        "math: log of a complex number (onto 2^-52)", std::log(d_c[i & J]), (q::math::log<c52>(v_c[i & J])))
    LIBQ_GA_GROUP(
        "math: log of a quaternion (onto 2^-52)", native_log(d_q[i & J]), (q::math::log<r52>(v_q[i & J])))
    LIBQ_GA_GROUP(
        "math: sqrt of a complex number (onto 2^-52)", std::sqrt(d_c[i & J]), (q::math::sqrt<c52>(v_c[i & J])))
    LIBQ_GA_GROUP(
        "math: sqrt of a quaternion (onto 2^-52)", native_sqrt(d_q[i & J]), (q::math::sqrt<r52>(v_q[i & J])))
#undef LIBQ_GA_GROUP
}

// A rotor's turn of a vector, R x R̃, the same divided by R's norm (sandwich), and a quotient of complex numbers,
// against the same formulas in doubles. The results of num are exact: integers, and reduced fractions.
static void bench_versors() {
    using q::multivector;
    using turn_t = id<"[-1..1] 1/1024">;
    using vec_t  = id<"[-10..10] 1/64">;
    using int_t  = id<"[-10..10]">;
    using rotor =
        multivector<turn_t, id<quantity_key<ga::i, turn_t>>, id<quantity_key<ga::j, turn_t>>, id<quantity_key<ga::k, turn_t>>>;
    using vector = multivector<id<quantity_key<ga::e1, vec_t>>, id<quantity_key<ga::e2, vec_t>>, id<quantity_key<ga::e3, vec_t>>>;
    using complex = multivector<int_t, id<quantity_key<ga::i, int_t>>>;
    struct native_rotor {
        double s, i, j, k; // j is e₃e₁
    };
    constexpr std::size_t              M = 16384; // enough that the branch predictor cannot learn them
    std::vector<rotor>                 v_r;
    std::vector<vector>                v_x;
    std::vector<complex>               v_z;
    std::vector<native_rotor>          d_r;
    std::vector<std::array<double, 3>> d_x;
    std::vector<std::complex<double>>  d_z;
    std::mt19937_64                    g{1};
    const auto any = [&](std::int64_t most) { return static_cast<std::int64_t>(g() % static_cast<std::uint64_t>(2 * most + 1)) - most; };
    const auto turn = [&] { return input<turn_t>(rational{any(1024), 1024}); };
    const auto step = [&] { return input<vec_t>(rational{any(640), 64}); };
    const auto whole = [&] { return input<int_t>(rational{any(10), 1}); };
    const auto dbl = [](const auto& n) { return static_cast<double>(rational{n}); };
    for (std::size_t n = 0; n < M; ++n) {
        const turn_t s = turn(), a = turn(), b = turn(), c = turn();
        const vec_t  x = step(), y = step(), z = step();
        const int_t  u = whole(), v = whole();
        v_r.push_back(rotor{s + a * ga::i + b * ga::j + c * ga::k});
        v_x.push_back(vector{x * ga::e1 + y * ga::e2 + z * ga::e3});
        v_z.push_back(complex{u + v * ga::i});
        d_r.push_back({dbl(s), dbl(a), dbl(b), dbl(c)});
        d_x.push_back({dbl(x), dbl(y), dbl(z)});
        d_z.emplace_back(dbl(u), dbl(v));
    }
    const auto native_rotate = [](const native_rotor& r, const std::array<double, 3>& x) {
        const double ss = r.s * r.s, ii = r.i * r.i, jj = r.j * r.j, kk = r.k * r.k;
        const double si = r.s * r.i, sj = r.s * r.j, sk = r.s * r.k, ij = r.i * r.j, ik = r.i * r.k, jk = r.j * r.k;
        return std::array<double, 3>{(ss + kk - ii - jj) * x[0] + 2 * ((si + jk) * x[1] + (ik - sj) * x[2]),
                                     (ss + jj - ii - kk) * x[1] + 2 * ((jk - si) * x[0] + (sk + ij) * x[2]),
                                     (ss + ii - jj - kk) * x[2] + 2 * ((ik + sj) * x[0] + (ij - sk) * x[1])};
    };
    const auto native_sandwich = [&](const native_rotor& r, const std::array<double, 3>& x) {
        const auto   y = native_rotate(r, x);
        const double w = 1 / (r.s * r.s + r.i * r.i + r.j * r.j + r.k * r.k);
        return std::array<double, 3>{y[0] * w, y[1] * w, y[2] * w};
    };
    // The formulas agree: the largest difference, relative to the vectors' size.
    double off = 0;
    for (std::size_t n = 0; n < M; ++n) {
        const auto want = native_rotate(d_r[n], d_x[n]);
        const auto got  = q::rotate(v_r[n], v_x[n]).parts();
        off             = std::max({off,
                                    std::abs(want[0] - dbl(std::get<0>(got).numerical_value_in(ga::e1))),
                                    std::abs(want[1] - dbl(std::get<1>(got).numerical_value_in(ga::e2))),
                                    std::abs(want[2] - dbl(std::get<2>(got).numerical_value_in(ga::e3)))});
    }
    if (!(off < 1e-12))
        throw std::runtime_error{"bench: rotate differs from the formula in doubles"};
    std::size_t           i = 0;
    constexpr std::size_t J = M - 1;
#define LIBQ_VERSOR_GROUP(title, std_expr, num_expr) \
    {                                                \
        auto bench = group(title, 50'000);           \
        bench.run("double", [&] {                    \
            ++i;                                     \
            do_not_optimize(std_expr);               \
        });                                          \
        bench.run("num, exact", [&] {                \
            ++i;                                     \
            do_not_optimize(num_expr);               \
        });                                          \
    }
    LIBQ_VERSOR_GROUP("geometric algebra: rotate, a rotor on a vector", native_rotate(d_r[i & J], d_x[i & J]), q::rotate(v_r[i & J], v_x[i & J]))
    LIBQ_VERSOR_GROUP("geometric algebra: sandwich, a rotor on a vector", native_sandwich(d_r[i & J], d_x[i & J]), q::sandwich(v_r[i & J], v_x[i & J]))
    LIBQ_VERSOR_GROUP("geometric algebra: a quotient of complex numbers", d_z[i & J] / d_z[(i * 7) & J], v_z[i & J] / v_z[(i * 7) & J])
#undef LIBQ_VERSOR_GROUP
}

// A dynid beside the id of the same text: the same values in, equal results out. Its types are planned before.
static void bench_dynid() {
    using a_t    = id<"[-100..100] 1/8">;
    using b_t    = id<"[0..50] 1/10">;
    using to_t   = id<"[-1000..1000] 1/4 clamp|round_half_even">;
    using speed  = id<quantity_key<reference_of(si::kilo(si::metre) / si::hour), a_t>>;
    using metres = id<quantity_key<reference_of(si::metre / si::second), b_t>>;
    constexpr std::size_t M = 1024;
    std::vector<a_t>      v_a;
    std::vector<b_t>      v_b;
    std::vector<speed>    v_v;
    std::vector<metres>   v_w;
    std::vector<dynid>    d_a, d_b, d_v, d_w;
    std::vector<double>   x;
    std::mt19937_64       g{3};
    for (std::size_t n = 0; n < M; ++n) {
        v_a.push_back(input<a_t>(rational{static_cast<std::int64_t>(g() % 1601) - 800, 8}));
        v_b.push_back(input<b_t>(rational{static_cast<std::int64_t>(g() % 501), 10}));
        v_v.push_back(quantity_access::make<speed>(v_a.back()));
        v_w.push_back(quantity_access::make<metres>(v_b.back()));
        d_a.emplace_back(v_a.back());
        d_b.emplace_back(v_b.back());
        d_v.emplace_back(v_v.back());
        d_w.emplace_back(v_w.back());
        x.push_back(static_cast<double>(g() % 100000) / 64);
    }
    std::size_t i = 0;
    const auto  next = [&] { return i = (i + 1) % M; };
    const auto  pair = [&](const char* title, const auto& of_ids, const auto& of_dynids) {
        for (std::size_t n = 0; n < M; ++n)
            if (to_string(of_ids(n)) != to_string(*of_dynids(n)))
                throw std::logic_error(title);
        auto t = group(title);
        t.run("id", [&] { do_not_optimize(of_ids(next())); });
        t.run("dynid", [&] { do_not_optimize(of_dynids(next())); });
    };
    pair("dynid a + b, notches 1/8 and 1/10", [&](std::size_t n) { return v_a[n] + v_b[n]; },
         [&](std::size_t n) { return d_a[n] + d_b[n]; });
    pair("dynid a * b", [&](std::size_t n) { return v_a[n] * v_b[n]; },
         [&](std::size_t n) { return d_a[n] * d_b[n]; });
    pair("dynid a / b, exact", [&](std::size_t n) { return (v_b[n] / v_a[n]).value_or(0_q); },
         [&](std::size_t n) {
             const auto q = d_b[n] / d_a[n];
             return q ? q : dynid::result{dynid{}};
         });
    pair("dynid v + w, km/h and m/s", [&](std::size_t n) { return v_v[n] + v_w[n]; },
         [&](std::size_t n) { return d_v[n] + d_w[n]; });

    std::vector<to_t>  v_to(M);
    std::vector<dynid> d_to(M, dynid{to_t{}});
    const auto         store = [&](const char* title, const auto& from, const auto& dyn_from) {
        for (std::size_t n = 0; n < M; ++n)
            if (v_to[n].on_error(g_checked_ec) = from[n]; !d_to[n].store(dyn_from[n]) || d_to[n] != v_to[n])
                throw std::logic_error(title);
        auto t = group(title);
        t.run("id", [&] {
            const auto n = next();
            v_to[n].on_error(g_checked_ec) = from[n];
            do_not_optimize(v_to[n]);
        });
        t.run("dynid", [&] {
            const auto n = next();
            do_not_optimize(d_to[n].store(dyn_from[n]));
        });
    };
    store("dynid x = b, rounded and clamped", v_b, d_b);
    store("dynid x = double, rounded and clamped", x, x);
}

//---------------------------------------------------------------------------
// STL algorithms over 10k elements (per-element rates via batch()).
//---------------------------------------------------------------------------
static void bench_algorithms() {
    namespace rng            = std::ranges;
    constexpr std::size_t SZ = 10'000;

    std::vector<std::int16_t> nv(SZ);
    std::vector<s9k>          bv(SZ);
    for (std::size_t i = 0; i < SZ; ++i) {
        auto val = static_cast<std::int16_t>((i * 7 + 13) % 9501 - 500);
        nv[i]    = val;
        bv[i]    = static_cast<int>(val);
    }
    auto nv_copy = nv;
    auto bv_copy = bv;

    auto sort = group("sort 10k (per element)", 30);
    sort.batch(SZ);
    sort.run("native int16", [&] {
        nv = nv_copy;
        rng::sort(nv);
        do_not_optimize(nv[0]);
    });
    sort.run("num", [&] {
        bv = bv_copy;
        rng::sort(bv);
        do_not_optimize(bv[0].raw());
    });

    auto nth = group("nth_element 10k (per element)", 30);
    nth.batch(SZ);
    nth.run("native int16", [&] {
        nv = nv_copy;
        std::nth_element(nv.begin(), nv.begin() + SZ / 2, nv.end());
        do_not_optimize(nv[SZ / 2]);
    });
    nth.run("num", [&] {
        bv = bv_copy;
        std::nth_element(bv.begin(), bv.begin() + SZ / 2, bv.end());
        do_not_optimize(bv[SZ / 2].raw());
    });

    auto part = group("partition 10k (per element)", 30);
    part.batch(SZ);
    part.run("native int16", [&] {
        nv     = nv_copy;
        auto p = std::partition(nv.begin(), nv.end(), [](std::int16_t v) { return v >= 0; });
        do_not_optimize(*p);
    });
    part.run("num", [&] {
        bv     = bv_copy;
        auto p = std::partition(bv.begin(), bv.end(), [](s9k v) { return v >= 0; });
        do_not_optimize(p->raw());
    });

    // sorted copies for the search benches
    std::vector<std::int16_t> ns = nv_copy;
    std::vector<s9k>          bs = bv_copy;
    rng::sort(ns);
    rng::sort(bs);
    std::size_t i = 0;

    auto find = group("find / count 10k (per element)", 30);
    find.batch(SZ);
    find.run("find native", [&] { do_not_optimize(*rng::find(nv_copy, static_cast<std::int16_t>(7000))); });
    find.run("find num", [&] { do_not_optimize(rng::find(bv_copy, s9k{7000})->raw()); });
    find.run("count native", [&] { do_not_optimize(rng::count(nv_copy, static_cast<std::int16_t>(42))); });
    find.run("count num", [&] { do_not_optimize(rng::count(bv_copy, s9k{42})); });

    auto mm = group("min/max_element 10k (per element)", 30);
    mm.batch(SZ);
    mm.run("min_element native", [&] { do_not_optimize(*rng::min_element(nv_copy)); });
    mm.run("min_element num", [&] { do_not_optimize(rng::min_element(bv_copy)->raw()); });
    mm.run("max_element native", [&] { do_not_optimize(*rng::max_element(nv_copy)); });
    mm.run("max_element num", [&] { do_not_optimize(rng::max_element(bv_copy)->raw()); });

    auto lb = group("lower_bound 10k");
    lb.run("native int16", [&] {
        ++i;
        auto target = static_cast<std::int16_t>(static_cast<int>(i % 9501) - 500);
        do_not_optimize(*rng::lower_bound(ns, target));
    });
    lb.run("num", [&] {
        ++i;
        auto target = s9k{static_cast<int>(i % 9501) - 500};
        do_not_optimize(rng::lower_bound(bs, target)->raw());
    });

    // transform with the uint8-width type: u255 fills uint8 and compares
    // lane-for-lane with native.
    static_assert(sizeof(u255) == 1);
    std::vector<std::uint8_t> tn(SZ);
    std::vector<u255>         tb(SZ);
    std::vector<std::uint8_t> tno(SZ);
    std::vector<u255>         tbo(SZ);
    for (std::size_t j = 0; j < SZ; ++j) {
        tn[j] = static_cast<std::uint8_t>(j % 250);
        tb[j] = static_cast<int>(j % 250);
    }
    auto tf = group("transform v+1 10k (per element)", 30);
    tf.batch(SZ);
    tf.run("native uint8", [&] {
        std::transform(tn.begin(), tn.end(), tno.begin(), [](std::uint8_t v) -> std::uint8_t {
            return static_cast<std::uint8_t>(v + 1);
        });
        do_not_optimize(tno[0]);
    });
    tf.run("num u255 (8-bit storage)", [&] {
        std::transform(tb.begin(), tb.end(), tbo.begin(), [](u255 v) {
            v += 1_q;
            return v;
        });
        do_not_optimize(tbo[0].raw());
    });
}

//---------------------------------------------------------------------------
// main
//---------------------------------------------------------------------------
int main(int argc, char** argv) {
    std::ofstream md_file;
    if (argc > 1) {
        md_file.open(argv[1]);
        if (!md_file) {
            std::cerr << "cannot open " << argv[1] << '\n';
            return 1;
        }
        g_out = &md_file;
    }

    if (argc > 1)
        *g_out << "# Performance\n\n"
                  "Generated by `libq.bench` (tests/bench.test.cpp, measured by tests/bench_harness.hpp) —\n"
                  "do not edit by hand. Regenerate with `cmake --build <build-dir> --target libq.perf_report`\n"
                  "(Release, `-O3 -DNDEBUG`, GCC 16, `-std=gnu++26 -freflection`, `-mfma` (LIBQ_FMA), no\n"
                  "`-march`, functions and loops aligned to 64 bytes; one run pinned to a single core with\n"
                  "`taskset` (LIBQ_BENCH_CPU) on the maintainer's machine, `powersave` governor with turbo.\n"
                  "Between three runs, nine rows in ten kept their ns/op within 10%, the rest moved by up to\n"
                  "1.7×, and instruction counts stayed within 0.1%).\n\n"
                  "Each table's FIRST row is the native implementation; the `relative`\n"
                  "column reads as native-time / row-time, so 100% is native parity and\n"
                  "smaller percentages are slower. Absolute ns/op values are host-specific\n"
                  "— the ratios are the stable signal. Instruction/cycle/branch columns\n"
                  "appear when the kernel grants perf-counter access. They count the call\n"
                  "alone: the harness takes off the loop's instructions and branch and the\n"
                  "cost of reading the counters. "
               << (bench::counters::get().reference_cycles()
                     ? "cyc/op counts reference cycles, which tick at\n"
                       "the base clock, so under turbo the IPC reads high.\n\n"
                     : "cyc/op counts core cycles.\n\n")
               << "[Writing fast code](guide/fast-code.md) says what to make of them. The\n"
                  "continuous-grid and rational-engine tables compare against a hand-rolled\n"
                  "reduced int64 fraction.\n\n";

    bench_scalar_u8();
    bench_compound();
    bench_accumulate();
    bench_checked_map();
    bench_signed();
    bench_fixed_point();
    bench_store_convert();
    bench_boundaries();
    bench_helpers();
    bench_dyadic();
    bench_rational();
    bench_range();
    bench_cmath();
    bench_geoalg();
    bench_versors();
    bench_dynid();
    bench_algorithms();
    if (g_checked_ec != error{}) { // the inputs are in range: no checked row reports
        std::cerr << "a checked row reported: " << error_message(g_checked_ec) << "\n";
        return 1;
    }
    return 0;
}
