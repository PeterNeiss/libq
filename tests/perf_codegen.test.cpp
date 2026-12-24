// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Codegen guard for the arithmetic fast paths.
//
// num's headline claim is zero-overhead, autovec-friendly arithmetic: when
// every operand is integer-aligned on the same kind of grid, `a + b` must lower
// to a plain machine add — no branch into the checked/clamp/rational fallback,
// and a loop over it must still vectorize. A refactor (or a stray runtime check)
// can silently break either property while every functional test still passes.
//
// This TU is never run. It is compiled at -O2 and inspected with objdump by
// tests/check_codegen.sh, which asserts that every function is call-free — i.e.
// the integer fast path stayed fully inlined to a bare machine add, with no
// fallback to the error handler / rational path leaking in. Whether add_loop
// autovectorizes is reported but not gated (it varies by compiler version).
//
// The num_loop_* functions at the end are compiled again at -O3: each must be
// call-free there too, and vectorize as the same loop written by hand does.
//
// The functions are extern "C" so the symbol names survive un-mangled and the
// disassembly is easy to slice. x86-64 GCC only (see CMakeLists guard).

#include <q/id.hpp>
#include <q/id/formats.hpp>
#include <q/units.hpp>
#include <cstddef>

using namespace q;

// A plain integer grid: native integer storage, integer-aligned. `x + y` widens
// the grid type but stays on the integer fast path.
using I = id<"[-1000000..1000000]">;

// Scalar fast path: must be a bare integer add, no call into any fallback.
extern "C" long num_perf_add_fast(long a, long b) {
    I x = I::from_raw(static_cast<I::raw_type>(a), unsafe);
    I y = I::from_raw(static_cast<I::raw_type>(b), unsafe);
    return static_cast<long>((x + y).raw());
}

// Vectorizable fast path: the same add over arrays must emit packed SIMD.
extern "C" void
num_perf_add_loop(const long* __restrict a, const long* __restrict b, long* __restrict out, std::size_t n) {
    for (std::size_t i = 0; i < n; ++i)
        out[i] = static_cast<long>(
            (I::from_raw(static_cast<I::raw_type>(a[i]), unsafe) + I::from_raw(static_cast<I::raw_type>(b[i]), unsafe))
                .raw());
}

// Multiply fast path: the value-index integer multiply must likewise stay
// call-free (no fallback into the rational branch).
using M = id<"[-1000..1000]">;

extern "C" long num_perf_mul_fast(long a, long b) {
    M x = M::from_raw(static_cast<M::raw_type>(a), unsafe);
    M y = M::from_raw(static_cast<M::raw_type>(b), unsafe);
    return static_cast<long>((x * y).raw());
}

// Index raw → double: one convert and one multiply (as_double's
// index_double codec), no rational decode.
using D = id<"[-8..8] 1/16384 round_half_away">;

extern "C" double num_perf_to_double(D a) { return to<double>(a); }

// An integer stored onto a Q format whose upper limit is no integer (uq8_8, [0, 65535/256]): its range test is two
// integer compares against [⌈Lower⌉, ⌊Upper⌋], not the rational comparison of a fractional limit.
extern "C" long num_perf_store_q_format(int a) { return static_cast<long>(formats::uq8_8{a, unsafe}.raw()); }

// Compound subtraction fast path: `-=` on same-notch integer-backed grids
// must subtract raws directly (index-raw Q8.8 here — the case that would
// otherwise fall into the full binary-add + cross-grid-assign engine via
// `+= (-rhs)`).
using Q = id<"[0..255] 1/256 clamp|round_toward_zero">; // (-= names its range handling)

extern "C" long num_perf_sub_compound(long a, long b) {
    Q x = Q::from_raw(static_cast<Q::raw_type>(a), unsafe);
    x -= Q::from_raw(static_cast<Q::raw_type>(b), unsafe);
    return static_cast<long>(x.raw());
}

// Range decode fast path: iterating a grid must stay call-free integer code —
// both the value-storage arm (integer grid) and the index-storage arm
// (fractional grid) of num_range::iterator::operator*. A call means the
// decode fell back into the rational/assignment engine.
extern "C" long num_perf_range_sum() {
    long sum = 0;
    for (auto whole : num_range<id<"[0..999]">>{})
        sum += static_cast<long>(whole.raw());
    for (auto fract : num_range<id<"[0..4] 1/256">>{})
        sum += static_cast<long>(fract.raw());
    return sum;
}

// Units: a conversion rescales the grid and keeps the raw, so km → mm on an
// index raw is no instruction at all; a sum in the common unit is one
// multiply-add of raws.
using km_t = q::id<"[0..100] 1/1000 [km]">;
using m_t  = q::id<"[0..1000] [m]">;

extern "C" long num_perf_unit_in(long a) {
    const km_t d{id<"[0..100] 1/1000">::from_raw(static_cast<km_t::rep::raw_type>(a), unsafe),
                 q::si::kilo(q::si::metre)};
    return static_cast<long>(d.numerical_value_in(q::si::milli(q::si::metre)).raw());
}

extern "C" long num_perf_unit_sum(long a, long b) {
    const km_t x{id<"[0..100] 1/1000">::from_raw(static_cast<km_t::rep::raw_type>(a), unsafe),
                 q::si::kilo(q::si::metre)};
    const m_t  y{id<"[0..1000]">::from_raw(static_cast<m_t::rep::raw_type>(b), unsafe), q::si::metre};
    return static_cast<long>((x + y).numerical_value_in(q::si::metre).raw());
}

// Element-wise loops whose stores round, clamp or record: the kernels of tools/perf_gate/native.cpp, where a loop
// written by hand vectorizes. One branch per element, a work type wider than the lane, or a slow path that the
// compiler cannot rule out, and the loop is scalar again, at three to ten times the cost.
using q15       = id<"[-1..1) 1/32768">;
using q15_floor = id<"[-1..1) 1/32768 clamp|round_floor">;
using q15_near  = id<"[-1..1) 1/32768 clamp|round_half_away">;
using milli     = id<"[-10..10] 1/1000">;
using millis    = id<"[-100..100] 1/1000 round_half_away">;
using s16       = id<"[-32768..32767] clamp">;
using part      = id<"[1..60000]">;
using ratio     = id<"[0..60000] 1/1024 round_floor">;
using small     = id<"[0..200]">;
using byte      = id<"[0..100]">;

template <class A, class B, class C, class F>
[[gnu::always_inline]] inline void each(const A* __restrict a, const B* __restrict b, C* __restrict c, F f) {
    for (int i = 0; i < 1024; ++i)
        f(a[i], b[i], c[i]);
}
extern "C" void num_loop_floor(const q15* a, const q15* b, q15_floor* c) {
    each(a, b, c, [](q15 x, q15 y, q15_floor& z) { z = mul<q15_floor>(x, y); });
}
extern "C" void num_loop_near(const q15* a, const q15* b, q15_near* c) {
    each(a, b, c, [](q15 x, q15 y, q15_near& z) { z = mul<q15_near>(x, y); });
}
extern "C" void num_loop_decimal(const milli* a, const milli* b, millis* c) {
    each(a, b, c, [](milli x, milli y, millis& z) { z = mul<millis>(x, y); });
}
extern "C" void num_loop_saturate(const s16* a, const s16* b, s16* c) {
    each(a, b, c, [](s16 x, s16 y, s16& z) { z = x + y; });
}
extern "C" void num_loop_quotient(const part* a, const part* b, ratio* c) {
    each(a, b, c, [](part x, part y, ratio& z) { z = div<ratio>(x, y); });
}
extern "C" void num_loop_remainder(const small* a, const small* b, id<"[0..400] clamp">* c) {
    each(a, b, c, [](small x, small y, auto& z) { z = x - x % 10_q + y; });
}
extern "C" bool num_loop_check16(const q15* a, const q15* b, q15* c) {
    error_set failed;
    each(a, b, c, [&](q15 x, q15 y, q15& z) { z.on_error(failed) = x + y; });
    return !failed.empty();
}
extern "C" bool num_loop_check(const byte* a, const byte* b, byte* c) {
    error_set failed;
    each(a, b, c, [&](byte x, byte y, byte& z) { z.on_error(failed) = x + y; });
    return !failed.empty();
}
