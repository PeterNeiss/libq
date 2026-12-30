// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Deterministic perf workload for the cachegrind instruction-count gate
// (tests/check_perf.py). It runs a fixed amount of representative num
// arithmetic and prints a checksum; check_perf.py runs it under
// `valgrind --tool=cachegrind` and compares the total retired-instruction count
// (Ir) against tests/perf_baseline.json within a tolerance. Instruction counts
// are deterministic regardless of host load, so this is a stable signal even on
// a busy machine — unlike wall-clock timing.
//
// One workload per baseline key, selected by argv[1] (default
// "integer_qformat", the original combined add workload):
//   integer_qformat   — integer + Q-format same-grid add and raw round-trip
//   integer_mul       — signed integer multiply (value-index path)
//   qformat_div       — native Q-format divide (zero-free divisor grid)
//   cross_grid_assign — integer-mapping cross-grid store
//   checked_add       — add + checked narrowing assignment (runtime range branch)
//   rational_store    — exact fraction stored into a Q-format grid (rounding)
//   rational_compare  — exact fraction ordering (128-bit cross products)
//   loop_product      — Q15 products onto Q15, to the nearest (an element-wise loop, vectorized)
//   loop_decimal      — products of 1/1000 onto 1/1000, to the nearest (the same)
//   loop_quotient     — integer quotients onto 1/1024, down (the same, through double)
//   loop_saturate     — int16 sums that clamp (the same)
//   loop_errors       — sums onto a narrower grid, a failure into an error_set (the same)
//   wide_product      — 52-bit products onto 2^-50, to the nearest (128-bit counts)
//   double_store      — doubles onto 1/100, to the nearest
//   double_fine       — doubles onto 1e-13, where one in ten is next to a half, and onto 1e-17 (128-bit products)
//   math_table        — sin of a 256-slot input (the compile-time table)
//   math_double       — sin onto a 2^-20 grid (the double tier, a sized kernel)
//   math_double_fine  — sin onto a 2^-40 grid (the double tier near its limit)
//   math_dd           — sin onto a 2^-52 grid (the dd tier)
//   math_integer      — exp onto a 2^-92 grid, indices past 2^94 (the integer path)
//   math_decimal      — exp of a decimal input onto a 10^-6 grid
//   math_logs         — log, log2, log10, exp2, tan and atan onto 2^-45 grids (the quick kernels)
//   math_inverse      — asin, acos, asinh, acosh and atanh, the same
//   math_powers       — pow, cbrt and hypot, the same
//   math_rotor        — exp of a bivector of G(3,0) onto a rotor, each part
//                       onto a 2^-20 grid (units/geoalg.hpp, the double tier)
//   versors           — rotate, sandwich and a quotient of complex numbers, exact
//
// The work is intentionally small and scaled by LIBQ_PERF_SCALE so cachegrind
// (~20-50x slowdown) stays short. Bump the scale for a deeper run; baselines are
// captured at scale 1.
//
// Everything funnels into a volatile sink so the optimizer can't elide the work,
// and the input sequence is a fixed integer recurrence (no RNG) so the
// instruction count is byte-for-byte reproducible.

#include <q/id.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/math.hpp>

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <initializer_list>

#ifndef LIBQ_PERF_SCALE
    #define LIBQ_PERF_SCALE 1
#endif

using namespace q;
using q::detail::rational; // the library's own 64-bit fraction: a workload of its paths

namespace {
using I = id<"[-1000000..1000000]">;        // integer fast path
using Q = id<"[-1000..1000] 1/16">;         // Q-format (fixed-point) fast path

volatile std::int64_t g_sink = 0; // defeat dead-code elimination

constexpr long iters = 200000L * LIBQ_PERF_SCALE; // ~1e6 ops at scale 1

// a cheap LCG step keeps the operands varied but fully deterministic
inline std::int64_t lcg(std::int64_t& x) { return x = x * 6364136223846793005LL + 1442695040888963407LL; }

std::int64_t run_integer_qformat() {
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        const long a = static_cast<long>((x >> 33) % 1000000) - 500000;
        const long b = static_cast<long>((x >> 11) % 1000000) - 500000;

        // integer fast paths: add (widening) and the raw round-trip
        I ia = I::from_raw(static_cast<I::raw_type>(a), unsafe);
        I ib = I::from_raw(static_cast<I::raw_type>(b), unsafe);
        acc += static_cast<long>((ia + ib).raw());

        // Q-format fast path: same-grid add on a fractional notch
        Q qa = Q::from_raw(static_cast<Q::raw_type>(a % 16001), unsafe);
        Q qb = Q::from_raw(static_cast<Q::raw_type>(b % 16001), unsafe);
        acc ^= static_cast<long>((qa + qb).raw());
    }
    return acc;
}

std::int64_t run_integer_mul() {
    using M          = id<"[-1000..1000]">; // product grid fits int32
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        const long a  = static_cast<long>((x >> 33) % 2000) - 1000;
        const long b  = static_cast<long>((x >> 11) % 2000) - 1000;
        M          ma = M::from_raw(static_cast<M::raw_type>(a), unsafe);
        M          mb = M::from_raw(static_cast<M::raw_type>(b), unsafe);
        acc += static_cast<long>((ma * mb).raw()); // value-index fast path
    }
    return acc;
}

std::int64_t run_qformat_div() {
    // The native Q-format divide requires Lower == 0 on BOTH grids
    // (qformat_grid), so the divisor grid necessarily spans zero and div returns
    // an expected — divisor raws stay >= 16, so it always has a value and the
    // measured work is the native `(a << log2 N) / b` path plus its zero test.
    using Qn         = id<"[0..1000] 1/16">;
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        const long a  = static_cast<long>((x >> 33) % 16001);
        const long b  = static_cast<long>((x >> 11) % 15984) + 16; // raw ∈ [16, 15999]
        Qn         qa = Qn::from_raw(static_cast<Qn::raw_type>(a), unsafe);
        Qn         qb = Qn::from_raw(static_cast<Qn::raw_type>(b), unsafe);
        acc += static_cast<long>(div(qa, qb, round_toward_zero)->raw()); // native Q divide
    }
    return acc;
}

std::int64_t run_cross_grid_assign() {
    using narrow     = id<"[0..100]">;
    using wide       = id<"[-500..9000]">;
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        narrow a = narrow::from_raw(static_cast<narrow::raw_type>((x >> 33) % 101), unsafe);
        wide   b = a; // integer-mapping store
        acc += static_cast<long>(b.raw());
    }
    return acc;
}

std::int64_t run_checked_add() {
    using C          = id<"[-1000000..1000000]">;
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        // unsigned extraction: operands provably in [-500000, 499999], so the
        // checked narrowing store never fires its error path (the branch is
        // what's being measured, not the throw).
        const auto ux = static_cast<unsigned long long>(x);
        const long a  = static_cast<long>((ux >> 33) % 1000000) - 500000;
        const long b  = static_cast<long>((ux >> 11) % 1000000) - 500000;
        C          ca = C::from_raw(static_cast<C::raw_type>(a), unsafe);
        C          cb = C::from_raw(static_cast<C::raw_type>(b), unsafe);
        C          c;
        error      ec{};
        c.on_error(ec) = ca + cb; // checked narrowing store, reported into an error
        acc += static_cast<long>(c.raw()) + static_cast<long>(ec);
    }
    return acc;
}

std::int64_t run_rational_store() {
    using R          = rational;
    using Q8         = id<"[0..255] 1/256 round_half_away">;
    std::int64_t acc = 0, x = 1;
    Q8           q = 0;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        const auto ux = static_cast<unsigned long long>(x);
        // a fraction in [0, 255) whose denominator is not a power of two, so
        // the store rounds through the general fraction path
        const R v{static_cast<std::uint64_t>((ux >> 33) % 76500), static_cast<std::int64_t>(300 + (ux >> 60))};
        error   ec{};
        q.on_error(ec) = v; // (a rational has no interval: a reported store)
        acc += static_cast<long>(q.raw()) + static_cast<long>(ec);
    }
    return acc;
}

std::int64_t run_rational_compare() {
    using R          = rational;
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        lcg(x);
        const auto ux = static_cast<unsigned long long>(x);
        // large numerators and denominators: the cross products need 128 bits
        const R a{(ux >> 3) | 1u, static_cast<std::int64_t>((ux >> 20) | 1u)};
        const R b{(ux >> 5) | 1u, static_cast<std::int64_t>((ux >> 22) | 1u)};
        acc += (a < b) ? 1 : 0;
    }
    return acc;
}

// Element-wise loops over arrays, as an application has them: a store that rounds, clamps or divides.
constexpr int  loop_count   = 1024;
constexpr long loop_repeats = 200L * LIBQ_PERF_SCALE;

template <class T>
void fill(T (&v)[loop_count], std::int64_t& x) {
    const auto slots = static_cast<std::uint64_t>(static_cast<std::int64_t>(grid_of<T>.step_count())) + 1;
    for (T& e : v)
        e = T::from_raw(detail::raw_from_offset<T>((static_cast<std::uint64_t>(lcg(x)) >> 8) % slots), unsafe);
}
template <class Out, class A, class B, class F>
[[gnu::noinline]] void loop_over(const A* __restrict a, const B* __restrict b, Out* __restrict out, F f) {
    for (int i = 0; i < loop_count; ++i)
        out[i] = f(a[i], b[i]);
}
template <class Out, class A, class B, class F>
std::int64_t run_loop(F f) {
    static A     a[loop_count];
    static B     b[loop_count];
    static Out   out[loop_count];
    std::int64_t acc = 0, x = 1;
    fill(a, x), fill(b, x);
    for (long r = 0; r < loop_repeats; ++r) {
        loop_over(a, b, out, f);
        acc += static_cast<std::int64_t>(out[r % loop_count].raw());
    }
    return acc;
}
std::int64_t run_loop_product() {
    using q15 = id<"[-1..1) 1/32768 clamp|round_half_away">;
    return run_loop<q15, q15, q15>([](q15 a, q15 b) { return mul<q15>(a, b); });
}
std::int64_t run_loop_decimal() {
    using milli = id<"[-10..10] 1/1000">;
    using out   = id<"[-100..100] 1/1000 round_half_away">;
    return run_loop<out, milli, milli>([](milli a, milli b) { return mul<out>(a, b); });
}
std::int64_t run_loop_quotient() {
    using part = id<"[1..60000]">;
    using out  = id<"[0..60000] 1/1024 round_floor">;
    return run_loop<out, part, part>([](part a, part b) { return div<out>(a, b); });
}
std::int64_t run_loop_saturate() {
    using s16 = id<"[-32768..32767] clamp">;
    return run_loop<s16, s16, s16>([](s16 a, s16 b) { return s16{a + b}; });
}
std::int64_t run_loop_errors() {
    static error_set errors;
    using wide = id<"[-1000..1000]">;
    using out  = id<"[0..500]">;
    return run_loop<out, wide, wide>([](wide a, wide b) {
        out o;
        o.on_error(errors) = a + b;
        return o;
    }) + !errors.empty();
}
std::int64_t run_wide_product() {
    using w50 = id<"[-2..2] 0x1p-50 clamp|round_half_away">;
    return run_loop<w50, w50, w50>([](w50 a, w50 b) { return mul<w50>(a, b); });
}
std::int64_t run_double_store() {
    using cent       = id<"[-1000..1000] 1/100 round_half_away">;
    std::int64_t acc = 0, x = 1;
    for (long i = 0; i < iters; ++i) {
        const double v = static_cast<double>(lcg(x) >> 12) * 0x1p-42; // in [-512, 512)
        acc += static_cast<std::int64_t>(cent::try_make(v).value_or(cent{}).raw());
    }
    return acc;
}

std::int64_t run_double_fine() {
    using degrees     = id<"[-90..90] 1e-13 clamp|round_half_away">;
    using fine        = id<"[-50..50] 1e-17 clamp|round_half_away">;
    std::uint64_t acc = 0; // it may wrap
    std::int64_t  x   = 1;
    for (long i = 0; i < iters; ++i) {
        const double v = static_cast<double>(lcg(x) >> 10) * 0x1p-48; // in [-32, 32)
        acc += static_cast<std::uint64_t>(degrees::try_make(v * 2.75).value_or(degrees{}).raw());
        acc += static_cast<std::uint64_t>(fine::try_make(v).value_or(fine{}).raw());
    }
    return static_cast<std::int64_t>(acc);
}

// Math: a fixed sweep over the input grid, one call per step.
constexpr long math_iters = 10000L * LIBQ_PERF_SCALE;

template <typename In, typename F>
std::int64_t run_math(F f) {
    std::uint64_t acc = 0; // it may wrap
    std::int64_t  x   = 1;
    const auto    slots = static_cast<std::uint64_t>(static_cast<std::int64_t>(grid_of<In>.step_count())) + 1;
    for (long i = 0; i < math_iters; ++i) {
        lcg(x);
        const In v = In::from_raw(detail::raw_from_offset<In>((static_cast<std::uint64_t>(x) >> 20) % slots), unsafe);
        acc += static_cast<std::uint64_t>(static_cast<std::int64_t>(f(v).raw()));
    }
    return static_cast<std::int64_t>(acc);
}

using angle8 = id<"[-4..127/32] 1/32 round_half_away">; // 256 slots
using angle  = id<"[-4..4] 1/512 round_half_away">;
using dec    = id<"[-4..4] 1/1000 round_half_away">;
using out20  = id<key{grid{{-64, 64}, per<(1u << 20)>}, round_half_away}>;
using out40  = id<key{grid{{-64, 64}, per<(std::uint64_t{1} << 40)>}, round_half_away}>;
using out52  = id<key{grid{{-64, 64}, per<(std::uint64_t{1} << 52)>}, round_half_away}>;
using out92  = id<"[0..64] 0x1p-92 round_half_away">;
using out6   = id<"[0..64] 1/1000000 round_half_away">;

std::int64_t run_math_table() {
    return run_math<angle8>([](angle8 v) { return math::sin<out20>(v); });
}
std::int64_t run_math_double() {
    return run_math<angle>([](angle v) { return math::sin<out20>(v); });
}
std::int64_t run_math_double_fine() {
    return run_math<angle>([](angle v) { return math::sin<out40>(v); });
}
std::int64_t run_math_dd() {
    return run_math<angle>([](angle v) { return math::sin<out52>(v); });
}
std::int64_t run_math_integer() {
    return run_math<angle>([](angle v) { return math::exp<out92>(v); });
}
std::int64_t run_math_decimal() {
    return run_math<dec>([](dec v) { return math::exp<out6>(v); });
}

using positive = id<"[1/64..32] 1/512 round_half_away">;
using sine     = id<"[-511/512..511/512] 1/512 round_half_away">;
using above1   = id<"[1..32] 1/512 round_half_away">;
using out45    = id<"[-256..256] 0x1p-45 round_half_away|clamp">;

// The sum, which may wrap.
std::int64_t sum(std::initializer_list<std::int64_t> v) {
    std::uint64_t acc = 0;
    for (const std::int64_t x : v)
        acc += static_cast<std::uint64_t>(x);
    return static_cast<std::int64_t>(acc);
}

std::int64_t run_math_logs() {
    return sum({run_math<positive>([](positive v) { return math::log<out45>(v); }),
                run_math<positive>([](positive v) { return math::log2<out45>(v); }),
                run_math<positive>([](positive v) { return math::log10<out45>(v); }),
                run_math<sine>([](sine v) { return math::exp2<out45>(v); }),
                run_math<sine>([](sine v) { return math::tan<out45>(v); }),
                run_math<angle>([](angle v) { return math::atan<out45>(v); })});
}
std::int64_t run_math_inverse() {
    return sum({run_math<sine>([](sine v) { return math::asin<out45>(v); }),
                run_math<sine>([](sine v) { return math::acos<out45>(v); }),
                run_math<angle>([](angle v) { return math::asinh<out45>(v); }),
                run_math<above1>([](above1 v) { return math::acosh<out45>(v); }),
                run_math<sine>([](sine v) { return math::atanh<out45>(v); })});
}
std::int64_t run_math_powers() {
    return sum({run_math<positive>([](positive v) { return math::pow<out45>(v, sine{0.75_q}); }),
                run_math<positive>([](positive v) { return math::cbrt<out45>(v); }),
                run_math<positive>([](positive v) { return math::hypot<out45>(v, above1{3}); })});
}

} // namespace

// G(3,0): the bivectors e₁e₂, e₁e₃, e₂e₃ square to -1 (in q::units, where a unit's text finds them).
namespace q::units {
inline constexpr auto e1 = q::basis_vector<"e1", q::geometric<+1>>;
inline constexpr auto e2 = q::basis_vector<"e2", q::geometric<+1>>;
inline constexpr auto e3 = q::basis_vector<"e3", q::geometric<+1>>;
} // namespace q::units

namespace {
using bivector =
    q::multivector<q::id<"[-4..4] 1/512 [e1*e2] round_half_away">, q::id<"[-4..4] 1/512 [e1*e3] round_half_away">, q::id<"[-4..4] 1/512 [e2*e3] round_half_away">>;
using rotor = q::
    multivector<out20, q::id<q::quantity_key<e1 * e2, out20>>, q::id<q::quantity_key<e1 * e3, out20>>, q::id<q::quantity_key<e2 * e3, out20>>>;

std::int64_t run_math_rotor() {
    std::int64_t   acc = 0, x = 1;
    constexpr auto slots = static_cast<std::uint64_t>(static_cast<std::int64_t>(grid_of<angle>.step_count())) + 1;
    const auto     next  = [&] {
        lcg(x);
        return angle::from_raw(detail::raw_from_offset<angle>((static_cast<std::uint64_t>(x) >> 20) % slots), unsafe);
    };
    for (long i = 0; i < math_iters; ++i) {
        const angle    u = next(), v = next(), w = next();
        const bivector b{u * (e1 * e2) + v * (e1 * e3) + w * (e2 * e3)};
        const rotor    r = math::exp<rotor>(b);
        acc += static_cast<std::int64_t>(std::get<0>(r.parts()).raw()) +
               static_cast<std::int64_t>(std::get<3>(r.parts()).numerical_value_in(e2 * e3).raw());
    }
    return acc;
}

// A random rotor turns a random vector (rotate, sandwich), and a quotient of two complex numbers: exact.
std::int64_t run_versors() {
    using turn    = q::id<"[-1..1] 1/1024">;
    using coord   = q::id<"[-10..10] 1/64">;
    using turner  = q::multivector<turn, q::id<q::quantity_key<e1 * e2, turn>>, q::id<q::quantity_key<e1 * e3, turn>>,
                                   q::id<q::quantity_key<e2 * e3, turn>>>;
    using vector  = q::multivector<q::id<q::quantity_key<e1, coord>>, q::id<q::quantity_key<e2, coord>>,
                                   q::id<q::quantity_key<e3, coord>>>;
    using complex = q::multivector<coord, q::id<q::quantity_key<e1 * e2, coord>>>;
    std::int64_t acc = 0, x = 1;
    const auto   any = [&]<class N>(std::type_identity<N>) {
        constexpr auto slots = static_cast<std::uint64_t>(static_cast<std::int64_t>(grid_of<N>.step_count())) + 1;
        lcg(x);
        return N::from_raw(detail::raw_from_offset<N>((static_cast<std::uint64_t>(x) >> 20) % slots), unsafe);
    };
    const std::type_identity<turn>  t;
    const std::type_identity<coord> c;
    for (long i = 0; i < math_iters / 4; ++i) {
        const turn    s = any(t), a = any(t), b = any(t), d = any(t);
        const coord   u = any(c), v = any(c), w = any(c);
        const turner  r{s + a * (e1 * e2) + b * (e1 * e3) + d * (e2 * e3)};
        const vector  p{u * e1 + v * e2 + w * e3};
        const complex y{u + v * (e1 * e2)}, z{w + u * (e1 * e2)};
        const auto    turned = sandwich(r, p);
        const auto    ratio  = y / z;
        // (Compared with values they hardly ever equal, so every part is computed.)
        acc += rotate(r, p) == p;
        acc += turned ? *turned == p : 2;
        acc += ratio ? *ratio == y : 2;
    }
    return acc;
}
} // namespace

int main(int argc, char** argv) {
    const char* key = (argc > 1) ? argv[1] : "integer_qformat";

    std::int64_t acc;
    if (std::strcmp(key, "integer_qformat") == 0)
        acc = run_integer_qformat();
    else if (std::strcmp(key, "integer_mul") == 0)
        acc = run_integer_mul();
    else if (std::strcmp(key, "qformat_div") == 0)
        acc = run_qformat_div();
    else if (std::strcmp(key, "cross_grid_assign") == 0)
        acc = run_cross_grid_assign();
    else if (std::strcmp(key, "checked_add") == 0)
        acc = run_checked_add();
    else if (std::strcmp(key, "rational_store") == 0)
        acc = run_rational_store();
    else if (std::strcmp(key, "rational_compare") == 0)
        acc = run_rational_compare();
    else if (std::strcmp(key, "loop_product") == 0)
        acc = run_loop_product();
    else if (std::strcmp(key, "loop_decimal") == 0)
        acc = run_loop_decimal();
    else if (std::strcmp(key, "loop_quotient") == 0)
        acc = run_loop_quotient();
    else if (std::strcmp(key, "loop_saturate") == 0)
        acc = run_loop_saturate();
    else if (std::strcmp(key, "loop_errors") == 0)
        acc = run_loop_errors();
    else if (std::strcmp(key, "wide_product") == 0)
        acc = run_wide_product();
    else if (std::strcmp(key, "double_store") == 0)
        acc = run_double_store();
    else if (std::strcmp(key, "double_fine") == 0)
        acc = run_double_fine();
    else if (std::strcmp(key, "math_table") == 0)
        acc = run_math_table();
    else if (std::strcmp(key, "math_double") == 0)
        acc = run_math_double();
    else if (std::strcmp(key, "math_double_fine") == 0)
        acc = run_math_double_fine();
    else if (std::strcmp(key, "math_dd") == 0)
        acc = run_math_dd();
    else if (std::strcmp(key, "math_integer") == 0)
        acc = run_math_integer();
    else if (std::strcmp(key, "math_decimal") == 0)
        acc = run_math_decimal();
    else if (std::strcmp(key, "math_logs") == 0)
        acc = run_math_logs();
    else if (std::strcmp(key, "math_inverse") == 0)
        acc = run_math_inverse();
    else if (std::strcmp(key, "math_powers") == 0)
        acc = run_math_powers();
    else if (std::strcmp(key, "math_rotor") == 0)
        acc = run_math_rotor();
    else if (std::strcmp(key, "versors") == 0)
        acc = run_versors();
    else {
        std::fprintf(stderr, "unknown workload key: %s\n", key);
        return 2;
    }

    g_sink = acc;
    std::printf("perf_workload key=%s scale=%d sink=%lld\n",
                key,
                static_cast<int>(LIBQ_PERF_SCALE),
                static_cast<long long>(g_sink));
    return 0;
}
