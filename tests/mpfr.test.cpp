// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// libq.mpfr: random inputs against MPFR and GMP, which share no code and no idea with this library.
//
//   ./libq.mpfr             # a random seed, printed first
//   ./libq.mpfr <seed>      # the same inputs again
//   ./libq.mpfr <seed> N    # N inputs per case (default 20000)
//
// The scalar functions have proofs (proofs/), and are here for a second opinion. The functions of a multivector, the
// levels and wide_int have none. Every result has to be the point that the mode selects from the true value, which
// MPFR gives to 700 bits: far more than decides any input here, and an input that it did not decide is counted.
// LIBQ_MPFR_PART = 1 … 5 compiles a fifth of it, so that a build can run them side by side.

#ifndef LIBQ_MPFR_PART
    #define LIBQ_MPFR_PART 0
#endif

#include <q/id.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/levels.hpp>
#include <q/units/math.hpp>

#include <gmp.h>
#include <mpfr.h>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <tuple>

// (In q::units, where the text of a multivector's parts finds them.)
namespace q::units {
inline constexpr auto e1 = basis_vector<"e1", geometric<+1>>;
inline constexpr auto e2 = basis_vector<"e2", geometric<+1>>;
inline constexpr auto e3 = basis_vector<"e3", geometric<+1>>;
} // namespace q::units

using namespace q;
using q::detail::wide_int;
using q::units::e1;
using q::units::e2;
using q::units::e3;

namespace {
constexpr int bits = 700;

struct real {
    mpfr_t V;
    real() { mpfr_init2(V, bits); }
    explicit real(double x) : real() { mpfr_set_d(V, x, MPFR_RNDN); }
    real(const real& o) : real() { mpfr_set(V, o.V, MPFR_RNDN); }
    real& operator=(const real& o) {
        mpfr_set(V, o.V, MPFR_RNDN);
        return *this;
    }
    ~real() { mpfr_clear(V); }
};
#define BINARY(op, fn)                                 \
    real operator op(const real& a, const real& b) {   \
        real r;                                        \
        fn(r.V, a.V, b.V, MPFR_RNDN);                  \
        return r;                                      \
    }
BINARY(+, mpfr_add) BINARY(-, mpfr_sub) BINARY(*, mpfr_mul) BINARY(/, mpfr_div)
#undef BINARY
real call(int (*f)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t), const real& a) {
    real r;
    f(r.V, a.V, MPFR_RNDN);
    return r;
}
real root(const real& a) { return call(mpfr_sqrt, a); }

// An integer of any size
template <class I>
real of_integer(const I& i) {
    real r;
    if constexpr (std::integral<I>)
        mpfr_set_sj(r.V, i, MPFR_RNDN);
    else {
        const bool neg = i < I{0};
        const I    a   = neg ? -i : i;
        mpfr_set_zero(r.V, 1);
        for (std::size_t k = std::size(a.Word); k-- > 0;) {
            mpfr_mul_2ui(r.V, r.V, 64, MPFR_RNDN);
            mpfr_add_ui(r.V, r.V, a.Word[k], MPFR_RNDN);
        }
        if (neg)
            mpfr_neg(r.V, r.V, MPFR_RNDN);
    }
    return r;
}

template <grid_number R>
real of_constant() {
    constexpr auto n = static_cast<wide_int<8, true>>(detail::grid_numerator(R));
    constexpr auto d = static_cast<wide_int<8, true>>(detail::grid_denominator(R));
    return of_integer(n) / of_integer(d);
}

// The index of a value: value / notch, for a grid through 0
template <num_like T>
wide_int<4, true> index(const T& x) {
    return detail::value_index<wide_int<4, true>>(x);
}
template <num_like T>
real exact(const T& x) {
    return of_integer(index(x)) * of_constant<notch_of<T>>();
}
// A value of a grid of up to 2^63 steps, often near an end, where the hard cases are
template <num_like T>
T random(std::mt19937_64& g) {
    constexpr auto steps = static_cast<std::uint64_t>(grid_of<T>.step_count());
    std::uint64_t  k     = g() % (steps + 1);
    if (const auto kind = g() % 8; kind == 0)
        k >>= 20;
    else if (kind == 1)
        k = steps - (k >> 20);
    return T::from_raw(detail::raw_from_offset<T>(k), unsafe);
}

struct tally {
    long Checked = 0, Wrong = 0, Open = 0;
};
long total_wrong = 0, total = 0, total_open = 0;

// Whether `got` is the point of its grid that the mode selects from `value`
template <num_like Out>
bool selected(const Out& got, const real& value, tally& t) {
    constexpr auto mode = detail::rounding_of(policy_of<Out>);
    using enum detail::round_mode;
    const real scaled = value / of_constant<notch_of<Out>>();
    real       want;
    if constexpr (mode == floor)
        mpfr_floor(want.V, scaled.V);
    else if constexpr (mode == ceil)
        mpfr_ceil(want.V, scaled.V);
    else if constexpr (mode == trunc)
        mpfr_trunc(want.V, scaled.V);
    else if constexpr (mode == half_even)
        mpfr_roundeven(want.V, scaled.V);
    else
        mpfr_round(want.V, scaled.V);
    // Too near a boundary to be sure: an exact result, which 700 bits round. Either neighbour of it is accepted then.
    real near = scaled;
    if constexpr (mode == nearest || mode == half_even) {
        near = near - real{0.5};
        mpfr_rint(near.V, near.V, MPFR_RNDN);
        near = near + real{0.5};
    } else
        mpfr_rint(near.V, near.V, MPFR_RNDN);
    const real off  = near - scaled;
    const bool open = mpfr_zero_p(off.V) == 0 && mpfr_get_exp(off.V) < -400;
    ++t.Checked;
    const real have = of_integer(index(got));
    if (open) {
        ++t.Open;
        const real gap = have - scaled;
        if (mpfr_cmpabs_ui(gap.V, 1) <= 0)
            return true;
    } else if (mpfr_equal_p(have.V, want.V))
        return true;
    ++t.Wrong;
    return false;
}

void report(const std::string& name, const tally& t) {
    total += t.Checked;
    total_wrong += t.Wrong;
    total_open += t.Open;
    std::printf("%-44s %9ld checked %6ld on a boundary %6ld wrong\n", name.c_str(), t.Checked, t.Open, t.Wrong);
}

template <class R>
const auto& value(const R& r) {
    if constexpr (requires { r.has_value(); })
        return *r;
    else
        return r;
}
template <class R>
bool has(const R& r) {
    if constexpr (requires { r.has_value(); })
        return r.has_value();
    else
        return true;
}

// ---- the scalar functions ----
template <num_like Out, num_like In, class F, class M>
void scalar(const char* name, std::uint64_t seed, long n, F f, M reference) {
    std::mt19937_64 g{seed};
    tally           t;
    for (long i = 0; i < n; ++i) {
        const In   x = random<In>(g);
        const auto r = f(x);
        if (has(r) && !selected<Out>(value(r), reference(exact(x)), t) && t.Wrong < 4)
            mpfr_printf("  %s: input %.40Rg\n", name, exact(x).V);
    }
    report(name, t);
}

template <auto Mode, class In, class F, class M>
void outputs(const std::string& name, std::uint64_t seed, long n, F f, M m) {
    const auto on = [&]<key K>(const char* notch) {
        using Out = id<K>;
        scalar<Out, In>((name + notch).c_str(), seed, n, [&](const In& x) { return f.template operator()<Out>(x); }, m);
    };
    on.template operator()<key{grid{{-1024, 1024}, per<1 << 20>}, Mode}>(" onto 2^-20");
    on.template operator()<key{grid{{-1024, 1024}, per<1'000'000>}, Mode}>(" onto 1e-6");
    on.template operator()<key{grid{{-64, 64}, per<(std::int64_t{1} << 52)>}, Mode}>(" onto 2^-52");
    on.template operator()<key{grid{{-64, 64}, 0x1p-90_g}, Mode}>(" onto 2^-90");
}

using any_t = id<"[-4..4] 0x1p-40">;
using dec_t = id<"[-4..4] 1/1000000">;
using within_one_t = id<"[-1..1] 0x1p-40">;
using pos_t = id<"[1/1024..64] 0x1p-40">;
using one_t = id<"[1..64] 0x1p-40">;

#define SCALAR(fn, In, ref) \
    outputs<Mode, In>(#fn, seed, n, []<class Out>(const In& x) { return math::fn<Out>(x); }, \
                      [](const real& x) { return call(ref, x); });

template <auto Mode>
void scalars(std::uint64_t seed, long n) {
    SCALAR(sin, any_t, mpfr_sin) SCALAR(cos, any_t, mpfr_cos) SCALAR(tan, within_one_t, mpfr_tan)
    SCALAR(asin, within_one_t, mpfr_asin) SCALAR(acos, within_one_t, mpfr_acos) SCALAR(atan, any_t, mpfr_atan)
    SCALAR(sinh, any_t, mpfr_sinh) SCALAR(cosh, any_t, mpfr_cosh) SCALAR(tanh, any_t, mpfr_tanh)
    SCALAR(asinh, any_t, mpfr_asinh) SCALAR(acosh, one_t, mpfr_acosh)
    SCALAR(exp, any_t, mpfr_exp) SCALAR(exp2, any_t, mpfr_exp2)
    SCALAR(log, pos_t, mpfr_log) SCALAR(log2, pos_t, mpfr_log2) SCALAR(log10, pos_t, mpfr_log10)
    SCALAR(sqrt, pos_t, mpfr_sqrt) SCALAR(cbrt, any_t, mpfr_cbrt)
    SCALAR(sin, dec_t, mpfr_sin) SCALAR(exp, dec_t, mpfr_exp) SCALAR(atan, dec_t, mpfr_atan)
}
#undef SCALAR

// ---- multivectors ----
template <class P>
decltype(auto) number(const P& p) {
    if constexpr (requires { P::unit; })
        return p.numerical_value_in(unit_type<P::unit>{});
    else
        return (p);
}
real square(const real& x) { return x * x; }

// exp, log and sqrt of a + b·B with B² = −1: complex numbers, on the blade e1 e2
template <key Outs>
void complex(const char* notch, std::uint64_t seed, long n) {
    using part = id<"[-3..3] 1/1048576">;
    using Out  = id<Outs>;
    constexpr auto blade = e1 * e2;
    using C    = multivector<Out, id<quantity_key<blade, Out>>>;
    std::mt19937_64 g{seed};
    tally           e, l, s;
    for (long i = 0; i < n; ++i) {
        const part a = random<part>(g), b = random<part>(g);
        const auto z = a + b * blade;
        const real x = exact(a), y = exact(b);
        const auto parts = [&](const auto& r, const real& re, const real& im, tally& t, const char* fn) {
            if (!has(r))
                return;
            const bool ok = selected<Out>(number(std::get<0>(value(r).parts())), re, t);
            if (!(selected<Out>(number(std::get<1>(value(r).parts())), im, t) && ok) && t.Wrong < 4)
                mpfr_printf("  %s of %.20Rg + %.20Rg B\n", fn, x.V, y.V);
        };
        const real size = call(mpfr_exp, x);
        parts(math::exp<C>(z), size * call(mpfr_cos, y), size * call(mpfr_sin, y), e, "exp");
        if (a == 0 && b == 0)
            continue;
        const real r2 = square(x) + square(y), r = root(r2);
        real       angle;
        mpfr_atan2(angle.V, y.V, x.V, MPFR_RNDN);
        if (!(b == 0 && a < 0)) { // log and sqrt have a cut there
            parts(math::log<C>(z), call(mpfr_log, r2) * real{0.5}, angle, l, "log");
            // the smaller part as y/(2·the larger): nothing cancels
            const bool right = mpfr_sgn(x.V) >= 0;
            const real big   = root((r + (right ? x : real{0} - x)) * real{0.5});
            const real small = y / (big + big);
            const bool down  = mpfr_sgn(y.V) < 0;
            parts(math::sqrt<C>(z), right ? big : (down ? real{0} - small : small),
                  right ? small : (down ? real{0} - big : big), s, "sqrt");
        }
    }
    report(std::string{"complex exp"} + notch, e);
    report(std::string{"complex log"} + notch, l);
    report(std::string{"complex sqrt"} + notch, s);
}

// exp of a scalar and a bivector of G(3,0), a quaternion: e^a (cos θ + y sin θ/θ), θ = |y|
template <key Outs>
void quaternion(const char* notch, std::uint64_t seed, long n) {
    using part = id<"[-2..2] 1/65536">;
    using Out  = id<Outs>;
    constexpr auto i = e1 * e2;
    constexpr auto j = e1 * e3;
    constexpr auto k = e2 * e3;
    using Q = multivector<Out, id<quantity_key<i, Out>>, id<quantity_key<j, Out>>, id<quantity_key<k, Out>>>;
    std::mt19937_64 g{seed};
    tally           t;
    for (long m = 0; m < n; ++m) {
        const part a = random<part>(g), b = random<part>(g), c = random<part>(g), d = random<part>(g);
        const auto z = a + b * i + c * j + d * k;
        const real x = exact(a), y1 = exact(b), y2 = exact(c), y3 = exact(d);
        const real angle = root(square(y1) + square(y2) + square(y3));
        const real size  = call(mpfr_exp, x);
        const real by    = mpfr_zero_p(angle.V) ? size : size * call(mpfr_sin, angle) / angle;
        const auto r     = math::exp<Q>(z);
        if (!has(r))
            continue;
        const auto& v  = value(r);
        bool        ok = selected<Out>(number(std::get<0>(v.parts())), size * call(mpfr_cos, angle), t);
        ok             = selected<Out>(number(std::get<1>(v.parts())), by * y1, t) && ok;
        ok             = selected<Out>(number(std::get<2>(v.parts())), by * y2, t) && ok;
        ok             = selected<Out>(number(std::get<3>(v.parts())), by * y3, t) && ok;
        if (!ok && t.Wrong < 4)
            mpfr_printf("  exp of %.12Rg, %.12Rg, %.12Rg, %.12Rg\n", x.V, y1.V, y2.V, y3.V);
    }
    report(std::string{"quaternion exp"} + notch, t);
}

// exp of a + b·e1, e1² = +1: e^a (cosh b + e1 sinh b)
template <key Outs>
void hyperbolic(const char* notch, std::uint64_t seed, long n) {
    using part = id<"[-3..3] 1/1048576">;
    using Out  = id<Outs>;
    using H    = multivector<Out, id<quantity_key<e1, Out>>>;
    std::mt19937_64 g{seed};
    tally           t;
    for (long m = 0; m < n; ++m) {
        const part a = random<part>(g), b = random<part>(g);
        const real x = exact(a), y = exact(b), size = call(mpfr_exp, x);
        const auto r = math::exp<H>(a + b * e1);
        if (!has(r))
            continue;
        const bool ok = selected<Out>(number(std::get<0>(value(r).parts())), size * call(mpfr_cosh, y), t);
        if (!(selected<Out>(number(std::get<1>(value(r).parts())), size * call(mpfr_sinh, y), t) && ok) && t.Wrong < 4)
            mpfr_printf("  exp of %.20Rg + %.20Rg e1\n", x.V, y.V);
    }
    report(std::string{"hyperbolic exp"} + notch, t);
}

// ---- levels ----
template <key Level, int PerDecade>
void levels(const char* name, std::uint64_t seed, long n) {
    using L     = id<Level>;
    using ratio = id<"(0..1024] 0x1p-40 round_half_away">;
    using LN    = typename L::rep;
    std::mt19937_64 g{seed};
    tally           up, down;
    const real      ten{PerDecade}, base{10};
    for (long m = 0; m < n; ++m) {
        const ratio r = random<ratio>(g);
        if (const auto l = to_level<L>(r); has(l))
            selected<LN>(number(value(l)), ten * call(mpfr_log10, exact(r)), up);
        const LN   v = random<LN>(g);
        const L    x{v, unit_type<L::unit>{}};
        real       p;
        const real e = exact(v) / ten;
        mpfr_pow(p.V, base.V, e.V, MPFR_RNDN);
        if (const auto o = to_linear<ratio>(x); has(o))
            selected<ratio>(value(o), p, down);
    }
    report(std::string{"to_level, "} + name, up);
    report(std::string{"to_linear, "} + name, down);
}

template <key Level>
void sums(const char* name, std::uint64_t seed, long n) {
    using L  = id<Level>;
    using LN = typename L::rep;
    std::mt19937_64 g{seed};
    tally           t;
    const real      ten{10};
    for (long m = 0; m < n; ++m) {
        const LN   a = random<LN>(g), b = random<LN>(g);
        const auto r = power_sum<L>(L{a, unit_type<L::unit>{}}, L{b, unit_type<L::unit>{}});
        if (!has(r))
            continue;
        real pa, pb;
        const real ea = exact(a) / ten, eb = exact(b) / ten;
        mpfr_pow(pa.V, ten.V, ea.V, MPFR_RNDN);
        mpfr_pow(pb.V, ten.V, eb.V, MPFR_RNDN);
        if (!selected<LN>(number(value(r)), ten * call(mpfr_log10, pa + pb), t) && t.Wrong < 4)
            mpfr_printf("  power_sum of %.12Rg and %.12Rg\n", exact(a).V, exact(b).V);
    }
    report(std::string{"power_sum, "} + name, t);
}

// ---- wide_int against GMP ----
struct integer {
    mpz_t V;
    integer() { mpz_init(V); }
    integer(const integer&)            = delete;
    integer& operator=(const integer&) = delete;
    ~integer() { mpz_clear(V); }
};
template <std::size_t N, bool S>
void set(integer& z, const wide_int<N, S>& a) {
    mpz_import(z.V, N, -1, 8, 0, 0, a.Word);
    if (S && a.negative()) {
        integer m;
        mpz_ui_pow_ui(m.V, 2, 64 * N);
        mpz_sub(z.V, z.V, m.V);
    }
}
// z modulo 2^(64·N), as a wide_int
template <std::size_t N, bool S>
bool same(const wide_int<N, S>& a, const integer& z) {
    integer m, w, v;
    mpz_ui_pow_ui(m.V, 2, 64 * N);
    mpz_fdiv_r(w.V, z.V, m.V);
    mpz_import(v.V, N, -1, 8, 0, 0, a.Word);
    return mpz_cmp(w.V, v.V) == 0;
}
template <std::size_t N, bool S>
void integers(const char* name, std::uint64_t seed, long n) {
    using W = wide_int<N, S>;
    std::mt19937_64 g{seed};
    tally           t;
    const auto      any = [&] {
        W a;
        for (auto& w : a.Word)
            w = g();
        // short ones, and limbs of all zeros or ones, where carries run
        const auto kind = g() % 6;
        if (kind == 0)
            a = a >> static_cast<int>(g() % (64 * N));
        else if (kind == 1)
            for (auto& w : a.Word)
                w = g() % 2 ? 0 : ~std::uint64_t{0};
        return a;
    };
    const auto check = [&](bool ok, const char* what) {
        ++t.Checked;
        if (!ok && ++t.Wrong < 6)
            std::printf("  %s: %s\n", name, what);
    };
    integer x, y, z, q, r;
    for (long m = 0; m < n; ++m) {
        const W a = any(), b = any();
        set(x, a);
        set(y, b);
        mpz_add(z.V, x.V, y.V);
        check(same(a + b, z), "+");
        mpz_sub(z.V, x.V, y.V);
        check(same(a - b, z), "-");
        mpz_mul(z.V, x.V, y.V);
        check(same(a * b, z), "*");
        mpz_neg(z.V, x.V);
        check(same(-a, z), "negation");
        if (!b.is_zero()) {
            mpz_tdiv_qr(q.V, r.V, x.V, y.V);
            check(same(a / b, q), "/");
            check(same(a % b, r), "%");
        }
        const auto s = g() % (64 * N);
        mpz_mul_2exp(z.V, x.V, s);
        check(same(a << static_cast<int>(s), z), "<<");
        mpz_fdiv_q_2exp(z.V, x.V, s);
        check(same(a >> static_cast<int>(s), z), ">>");
        check((a < b) == (mpz_cmp(x.V, y.V) < 0) && (a == b) == (mpz_cmp(x.V, y.V) == 0), "comparison");
        real d;
        mpfr_set_z(d.V, x.V, MPFR_RNDN);
        check(static_cast<double>(a) == mpfr_get_d(d.V, MPFR_RNDN), "double");
    }
    report(name, t);
}
} // namespace

int main(int argc, char** argv) {
    const std::uint64_t seed = argc > 1 ? std::strtoull(argv[1], nullptr, 0) : std::random_device{}();
    const long          n    = argc > 2 ? std::strtol(argv[2], nullptr, 0) : 20000;
    std::printf("seed %llu, %ld inputs per case\n", static_cast<unsigned long long>(seed), n);

#if LIBQ_MPFR_PART == 0 || LIBQ_MPFR_PART == 1
    integers<2, false>("wide_int, 128 bits", seed, n);
    integers<2, true>("wide_int, 128 bits signed", seed, n);
    integers<3, true>("wide_int, 192 bits signed", seed, n);
    integers<5, false>("wide_int, 320 bits", seed, n);
    integers<8, true>("wide_int, 512 bits signed", seed, n);

    levels<"[-80..60] 1/10 [dB]{power_level} round_half_away", 10>("power, 0.1 dB", seed, n);
    levels<"[-80..60] 1/1000 [dB]{field_level} round_half_away", 20>("field, 0.001 dB", seed, n);
    levels<"[-80..60] 0x1p-40 [dB]{power_level} round_floor", 10>("power, 2^-40 dB down", seed, n);
    sums<"[-80..80] 1/10 [dB]{power_level} round_half_away">("0.1 dB", seed, n);
    sums<"[-80..80] 0x1p-40 [dB]{power_level} round_half_even">("2^-40 dB", seed, n);
#endif
#if LIBQ_MPFR_PART == 0 || LIBQ_MPFR_PART == 2
    complex<"[-64..64] 1/1048576 round_half_away">(" onto 2^-20", seed, n);
    complex<"[-64..64] 0x1p-48 round_half_away">(" onto 2^-48", seed, n);
    complex<"[-64..64] 1/1000 round_floor">(" onto 1/1000 down", seed, n);
#endif
#if LIBQ_MPFR_PART == 0 || LIBQ_MPFR_PART == 3
    quaternion<"[-32..32] 1/1048576 round_half_away">(" onto 2^-20", seed, n);
    quaternion<"[-32..32] 0x1p-48 round_ceil">(" onto 2^-48 up", seed, n);
    hyperbolic<"[-1024..1024] 1/1048576 round_half_away">(" onto 2^-20", seed, n);
    hyperbolic<"[-1024..1024] 0x1p-44 round_half_away">(" onto 2^-44", seed, n);
#endif
#if LIBQ_MPFR_PART == 0 || LIBQ_MPFR_PART == 4
    scalars<round_half_away>(seed, n);
#endif
#if LIBQ_MPFR_PART == 0 || LIBQ_MPFR_PART == 5
    scalars<round_floor>(seed, n);
#endif

    std::printf("%ld checked, %ld on a boundary, %ld wrong (seed %llu)\n", total, total_open, total_wrong,
                static_cast<unsigned long long>(seed));
    mpfr_free_cache();
    return total_wrong != 0;
}
