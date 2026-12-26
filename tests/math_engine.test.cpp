// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The math engine: fixed-point helpers, constants at any precision, the
// decision step, the double and dd kernels with their proved bounds, the
// minimax fits, and golden values pinned for determinism.

#include <q/id.hpp>
#include <q/id/casts.hpp>
#include <q/id/detail/numbers.hpp>
#include <q/id/detail/rational.hpp>
#include <q/id/formats.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/math.hpp>
#include <q/math/detail/adaptive.hpp>
#include <q/math/detail/entry.hpp>

#include <gtest/gtest.h>

#include <algorithm>
#include <cmath>
#include <compare>
#include <cstdint>
#include <functional>
#include <limits>
#include <random>
#if __has_include(<stdfloat>) // (libc++ 21 has none)
#include <stdfloat>
#endif
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "dd_tables.hpp"
#include "support.hpp"

// The adaptive math engine: fixed-point helpers, constants at any precision,
// and the decision step that rounds a result onto the output grid correctly.
namespace math_adaptive_tests {
using namespace q;
using namespace q::formats;

namespace engine = q::math::detail::engine;
using detail::wide_rational;
using detail::wide_sint;
using std::uint64_t;

namespace {
// {0, 1} in eighths, rounded to nearest / floor / ceil.
using eighths       = id<"[0..1] 1/8 round_half_away">;
using eighths_floor = id<"[0..1] 1/8 round_floor">;
using eighths_ceil  = id<"[0..1] 1/8 round_ceil">;
using eighths_clamp = id<"[0..1] 1/8 round_half_away|clamp">;
// A notch that is not a power of two, and an offset Lower.
using sevenths = id<"[-6/7..15/7] 3/7 round_half_away">;

template <std::size_t K>
constexpr wide_sint<K> hex2(std::uint64_t hi, std::uint64_t lo) {
    return (wide_sint<K>{hi} << 64) | wide_sint<K>{lo};
}

// Value v (a rational) as an approx at scale 2^W with error e units.
template <int W>
constexpr engine::approx<4> approx_of(rational v, std::uint64_t e) {
    return {engine::to_q<W, 4>(detail::exact_of(v)), W, e};
}
} // namespace

TEST(MathAdaptiveTest, constants) {
    // floor(π·2^128) and floor(ln 2·2^128) are 0x3243f6a8885a308d313198a2e03707344
    // and 0xb17217f7d1cf79abc9e3b39803f2f6af; each constant is within one unit.
    constexpr auto pi  = engine::pi_q<128>;
    constexpr auto ln2 = engine::ln2_q<128>;
    using P            = std::remove_cvref_t<decltype(pi)>;
    using L            = std::remove_cvref_t<decltype(ln2)>;
    const P pi_ref     = (P{3} << 128) | hex2<engine::limbs_of<P>>(0x243f6a8885a308d3ULL, 0x13198a2e03707344ULL);
    const L ln2_ref    = hex2<engine::limbs_of<L>>(0xb17217f7d1cf79abULL, 0xc9e3b39803f2f6afULL);
    const P dp         = pi - pi_ref;
    const L dl         = ln2 - ln2_ref;
    EXPECT_TRUE(P{-1} <= dp && dp <= P{1});
    EXPECT_TRUE(L{-1} <= dl && dl <= L{1});
    // At 64 bits.
    static_assert(static_cast<std::uint64_t>(engine::ln2_q<64>) - 0xb17217f7d1cf79abULL <= 1);
}

TEST(MathAdaptiveTest, fixed_point_helpers) {
    using W4 = wide_sint<4>;
    // 1/3 at scale 2^10: 341.33 → 341; −2/3 → −683 (half away from zero).
    static_assert(engine::to_q<10, 4>(detail::exact_of(rational{1, 3})) == W4{341});
    static_assert(engine::to_q<10, 4>(detail::exact_of(rational{-2, 3})) == W4{-683});
    // 5/2 at scale 2^-1: 1.25 → 1.
    static_assert(engine::to_q<-1, 4>(detail::exact_of(rational{5, 2})) == W4{1});
    static_assert(engine::floor_log2(detail::exact_of(rational{1, 3})) == -2);
    static_assert(engine::floor_log2(detail::exact_of(rational{8})) == 3);
    static_assert(engine::floor_log2(detail::exact_of(rational{-9, 1})) == 3);
    static_assert(engine::floor_log2(detail::exact_of(rational{1, 1024})) == -10);
    // Products and quotients at scale 2^8: 1.5·2.25 = 3.375, 1/3 = 0.33…
    static_assert(engine::mul_q(W4{384}, W4{576}, 8) == W4{864});
    static_assert(engine::div_q(W4{256}, W4{768}, 8) == W4{85});
    static_assert(engine::round_shift(W4{-6}, 2) == W4{-2}); // −1.5 → −2
    static_assert(engine::round_shift(W4{5}, 1) == W4{3});   // 2.5 → 3
}

namespace {
// A value of magnitude below 2^(S − 6)·num at scale S: random, some of them tiny, and the ends.
template <int S, std::size_t K>
wide_sint<K> fixed_sample(std::mt19937_64& g, int num, int i, bool sign) {
    using I = wide_sint<K>;
    const I lim{I{num} << (S - 6)};
    I       v{0};
    if (i == 1)
        v = lim - I{1};
    else if (i == 2)
        v = I{1};
    else if (i > 2) {
        for (int k = 0; 64 * k < S; ++k)
            v = v + (I{static_cast<std::int64_t>(g() >> 1)} << (64 * k));
        v = (i % 5 == 0 ? v >> static_cast<int>(g() % static_cast<unsigned>(S)) : v) % lim;
    }
    return sign && (g() & 1u) != 0 ? -v : v;
}

// The series as their definition: Σ ±c_k x^k on signed values, each product mul_q's.
template <engine::series Kind, int S, bool Alternate, std::size_t K>
wide_sint<K> horner_by_definition(const wide_sint<K>& x) {
    using I             = wide_sint<K>;
    constexpr auto& c   = engine::series_coef<Kind, S>;
    constexpr bool  alt = Alternate || Kind == engine::series::sin || Kind == engine::series::cos ||
                         Kind == engine::series::log1p;
    I p{0};
    for (std::size_t k = c.size(); k-- > 0;) {
        const I ck{static_cast<I>(c[k])};
        p = (alt && k % 2 != 0 ? -ck : ck) + engine::mul_q(p, x, S);
    }
    return p;
}

template <int S, int Extra>
void series_match_their_definition() {
    using engine::series;
    constexpr std::size_t K = engine::limbs_of<engine::fixed_t<S + 2 + Extra>>;
    std::mt19937_64       g{S};
    for (int i = 0; i < 2000; ++i) {
        // Arguments of each series' range, as 64ths, of both signs.
        const auto r = fixed_sample<S, K>(g, 23, i, true), z = fixed_sample<S, K>(g, 41, i, true);
        const auto h = fixed_sample<S, K>(g, 9, i, false), u = fixed_sample<S, K>(g, 2, i, true);
        const auto a = fixed_sample<S, K>(g, 127, i, true), x = fixed_sample<S, K>(g, 64, i, true);
        ASSERT_EQ((engine::horner<series::exp, S, false>(r)), (horner_by_definition<series::exp, S, false>(r)));
        ASSERT_EQ((engine::horner<series::sin, S, false>(z)), (horner_by_definition<series::sin, S, false>(z)));
        ASSERT_EQ((engine::horner<series::cos, S, false>(z)), (horner_by_definition<series::cos, S, false>(z)));
        ASSERT_EQ((engine::horner<series::sinh, S, false>(h)), (horner_by_definition<series::sinh, S, false>(h)));
        ASSERT_EQ((engine::horner<series::cosh, S, false>(h)), (horner_by_definition<series::cosh, S, false>(h)));
        ASSERT_EQ((engine::horner<series::atanh, S, true>(h)), (horner_by_definition<series::atanh, S, true>(h)));
        ASSERT_EQ((engine::horner<series::log1p, S, false>(u)), (horner_by_definition<series::log1p, S, false>(u)));
        ASSERT_EQ((engine::mul_unit<S>(a, x)), (engine::mul_q(a, x, S)));
    }
}

// atan of the fraction n/d at scale S lies within its bound of the same at scale S + 64.
template <int S>
void atan_within_its_bound() {
    constexpr std::size_t K = engine::limbs_of<engine::fixed_t<S + 64 + 3>>;
    std::mt19937_64       g{S};
    for (int i = 0; i < 2000; ++i) {
        // Wide and narrow terms, |x| on both sides of 1, the 8ths and their midpoints.
        const int          nb = static_cast<int>(g() % 62), db = static_cast<int>(g() % 62);
        const std::int64_t n = i < 64 ? i - 32 : static_cast<std::int64_t>(g() >> 1) >> nb;
        const std::int64_t d = i < 64 ? 16 : (static_cast<std::int64_t>(g() >> 1) >> db) + 1;
        const wide_rational<1> x{wide_sint<1>{g() & 1u ? -n : n}, wide_sint<1>{d}};
        const auto             a = engine::atan_exact<S, K>(x);
        const auto             b = engine::atan_exact<S + 64, K>(x);
        const auto             e = abs((a.Value << 64) - b.Value);
        ASSERT_TRUE(e <= (wide_sint<K>{a.Error} << 64) + wide_sint<K>{b.Error}) << n << '/' << d;
    }
}
} // namespace

TEST(MathAdaptiveTest, series_match_their_definition) {
    series_match_their_definition<40, 0>();   // one limb
    series_match_their_definition<61, 10>();  // one limb, in a two-limb word
    series_match_their_definition<64, 0>();   // the limb's edge
    series_match_their_definition<84, 0>();   // two limbs
    series_match_their_definition<84, 60>();  // two limbs, in a three-limb word
    series_match_their_definition<125, 0>();  // two limbs, full
    series_match_their_definition<200, 0>();  // four limbs
}

TEST(MathAdaptiveTest, atan_of_a_fraction_lies_within_its_bound) {
    atan_within_its_bound<30>();
    atan_within_its_bound<64>();
    atan_within_its_bound<100>();
}

TEST(MathAdaptiveTest, output_precision) {
    static_assert(engine::out_bits<eighths> == 5);  // conservative: 2^-5 ≤ 1/16
    static_assert(engine::out_bits<sevenths> == 3); // 2^-3 ≤ 3/14
    static_assert(engine::mag_bits<eighths> >= 1);
}

TEST(MathAdaptiveTest, decide_rounds_when_the_interval_is_inside_one_slot) {
    // 0.3 ± 2^-20 → nearest eighth is 2/8.
    constexpr auto a = approx_of<30>(rational{3, 10}, 1024);
    constexpr auto d = engine::decide<eighths>(a);
    static_assert(d.Decided);
    EXPECT_EQ(engine::store<eighths>(d.Index), eighths{0.25});
    // Floor and ceil of 0.3: 2/8 and 3/8.
    EXPECT_EQ(engine::store<eighths_floor>(engine::decide<eighths_floor>(a).Index), eighths_floor{0.25});
    EXPECT_EQ(engine::store<eighths_ceil>(engine::decide<eighths_ceil>(a).Index), eighths_ceil{0.375});
    // 0.5 on multiples of 3/7: nearest is 3/7.
    constexpr auto s = engine::decide<sevenths>(approx_of<30>(rational{1, 2}, 4));
    static_assert(s.Decided);
    EXPECT_EQ(engine::store<sevenths>(s.Index), (sevenths{rational{3, 7}}));
}

TEST(MathAdaptiveTest, decide_refuses_an_interval_across_a_boundary) {
    // 1/16 is a tie between 0 and 1/8: any error straddles it.
    static_assert(!engine::decide<eighths>(approx_of<30>(rational{1, 16}, 1)).Decided);
    // Exact (error 0) ties round by the mode: half away from zero → 1/8.
    constexpr auto t = engine::decide<eighths>(approx_of<30>(rational{1, 16}, 0));
    static_assert(t.Decided);
    EXPECT_EQ(engine::store<eighths>(t.Index), eighths{0.125});
    // For floor, the boundary is the grid point itself.
    static_assert(!engine::decide<eighths_floor>(approx_of<30>(rational{1, 8}, 1)).Decided);
    static_assert(engine::decide<eighths_floor>(approx_of<30>(rational{1, 16}, 1)).Decided);
}

TEST(MathAdaptiveTest, store_out_of_range_runs_the_policy) {
    // 1.3 rounds to 10/8, past Upper: a clamp grid saturates.
    constexpr auto d = engine::decide<eighths_clamp>(approx_of<30>(rational{13, 10}, 1));
    static_assert(d.Decided);
    EXPECT_EQ(engine::store<eighths_clamp>(d.Index), eighths_clamp{1});
    // The default checked policy reports it.
    EXPECT_DEATH((void)engine::store<eighths>(engine::decide<eighths>(approx_of<30>(rational{13, 10}, 1)).Index),
                 "libq");
}

namespace {
// A core whose error shrinks with W: 1/16 + 2^-40 approximated to ±2^-(W−2).
// At W ≤ 40 the interval contains the tie 1/16; past it the result decides.
struct near_tie {
    mutable int Runs = 0;
    template <int W>
    constexpr engine::approx<8> run() const {
        ++Runs;
        const auto v = detail::exact_of<8>(rational{1, 16}) + wide_rational<8>{wide_sint<8>{1}, wide_sint<8>{1} << 40};
        return {engine::to_q<W, 8>(v), W, 4};
    }
};
} // namespace

TEST(MathAdaptiveTest, evaluate_escalates_until_decided) {
    near_tie   core;
    const auto r = engine::evaluate<eighths, 24>(core);
    EXPECT_EQ(r, eighths{0.125});
    EXPECT_EQ(core.Runs, 2); // undecided at W = 24, decided at 48
}

//---------------------------------------------------------------------------
// Correct rounding against long double <cmath>: every sampled result must be
// the nearest grid point (or the floor point, for round_floor). Results within
// a hair of a rounding boundary are skipped (long double cannot tell).
//---------------------------------------------------------------------------

namespace {
namespace am = q::math;
using ld     = long double;

template <typename Out>
ld notch_ld() {
    return static_cast<ld>(static_cast<double>(detail::to_rational(notch_of<Out>)));
}

// Checks fn(x) == the rounding of ref(x) onto Out for every In slot in
// [Lo, Hi] (stepping `stride` slots); returns the number of mismatches.
template <typename Out, typename In, typename Fn, typename Ref>
int check_rounding(Fn fn, Ref ref, int stride = 1) {
    const ld       n          = notch_ld<Out>();
    constexpr bool floor_mode = detail::rounding_of(policy_of<Out>) == detail::round_mode::floor;
    int            bad        = 0;
    const auto     count      = static_cast<long long>(grid_of<In>.step_count());
    for (long long i = 0; i <= count; i += stride) {
        const In x    = In::from_raw(detail::raw_from_offset<In>(static_cast<std::uint64_t>(i)), unsafe);
        const ld xv   = static_cast<ld>(to<double>(x));
        const ld want = ref(xv);
        const ld got  = static_cast<ld>(to<double>(fn(x)));
        const ld tol  = 1e-15L * (std::fabs(want) > 1 ? std::fabs(want) : 1);
        ld       k    = want / n;
        if (floor_mode) {
            const ld frac = k - std::floor(k);
            if (frac * n < tol || (1 - frac) * n < tol)
                continue; // too close to a grid point
            if (!(got <= want && want < got + n)) {
                if (bad++ < 5)
                    ADD_FAILURE() << "x=" << static_cast<double>(xv) << " got " << static_cast<double>(got)
                                  << " want floor of " << static_cast<double>(want);
            }
        } else {
            const ld frac = k - std::floor(k);
            if (std::fabs(frac - 0.5L) * n < tol)
                continue; // too close to a tie
            if (!(std::fabs(got - want) <= n / 2)) {
                if (bad++ < 5)
                    ADD_FAILURE() << "x=" << static_cast<double>(xv) << " got " << static_cast<double>(got) << " want "
                                  << static_cast<double>(want);
            }
        }
    }
    return bad;
}

using sym4       = id<"[-4..4] 1/512 round_half_away">;
using pos64      = id<"[1/64..64] 1/64 round_half_away">;
using unit_value = id<"[-1..1] 1/1024 round_half_away">;
using open1      = id<"[-1023/1024..1023/1024] 1/1024 round_half_away">;
using ge1        = id<"[1..64] 1/64 round_half_away">;
using tan_in     = id<"[-3/2..3/2] 1/512 round_half_away">;
using out20      = id<key{grid{{-64, 64}, rational{1, 1 << 20}}, round_half_away}>;
using out20f     = id<key{grid{{-64, 64}, rational{1, 1 << 20}}, round_floor}>;
using outdec     = id<"[-64..64] 1/1000 round_half_away">;
using out40      = id<key{grid{{-64, 64}, rational{1, std::uint64_t{1} << 40}}, round_half_away}>;
using wide20     = id<key{grid{{-1024, 1024}, rational{1, 1 << 20}}, round_half_away}>;
} // namespace

TEST(MathAdaptiveTest, exp_family_rounds_correctly) {
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::exp<out20>(x); }, [](ld v) { return std::exp(v); })), 0);
    EXPECT_EQ(
        (check_rounding<out20f, sym4>([](sym4 x) { return am::exp<out20f>(x); }, [](ld v) { return std::exp(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<outdec, sym4>([](sym4 x) { return am::exp<outdec>(x); }, [](ld v) { return std::exp(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out40, sym4>([](sym4 x) { return am::exp<out40>(x); }, [](ld v) { return std::exp(v); }, 7)),
        0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::exp2<out20>(x); }, [](ld v) { return std::exp2(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::sinh<out20>(x); }, [](ld v) { return std::sinh(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::cosh<out20>(x); }, [](ld v) { return std::cosh(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::tanh<out20>(x); }, [](ld v) { return std::tanh(v); })),
        0);
}

TEST(MathAdaptiveTest, log_family_rounds_correctly) {
    EXPECT_EQ(
        (check_rounding<out20, pos64>([](pos64 x) { return am::log<out20>(x); }, [](ld v) { return std::log(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out20f, pos64>([](pos64 x) { return am::log<out20f>(x); }, [](ld v) { return std::log(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out20, pos64>([](pos64 x) { return am::log2<out20>(x); }, [](ld v) { return std::log2(v); })),
        0);
    EXPECT_EQ((check_rounding<out20, pos64>([](pos64 x) { return am::log10<out20>(x); },
                                            [](ld v) { return std::log10(v); })),
              0);
    EXPECT_EQ(
        (check_rounding<out40, pos64>([](pos64 x) { return am::log<out40>(x); }, [](ld v) { return std::log(v); }, 3)),
        0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::asinh<out20>(x); }, [](ld v) { return std::asinh(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out20, ge1>([](ge1 x) { return am::acosh<out20>(x); }, [](ld v) { return std::acosh(v); })),
        0);
    EXPECT_EQ((check_rounding<out20, open1>([](open1 x) { return am::atanh<out20>(x); },
                                            [](ld v) { return std::atanh(v); })),
              0);
}

TEST(MathAdaptiveTest, roots_round_correctly) {
    EXPECT_EQ(
        (check_rounding<out20, pos64>([](pos64 x) { return am::sqrt<out20>(x); }, [](ld v) { return std::sqrt(v); })),
        0);
    EXPECT_EQ((check_rounding<out20f, pos64>([](pos64 x) { return am::sqrt<out20f>(x); },
                                             [](ld v) { return std::sqrt(v); })),
              0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::cbrt<out20>(x); }, [](ld v) { return std::cbrt(v); })),
        0);
    // (sqrt of a grid that reaches below 0 is a compile error: fail/sqrt_domain.)
    // Exact roots of rationals, including ties: √(1/4) = 1/2 exactly.
    using quarters = id<"[0..4] 1/4 round_half_away">;
    using halves   = id<"[0..4] 1/2 round_floor">;
    EXPECT_EQ(am::sqrt<halves>(quarters{0.25}), halves{0.5});
    EXPECT_EQ(am::sqrt<halves>(quarters{2.25}), halves{1.5});
}

TEST(MathAdaptiveTest, trig_rounds_correctly) {
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::sin<out20>(x); }, [](ld v) { return std::sin(v); })), 0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::cos<out20>(x); }, [](ld v) { return std::cos(v); })), 0);
    EXPECT_EQ(
        (check_rounding<out20f, sym4>([](sym4 x) { return am::cos<out20f>(x); }, [](ld v) { return std::cos(v); })),
        0);
    EXPECT_EQ(
        (check_rounding<out40, sym4>([](sym4 x) { return am::sin<out40>(x); }, [](ld v) { return std::sin(v); }, 5)),
        0);
    EXPECT_EQ((check_rounding<wide20, tan_in>([](tan_in x) { return am::tan<wide20>(x); },
                                              [](ld v) { return std::tan(v); })),
              0);
    EXPECT_EQ(
        (check_rounding<out20, sym4>([](sym4 x) { return am::atan<out20>(x); }, [](ld v) { return std::atan(v); })),
        0);
    EXPECT_EQ((check_rounding<out20, unit_value>([](unit_value x) { return am::asin<out20>(x); },
                                                 [](ld v) { return std::asin(v); })),
              0);
    EXPECT_EQ((check_rounding<out20, unit_value>([](unit_value x) { return am::acos<out20>(x); },
                                                 [](ld v) { return std::acos(v); })),
              0);
}

TEST(MathAdaptiveTest, two_argument_functions_round_correctly) {
    const ld n   = notch_ld<out20>();
    int      bad = 0;
    for (int i = -32; i <= 32; ++i)
        for (int j = -32; j <= 32; ++j) {
            const sym4 y = test::store<sym4>(i / 8.0), x = test::store<sym4>(j / 8.0);
            const ld   a = std::atan2(static_cast<ld>(i) / 8, static_cast<ld>(j) / 8);
            const ld   h = std::hypot(static_cast<ld>(i) / 8, static_cast<ld>(j) / 8);
            if (std::fabs(to<double>(am::atan2<out20>(y, x)) - a) > n / 2)
                ++bad;
            if (std::fabs(to<double>(am::hypot<out20>(x, y)) - h) > n / 2)
                ++bad;
        }
    EXPECT_EQ(bad, 0);
    using base = id<"[1/16..8] 1/16 round_half_away">;
    using expo = id<"[-3..3] 1/8 round_half_away">;
    for (int i = 1; i <= 128; i += 3)
        for (int j = -24; j <= 24; ++j) {
            const ld   want = std::pow(static_cast<ld>(i) / 16, static_cast<ld>(j) / 8);
            const auto r    = test::reported(
                [&] { return am::pow<wide20>(test::store<base>(i / 16.0), test::store<expo>(j / 8.0)); });
            if (want > 1024.5L) {
                EXPECT_FALSE(r.has_value());
                continue;
            }
            ASSERT_TRUE(r.has_value()) << i << " " << j;
            const ld frac = want / n - std::floor(want / n);
            if (std::fabs(frac - 0.5L) * n < 1e-15L * want)
                continue;
            if (std::fabs(to<double>(*r) - want) > n / 2)
                ++bad;
        }
    EXPECT_EQ(bad, 0);
    // Exact powers, including ties on the output grid.
    using halves = id<"[0..64] 1/2 round_half_away">;
    EXPECT_EQ(am::pow<halves>(base{1.5}, expo{2}), halves{2.5}); // 2.25 → 2.5 (half away)
    EXPECT_EQ((am::pow_base<10, out20>(expo{1})), out20{10});
    EXPECT_EQ((am::pow_base<2, out20>(expo{-3})), out20{0.125});
    EXPECT_EQ((am::pow_base<10, out20>(expo{-1})), (out20{rational{1, 10}}));                  // 1/10 rounded
    EXPECT_FALSE(test::reported([] { return am::pow<out20>(base{8}, expo{3}); }).has_value()); // 512: past 64
}

//---------------------------------------------------------------------------
// Grids past 64 bits: fine notches and huge inputs. The expected raws
// come from an exact integer computation at 600 bits.
//---------------------------------------------------------------------------
namespace {
using detail::big_int;

consteval big_int pow2(int k) { return big_int{1} << k; }
consteval big_int from_limbs(std::initializer_list<std::uint64_t> hi_to_lo) {
    big_int v{0};
    for (std::uint64_t l : hi_to_lo)
        v = (v << 64) + big_int{l};
    return v;
}

using fine_in  = id<key{grid{{0, 1}, grid_number{big_int{1}, pow2(80)}}, round_half_away}>;
using fine_out = id<key{grid{{-1, 1}, grid_number{big_int{1}, pow2(100)}}, round_half_away}>;
using fine_pos = id<key{grid{{0, 4}, grid_number{big_int{1}, pow2(100)}}, round_half_away}>;
using huge_in  = id<key{grid{1, grid_number{pow2(300)}}, round_half_away}>;
using log_out  = id<key{grid{{0, 256}, grid_number{big_int{1}, pow2(64)}}, round_half_away}>;
using root_out = id<key{grid{0, grid_number{pow2(150)}}, round_floor}>;

// x = ⌊2^80/3⌋·2^-80.
constexpr fine_in third = fine_in::from_raw(static_cast<fine_in::raw_type>(pow2(80) / big_int{3}), unsafe);
} // namespace

TEST(MathAdaptiveTest, fine_grids_past_64_bits) {
    constexpr auto sin_raw = static_cast<fine_out::raw_type>(from_limbs({0x153c3081a2ULL, 0xa031ab144c43424bULL}));
    constexpr auto exp_raw = static_cast<fine_pos::raw_type>(from_limbs({0x16546db1baULL, 0x2d1310a7f6bf8106ULL}));
    EXPECT_EQ(am::sin<fine_out>(third).raw(), sin_raw);
    EXPECT_EQ((am::exp<fine_pos>(third).raw()), exp_raw);
}

TEST(MathAdaptiveTest, huge_inputs_past_64_bits) {
    // log(2^299 + 12345) on a 2^-64 grid.
    constexpr huge_in x       = huge_in::from_raw(static_cast<huge_in::raw_type>(pow2(299) + big_int{12344}), unsafe);
    constexpr auto    log_raw = static_cast<log_out::raw_type>(from_limbs({0xcfULL, 0x4041fe720d531ba5ULL}));
    EXPECT_EQ(am::log<log_out>(x).raw(), log_raw);
    // ⌊√(2^300 − 1)⌋ = 2^150 − 1.
    constexpr huge_in y        = huge_in::from_raw(static_cast<huge_in::raw_type>(pow2(300) - big_int{2}), unsafe);
    constexpr auto    root_raw = static_cast<root_out::raw_type>(pow2(150) - big_int{1});
    EXPECT_EQ(am::sqrt<root_out>(y).raw(), root_raw);
    // log2 of a power of two is exact: 2^299 → 299.
    constexpr huge_in p = huge_in::from_raw(static_cast<huge_in::raw_type>(pow2(299) - big_int{1}), unsafe);
    using log2_out      = id<key{grid{{0, 512}, grid_number{big_int{1}, pow2(64)}}, round_half_away}>;
    EXPECT_EQ(am::log2<log2_out>(p), log2_out{299});
}

TEST(MathAdaptiveTest, deduced_outputs_past_64_bits) {
    // log over [1, 2^300] in steps of 1: [0, ⌈300·ln 2⌉] = [0, 208].
    using L = decltype(am::log(huge_in{1}));
    static_assert(lower_of<L> == 0 && upper_of<L> == 208);
    // sqrt over [1, 2^300]: exact endpoints, [1, 2^150].
    using R = decltype(am::sqrt(huge_in{1}));
    static_assert(lower_of<R> == 1 && upper_of<R> == grid_number{pow2(150)});
    // sin on a 2^-80 grid keeps the notch: a wide output.
    using S = decltype(am::sin(third));
    static_assert(notch_of<S> == notch_of<fine_in>);
    EXPECT_EQ(am::sin(third), am::sin<S>(third));
}

TEST(MathAdaptiveTest, constant_evaluation) {
    // The engine is integer-only, so the same results are available at compile time.
    using quarters = id<"[0..4] 1/4 round_half_away">;
    using halves   = id<"[0..4] 1/2 round_floor">;
    static_assert(am::sqrt<halves>(quarters{2.25}) == halves{1.5});
    static_assert(am::exp<out20>(sym4{1}).raw() == out20{rational{2850325, 1 << 20}}.raw()); // e·2^20 = 2850325.0…
    static_assert(am::sin<out20>(sym4{0}) == out20{0});
    // An output up to 2^62 makes sinh's and cosh's error shifts reach 64 bits
    // (KMax + 4); they must stay defined, which constant evaluation checks.
    using big62 = id<key{grid{-(1LL << 62), 1LL << 62}, round_half_away}>;
    static_assert(am::sinh<big62>(sym4{rational{1, 2}}) == big62{1});
    static_assert(am::cosh<big62>(sym4{rational{1, 2}}) == big62{1});
    SUCCEED();
}

TEST(MathAdaptiveTest, deduced_outputs) {
    // exp over [-4, 4] in 1/512: [⌊e^-4·512⌋, ⌈e^4·512⌉]/512.
    using E = decltype(am::exp(sym4{0}));
    static_assert(lower_of<E> == rational{9, 512} && upper_of<E> == rational{27955, 512});
    static_assert(notch_of<E> == rational{1, 512});
    EXPECT_EQ(am::exp(sym4{1}), (am::exp<E>(sym4{1})));
    // acos over [-1, 1]: [0, ⌈π·1024⌉/1024], decreasing; acos(1) = 0 exactly.
    using A = decltype(am::acos(unit_value{0}));
    static_assert(lower_of<A> == 0 && upper_of<A> == rational{3217, 1024});
    // sqrt over [1/64, 64]: exact endpoints 1/8 and 8.
    using R = decltype(am::sqrt(pos64{1}));
    static_assert(lower_of<R> == rational{1, 8} && upper_of<R> == 8);
    // cosh over [-4, 4]: least value 1 at 0.
    using C = decltype(am::cosh(sym4{0}));
    static_assert(lower_of<C> == 1 && upper_of<C> == rational{13982, 512});
    // sin is [-1, 1]; atan2 is [-π, π] rounded out.
    static_assert(lower_of<decltype(am::sin(sym4{0}))> == -1);
    using T = decltype(am::atan2(out20{0}, out20{1}));
    static_assert(upper_of<T> == rational{3294199, 1 << 20} && lower_of<T> == -rational{3294199, 1 << 20});
    EXPECT_EQ(am::atan2(out20{1}, out20{-1}), (am::atan2<T>(out20{1}, out20{-1})));
    // tan is its range over the input's branch; pow over a positive base
    // the corners of the input rectangle: plain values, no expected.
    using Tn = decltype(am::tan(tan_in{1}));
    static_assert(!q::detail::expected_like<Tn>);
    static_assert(lower_of<Tn> == -upper_of<Tn> && upper_of<Tn> > 14 && upper_of<Tn> < 15);
    using base = id<"[1/2..4] 1/16 round_half_away">;
    using expo = id<"[-2..2] 1/4 round_half_away">;
    using P    = decltype(am::pow(base{1}, expo{1}));
    static_assert(lower_of<P> == rational{1, 16} && upper_of<P> == 16); // 4^-2 and 4^2 (1/2)^±2 inside
    EXPECT_EQ(am::pow(base{2}, expo{2}), P{4});
    EXPECT_EQ((am::pow_base<10>(expo{1})), (am::pow_base<10, decltype(am::pow_base<10>(expo{1}))>(expo{1})));
}

//---------------------------------------------------------------------------
// The exact integer roots: ⌊√n⌋ and ⌊∛n⌋ at every width, around perfect
// powers and on pseudo-random values of every bit width.
//---------------------------------------------------------------------------
namespace {
template <std::size_t K>
int root_failures() {
    using I    = detail::wide_sint<K>;
    using W    = detail::wide_sint<3 * K + 1>; // holds (r+1)³
    int  bad   = 0;
    auto check = [&](const I& n) {
        const W wn{n};
        const W r{engine::isqrt(n)}, c{engine::icbrt(n)};
        if (wn < r * r || !(wn < (r + W{1}) * (r + W{1})))
            ++bad;
        if (wn < c * c * c || !(wn < (c + W{1}) * (c + W{1}) * (c + W{1})))
            ++bad;
    };
    std::uint64_t state = 0x9E3779B97F4A7C15u;
    auto          next  = [&] {
        state = state * 6364136223846793005u + 1442695040888963407u;
        return state;
    };
    for (int bits = 1; bits < 64 * static_cast<int>(K); ++bits)
        for (int rep = 0; rep < 8; ++rep) {
            I v{0};
            for (std::size_t w = 0; w < K; ++w)
                v.Word[w] = next();
            v = v >> (64 * static_cast<int>(K) - bits); // bits ≤ the width, non-negative
            if (v.negative())
                v = -v;
            check(v);
            // Around a perfect square and a perfect cube.
            const I r = engine::isqrt(v), c = engine::icbrt(v);
            const I sq = r * r, cu = c * c * c;
            check(sq);
            check(sq + I{1});
            if (!sq.is_zero())
                check(sq - I{1});
            check(cu);
            check(cu + I{1});
            if (!cu.is_zero())
                check(cu - I{1});
        }
    return bad;
}
static_assert(engine::isqrt(detail::wide_sint<4>{1} << 200) == detail::wide_sint<4>{1} << 100);
static_assert(engine::isqrt((detail::wide_sint<4>{1} << 200) - detail::wide_sint<4>{1}) ==
              (detail::wide_sint<4>{1} << 100) - detail::wide_sint<4>{1});
#if defined(__SIZEOF_INT128__)
static_assert(engine::iroot128<2>(~static_cast<unsigned __int128>(0)) == ~std::uint64_t{0});
#endif
} // namespace

// The one-pass decision against fast_index at both ends of the interval,
// for notches p/q with p > 1 (the short division and the cell test) and
// every rounding mode: whenever it decides, both ends give its slot. And
// fast_index against exact_index, for 64-bit notches and wide ones
// (q = Q·2^Shift: 2^-64, 2^-100, 10^-24, 3/2^70).
namespace {
template <typename Out, std::size_t K>
std::pair<int, int> decide_fast_failures() {
    constexpr auto M   = engine::out_rounding<Out>;
    int            bad = 0, decided = 0;
    std::uint64_t  state = 0x2545F4914F6CDD1Du;
    auto           next  = [&] {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    for (int i = 0; i < 20000; ++i) {
        detail::wide_sint<K> y{0};
        for (std::size_t w = 0; w < K; ++w)
            y.Word[w] = next();
        y = y >> static_cast<int>(2 + next() % (64 * K - 2)); // every magnitude, both signs; y ± e fits
        const int           S = engine::fast_notch<Out>.Shift + 1 + static_cast<int>(next() % 140);
        const std::uint64_t e = next() >> (next() % 64);
        if (e == 0)
            continue;
        constexpr std::size_t KX = engine::decide_limbs<Out, K>;
        if (!(detail::wide_sint<KX>{engine::fast_index<Out, M>(y, S)} ==
              detail::wide_sint<KX>{detail::exact_index<Out, M>(engine::scaled_rational<KX>(y, S)).Index}))
            ++bad;
        detail::wide_sint<K + 2> j;
        if (!engine::decide_fast<Out, M>(y, e, S, j))
            continue;
        ++decided;
        const detail::wide_sint<K> ew{e};
        const auto lo = engine::fast_index<Out, M>(y - ew, S), hi = engine::fast_index<Out, M>(y + ew, S);
        if (!(lo == hi) || !(lo == j))
            ++bad;
    }
    return {bad, decided};
}
template <policy_flag P>
void check_decide_fast() {
    using A = id<key{grid{{-30, 30}, rational{3, 7}}, P}>;
    using B = id<key{grid{{-100, 100}, rational{5, 2}}, P}>;
    using C = id<key{grid{{-2000, 2000}, rational{1000, 3}}, P}>;
    using D = id<key{grid{{-64, 64}, rational{1, 1 << 20}}, P}>;
    // wide notches
    using E = id<key{grid{{-1, 1}, 0x1p-64_g}, P}>;
    using F = id<key{grid{{-4, 4}, 0x1p-100_g}, P}>;
    using G = id<key{grid{{-1, 1}, 1e-24_g}, P}>;
    using H = id<key{grid{{-3, 3}, 0x3p-70_g}, P}>;
    for (auto [bad, decided] : {decide_fast_failures<E, 2>(),
                                decide_fast_failures<F, 2>(),
                                decide_fast_failures<F, 3>(),
                                decide_fast_failures<G, 2>(),
                                decide_fast_failures<H, 2>(),
                                decide_fast_failures<A, 1>(),
                                decide_fast_failures<A, 2>(),
                                decide_fast_failures<B, 1>(),
                                decide_fast_failures<C, 2>(),
                                decide_fast_failures<D, 1>(),
                                decide_fast_failures<D, 2>()}) {
        EXPECT_EQ(bad, 0);
        EXPECT_GT(decided, 1000);
    }
}
} // namespace

TEST(MathAdaptiveTest, one_pass_decision_matches_both_ends) {
    check_decide_fast<round_half_away>();
    check_decide_fast<round_floor>();
    check_decide_fast<round_ceil>();
    check_decide_fast<round_toward_zero>();
    check_decide_fast<round_half_even>();
}

TEST(MathAdaptiveTest, exact_roots_are_floors_at_every_width) {
    EXPECT_EQ(root_failures<1>(), 0);
    EXPECT_EQ(root_failures<2>(), 0);
    EXPECT_EQ(root_failures<4>(), 0);
    EXPECT_EQ(root_failures<8>(), 0);
}

//---------------------------------------------------------------------------
// The double tier agrees with the integer path on every input slot: the
// named-output forms (which try the double kernels first where an FPU is present)
// against the integer cores run through the driver directly.
//---------------------------------------------------------------------------
namespace {
template <typename Out, typename In, typename Core, typename Fn>
int tier_mismatches(Fn fn) {
    int        bad   = 0;
    const auto count = static_cast<long long>(grid_of<In>.step_count());
    for (long long i = 0; i <= count; ++i) {
        const In  x       = In::from_raw(detail::raw_from_offset<In>(static_cast<std::uint64_t>(i)), unsafe);
        const Out integer = engine::evaluate<Out, engine::start_bits<Out>>(Core{engine::exact_input(x)});
        if (!(fn(x).raw() == integer.raw()) && bad++ < 3)
            ADD_FAILURE() << "x = " << to<double>(x);
    }
    return bad;
}

using out8    = id<"[-64..64] 1/8 round_half_away">;
using out8f   = id<"[-64..64] 1/8 round_floor">;
using out16c  = id<key{grid{{-64, 64}, rational{1, 1 << 16}}, round_ceil}>;
using out8t   = id<"[-64..64] 1/8 round_toward_zero">;
using out16e  = id<key{grid{{-64, 64}, rational{1, 1 << 16}}, round_half_even}>;
using outdect = id<"[-64..64] 1/1000 round_toward_zero">;
} // namespace

#define TIER_CHECK(fn, Out, In, ...) \
    EXPECT_EQ((tier_mismatches<Out, In, __VA_ARGS__>([](In x) { return am::fn<Out>(x); })), 0) << #fn " " #Out

TEST(MathAdaptiveTest, double_tier_agrees_with_the_integer_path) {
    TIER_CHECK(
        sin, out20, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    TIER_CHECK(
        sin, out8f, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    TIER_CHECK(
        cos, outdec, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::cos, 1>);
    TIER_CHECK(
        cos, out16c, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::cos, 1>);
    TIER_CHECK(
        exp, out20, sym4, engine::exp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<out20>>);
    TIER_CHECK(
        exp, out8, sym4, engine::exp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<out8>>);
    TIER_CHECK(exp2,
               out16c,
               sym4,
               engine::exp2_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<out16c>>);
    TIER_CHECK(
        sinh,
        out20,
        sym4,
        engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::sinh, engine::out_kmax<out20>>);
    TIER_CHECK(
        cosh,
        out8f,
        sym4,
        engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::cosh, engine::out_kmax<out8f>>);
    TIER_CHECK(
        tanh, outdec, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::tanh, 1>);
    TIER_CHECK(atan, out20, sym4, engine::atan_core<engine::input_limbs<sym4>>);
    TIER_CHECK(
        asinh, out16c, sym4, engine::ahyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::ahyp::asinh>);
    TIER_CHECK(cbrt, out20, sym4, engine::cbrt_core<engine::input_limbs<sym4>>);
    TIER_CHECK(log, out20, pos64, engine::log_core<engine::input_limbs<pos64>>);
    TIER_CHECK(log2, out8f, pos64, engine::logb_core<engine::input_limbs<pos64>, 2>);
    TIER_CHECK(log10, outdec, pos64, engine::logb_core<engine::input_limbs<pos64>, 10>);
    TIER_CHECK(sqrt, out16c, pos64, engine::sqrt_core<engine::input_limbs<pos64>>);
    TIER_CHECK(sqrt, out8, pos64, engine::sqrt_core<engine::input_limbs<pos64>>);
    TIER_CHECK(asin, out20, unit_value, engine::asin_core<engine::input_limbs<unit_value>>);
    TIER_CHECK(acos, out16c, unit_value, engine::acos_core<engine::input_limbs<unit_value>>);
    TIER_CHECK(
        sin, out8t, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    TIER_CHECK(
        sinh,
        outdect,
        sym4,
        engine::
            hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::sinh, engine::out_kmax<outdect>>);
    TIER_CHECK(atan, out16e, sym4, engine::atan_core<engine::input_limbs<sym4>>);
    TIER_CHECK(cbrt, out16e, sym4, engine::cbrt_core<engine::input_limbs<sym4>>);
    TIER_CHECK(atanh,
               out20,
               open1,
               engine::ahyp_core<engine::input_limbs<open1>, engine::in_mag<open1>, engine::ahyp::atanh>);
    // Floating-point outputs: the slot decided in double arithmetic.
    using b14out  = id<"[-64..64] 1/16384 round_half_away">;
    using b14outf = id<"[-64..64] 1/16384 round_floor">;
    using b14outt = id<"[-64..64] 1/16384 round_toward_zero">;
    TIER_CHECK(
        sin, b14out, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    TIER_CHECK(exp,
               b14outf,
               sym4,
               engine::exp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<b14outf>>);
    TIER_CHECK(atan, b14out, sym4, engine::atan_core<engine::input_limbs<sym4>>);
    TIER_CHECK(
        sin, b14outt, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    TIER_CHECK(log, b14outf, pos64, engine::log_core<engine::input_limbs<pos64>>);

    // Decimal inputs: the tier reads them as index·p/q, within 2^-51.
    using symm  = id<"[-4..4] 1/1000 round_half_away">;
    using posm  = id<"[1/1000..8] 1/1000 round_half_away">;
    using unitm = id<"[-1..1] 1/1000 round_half_away">;
    TIER_CHECK(
        sin, out20, symm, engine::trig_core<engine::input_limbs<symm>, engine::in_mag<symm>, engine::trig::sin, 1>);
    TIER_CHECK(exp,
               outdec,
               symm,
               engine::exp_core<engine::input_limbs<symm>, engine::in_mag<symm>, engine::out_kmax<outdec>>);
    TIER_CHECK(
        tanh, out16c, symm, engine::hyp_core<engine::input_limbs<symm>, engine::in_mag<symm>, engine::hyp::tanh, 1>);
    TIER_CHECK(atan, out8t, symm, engine::atan_core<engine::input_limbs<symm>>);
    TIER_CHECK(cbrt, out20, symm, engine::cbrt_core<engine::input_limbs<symm>>);
    TIER_CHECK(log, out20, posm, engine::log_core<engine::input_limbs<posm>>);
    TIER_CHECK(sqrt, out16e, posm, engine::sqrt_core<engine::input_limbs<posm>>);
    TIER_CHECK(asin, out20, unitm, engine::asin_core<engine::input_limbs<unitm>>);
    TIER_CHECK(
        sin, b14out, symm, engine::trig_core<engine::input_limbs<symm>, engine::in_mag<symm>, engine::trig::sin, 1>);
}
#undef TIER_CHECK

TEST(MathAdaptiveTest, tables_agree_with_the_integer_path) {
    // 256 slots: within the default table size.
    using s8 = id<"[-128/64..127/64] 1/64 round_half_away">;
    using p8 = id<"[1/64..4] 1/64 round_half_away">;
    static_assert(engine::table_input<s8> && engine::table_output<out20>);
    EXPECT_EQ((tier_mismatches<out20,
                               s8,
                               engine::trig_core<engine::input_limbs<s8>, engine::in_mag<s8>, engine::trig::sin, 1>>(
                  [](s8 x) { return am::sin<out20>(x); })),
              0);
    EXPECT_EQ((tier_mismatches<out40,
                               s8,
                               engine::exp_core<engine::input_limbs<s8>, engine::in_mag<s8>, engine::out_kmax<out40>>>(
                  [](s8 x) { return am::exp<out40>(x); })),
              0);
    EXPECT_EQ((tier_mismatches<outdec, p8, engine::log_core<engine::input_limbs<p8>>>(
                  [](p8 x) { return am::log<outdec>(x); })),
              0);
    // Floating-point outputs: the table holds the grid point as a double or float.
    using b14t = id<"[-64..64] 1/16384 round_half_away">;
    using b8t  = id<"[-64..64] 1/256 round_floor">;
    static_assert(engine::table_output<b14t> && engine::table_output<b8t>);
    static_assert(engine::result_table<b14t, s8, engine::start_bits<b14t>, [](s8 v) {
                      return engine::trig_core<engine::input_limbs<s8>, engine::in_mag<s8>, engine::trig::sin, 1>{
                          engine::exact_input(v)};
                  }>::Table.Valid);
    EXPECT_EQ((tier_mismatches<b14t,
                               s8,
                               engine::trig_core<engine::input_limbs<s8>, engine::in_mag<s8>, engine::trig::sin, 1>>(
                  [](s8 x) { return am::sin<b14t>(x); })),
              0);
    EXPECT_EQ((tier_mismatches<b8t,
                               s8,
                               engine::exp_core<engine::input_limbs<s8>, engine::in_mag<s8>, engine::out_kmax<b8t>>>(
                  [](s8 x) { return am::exp<b8t>(x); })),
              0);
    EXPECT_EQ(
        (tier_mismatches<b14t, p8, engine::log_core<engine::input_limbs<p8>>>([](p8 x) { return am::log<b14t>(x); })),
        0);
    // Results past Out's range keep the computed path, and its policy.
    using small_clamp = id<"[0..4] 1/64 round_half_away|clamp">;
    using table       = engine::result_table<small_clamp, s8, engine::start_bits<small_clamp>, [](s8 v) {
        return engine::exp_core<engine::input_limbs<s8>, engine::in_mag<s8>, engine::out_kmax<small_clamp>>{
            engine::exact_input(v)};
    }>;
    static_assert(!table::Table.Valid); // e^2 > 4
    EXPECT_EQ((am::exp<small_clamp>(s8{1.984375})), small_clamp{4});
    EXPECT_EQ((am::exp<small_clamp>(s8{1})), (small_clamp{rational{174, 64}})); // e·64 = 173.97…
}

TEST(MathAdaptiveTest, double_tier_agrees_on_decimal_inputs_and_checked_forms) {
    // Inputs that are not doubles exactly (steps of 1/1000): the tier adds the
    // conversion's rounding to its bound.
    using symd   = id<"[-4..4] 1/1000 round_half_away">;
    using posd   = id<"[1/1000..8] 1/1000 round_half_away">;
    using unid   = id<"[-1..1] 1/1000 round_half_away">;
    using ge1d   = id<"[1..8] 1/1000 round_half_away">;
    using tanout = id<key{grid{{-1024, 1024}, rational{1, 1 << 20}}, round_half_away}>;
    static_assert(!engine::fp_exact_input<symd>);
#ifndef LIBQ_MATH_NO_FP
    static_assert(engine::fp_tier<out20, engine::fp_sin, symd>);
#endif
    EXPECT_EQ(
        (tier_mismatches<out20,
                         symd,
                         engine::trig_core<engine::input_limbs<symd>, engine::in_mag<symd>, engine::trig::sin, 1>>(
            [](symd x) { return am::sin<out20>(x); })),
        0);
    EXPECT_EQ(
        (tier_mismatches<outdec,
                         symd,
                         engine::exp_core<engine::input_limbs<symd>, engine::in_mag<symd>, engine::out_kmax<outdec>>>(
            [](symd x) { return am::exp<outdec>(x); })),
        0);
    EXPECT_EQ((tier_mismatches<out20, symd, engine::cbrt_core<engine::input_limbs<symd>>>(
                  [](symd x) { return am::cbrt<out20>(x); })),
              0);
    EXPECT_EQ((tier_mismatches<out16c, posd, engine::log_core<engine::input_limbs<posd>>>(
                  [](posd x) { return am::log<out16c>(x); })),
              0);
    EXPECT_EQ((tier_mismatches<out20, unid, engine::asin_core<engine::input_limbs<unid>>>(
                  [](unid x) { return am::asin<out20>(x); })),
              0);
    EXPECT_EQ(
        (tier_mismatches<out20,
                         ge1d,
                         engine::ahyp_core<engine::input_limbs<ge1d>, engine::in_mag<ge1d>, engine::ahyp::acosh>>(
            [](ge1d x) { return am::acosh<out20>(x); })),
        0);
    EXPECT_EQ((tier_mismatches<out8f,
                               ge1,
                               engine::ahyp_core<engine::input_limbs<ge1>, engine::in_mag<ge1>, engine::ahyp::acosh>>(
                  [](ge1 x) { return am::acosh<out8f>(x); })),
              0);
    EXPECT_EQ(
        (tier_mismatches<tanout,
                         tan_in,
                         engine::trig_core<engine::input_limbs<tan_in>,
                                           engine::in_mag<tan_in>,
                                           engine::trig::tan,
                                           engine::out_kmax<tanout>>>([](tan_in x) { return am::tan<tanout>(x); })),
        0);

    // Two inputs: atan2, hypot and pow against their cores on a grid of pairs.
    using base = id<"[1/16..8] 1/16 round_half_away">;
    using expo = id<"[-3..3] 1/100 round_half_away">;
    int bad    = 0;
    for (int i = -40; i <= 40; i += 3)
        for (int j = -40; j <= 40; j += 3) {
            const symd y = test::store<symd>(i / 10.0), x = test::store<symd>(j / 10.0);
            const auto a  = am::atan2<out20>(y, x);
            const auto a2 = engine::evaluate<out20, engine::start_bits<out20>>(
                engine::atan2_core<engine::input_limbs<symd>>{engine::exact_input(y), engine::exact_input(x)});
            if (a.raw() != a2.raw())
                ++bad;
            using F = detail::wide_rational<2 * engine::input_limbs<symd> + 1>;
            const F    fx{engine::exact_input(x)}, fy{engine::exact_input(y)};
            const auto h2 = engine::evaluate<out20, engine::start_bits<out20>>(
                engine::sqrt_core<2 * engine::input_limbs<symd> + 1>{fx * fx + fy * fy});
            if (am::hypot<out20>(x, y).raw() != h2.raw())
                ++bad;
        }
    for (int i = 1; i <= 128; i += 5)
        for (int j = -300; j <= 300; j += 13) {
            const base b  = test::store<base>(i / 16.0);
            const expo e  = test::store<expo>(rational{j, 100});
            const auto r  = test::reported([&] { return am::pow<tanout>(b, e); });
            using core    = engine::pow_core<engine::input_limbs<base>,
                                             engine::input_limbs<expo>,
                                             engine::in_mag<expo>,
                                             engine::out_kmax<tanout>>;
            const auto r2 = engine::evaluate_checked<tanout, engine::start_bits<tanout>>(
                core{engine::exact_input(b), engine::exact_input(e)});
            if (r.has_value() != r2.has_value() || (r && r->raw() != r2->raw()))
                ++bad;
        }
    // pow_base<10> over a decimal exponent.
    for (int j = -300; j <= 300; ++j) {
        const expo e  = test::store<expo>(rational{j, 100});
        using core    = engine::pow_core<2, engine::input_limbs<expo>, engine::in_mag<expo>, engine::out_kmax<tanout>>;
        const auto r2 = engine::evaluate<tanout, engine::start_bits<tanout>>(
            core{engine::exact_of<2>(10), engine::exact_input(e)});
        if ((am::pow_base<10, tanout>(e)).raw() != r2.raw())
            ++bad;
    }
    EXPECT_EQ(bad, 0);
}

// The dd tier: outputs past the double tier with value indices up to 2^62.
// Every result must equal the integer path's, in every rounding mode, for
// decimal outputs (q up to 10^15) and dyadic outputs too.
namespace {
using out52    = id<key{grid{{-1024, 1024}, rational{1, std::uint64_t{1} << 52}}, round_half_away}>; // indices ±2^62
using out44f   = id<key{grid{{-64, 64}, rational{1, std::uint64_t{1} << 44}}, round_floor}>;
using out48c   = id<key{grid{{-64, 64}, rational{1, std::uint64_t{1} << 48}}, round_ceil}>;
using out50t   = id<key{grid{{-64, 64}, rational{1, std::uint64_t{1} << 50}}, round_toward_zero}>;
using out46e   = id<key{grid{{-64, 64}, rational{1, std::uint64_t{1} << 46}}, round_half_even}>;
using outdec15 = id<"[-64..64] 1/1'000'000'000'000'000 round_half_away">;
using b44out   = id<key{grid{{-64, 64}, rational{1, std::uint64_t{1} << 44}}, round_half_away}>;
using symm4    = id<"[-4..4] 1/1000 round_half_away">;
using posm8    = id<"[1/1000..8] 1/1000 round_half_away">;
} // namespace

#define DD_CHECK(fn, Out, In, ...) \
    EXPECT_EQ((tier_mismatches<Out, In, __VA_ARGS__>([](In x) { return am::fn<Out>(x); })), 0) << #fn " " #Out " " #In

TEST(MathAdaptiveTest, dd_tier_agrees_with_the_integer_path) {
    static_assert(!engine::fp_tier_available ||
                  (engine::dd_tier<out52, sym4> && engine::dd_tier<outdec15, symm4> && engine::dd_tier<b44out, sym4>));
    static_assert(!engine::dd_tier<out20, sym4>); // the double tier's
#ifndef LIBQ_MATH_NO_FP
    // Below their limits the double kernels run first and the dd tier takes
    // what they leave; above, the dd tier alone.
    static_assert(engine::fp_tier<out44f, engine::fp_cos, sym4> && engine::fp_tier<out40, engine::fp_exp, sym4> &&
                  engine::fp_tier<out40, engine::fp_log, pos64> && engine::fp_tier<out40, engine::fp_sin, sym4>);
    static_assert(!engine::fp_tier<out48c, engine::fp_exp2, sym4> && !engine::fp_tier<out52, engine::fp_atan, sym4> &&
                  !engine::fp_tier<out44f, engine::fp_log2, pos64> && !engine::fp_tier<out40, engine::fp_tan, tan_in>);
#endif
    DD_CHECK(
        sin, out52, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    DD_CHECK(
        cos, out44f, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::cos, 1>);
    DD_CHECK(
        exp, out40, sym4, engine::exp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<out40>>);
    DD_CHECK(exp,
             out52,
             symm4,
             engine::exp_core<engine::input_limbs<symm4>, engine::in_mag<symm4>, engine::out_kmax<out52>>);
    DD_CHECK(exp2,
             out48c,
             sym4,
             engine::exp2_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<out48c>>);
    DD_CHECK(
        sinh,
        out50t,
        sym4,
        engine::
            hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::sinh, engine::out_kmax<out50t>>);
    DD_CHECK(
        cosh,
        out46e,
        sym4,
        engine::
            hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::cosh, engine::out_kmax<out46e>>);
    DD_CHECK(
        tanh, outdec15, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::tanh, 1>);
    DD_CHECK(atan, out52, sym4, engine::atan_core<engine::input_limbs<sym4>>);
    DD_CHECK(atan, out50t, symm4, engine::atan_core<engine::input_limbs<symm4>>);
    DD_CHECK(
        asinh, out48c, sym4, engine::ahyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::ahyp::asinh>);
    DD_CHECK(cbrt, out52, sym4, engine::cbrt_core<engine::input_limbs<sym4>>);
    DD_CHECK(cbrt, out44f, symm4, engine::cbrt_core<engine::input_limbs<symm4>>);
    DD_CHECK(log, out52, pos64, engine::log_core<engine::input_limbs<pos64>>);
    DD_CHECK(log, out46e, posm8, engine::log_core<engine::input_limbs<posm8>>);
    DD_CHECK(log2, out44f, pos64, engine::logb_core<engine::input_limbs<pos64>, 2>);
    DD_CHECK(log10, outdec15, pos64, engine::logb_core<engine::input_limbs<pos64>, 10>);
    DD_CHECK(sqrt, out52, pos64, engine::sqrt_core<engine::input_limbs<pos64>>);
    DD_CHECK(sqrt, out48c, posm8, engine::sqrt_core<engine::input_limbs<posm8>>);
    DD_CHECK(asin, out52, unit_value, engine::asin_core<engine::input_limbs<unit_value>>);
    DD_CHECK(acos, out50t, unit_value, engine::acos_core<engine::input_limbs<unit_value>>);
    DD_CHECK(atanh,
             out52,
             open1,
             engine::ahyp_core<engine::input_limbs<open1>, engine::in_mag<open1>, engine::ahyp::atanh>);
    DD_CHECK(acosh, out52, ge1, engine::ahyp_core<engine::input_limbs<ge1>, engine::in_mag<ge1>, engine::ahyp::acosh>);
    DD_CHECK(
        sin, b44out, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    // 2^-40 outputs: the double kernels near their limits, the dd tier after.
    DD_CHECK(
        sin, out40, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    DD_CHECK(exp2,
             out40,
             sym4,
             engine::exp2_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::out_kmax<out40>>);
    DD_CHECK(
        sinh,
        out40,
        sym4,
        engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::sinh, engine::out_kmax<out40>>);
    DD_CHECK(
        cosh,
        out40,
        sym4,
        engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::cosh, engine::out_kmax<out40>>);
    DD_CHECK(
        tanh, out40, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::tanh, 1>);
    DD_CHECK(atan, out40, symm4, engine::atan_core<engine::input_limbs<symm4>>);
    DD_CHECK(
        asinh, out40, sym4, engine::ahyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::ahyp::asinh>);
    DD_CHECK(log, out40, pos64, engine::log_core<engine::input_limbs<pos64>>);
    DD_CHECK(log10, out40, posm8, engine::logb_core<engine::input_limbs<posm8>, 10>);
    DD_CHECK(sqrt, out40, posm8, engine::sqrt_core<engine::input_limbs<posm8>>);
    DD_CHECK(asin, out40, unit_value, engine::asin_core<engine::input_limbs<unit_value>>);
    DD_CHECK(atanh,
             out40,
             open1,
             engine::ahyp_core<engine::input_limbs<open1>, engine::in_mag<open1>, engine::ahyp::atanh>);
    DD_CHECK(acosh, out40, ge1, engine::ahyp_core<engine::input_limbs<ge1>, engine::in_mag<ge1>, engine::ahyp::acosh>);
    EXPECT_EQ(
        (tier_mismatches<out40,
                         tan_in,
                         engine::trig_core<engine::input_limbs<tan_in>,
                                           engine::in_mag<tan_in>,
                                           engine::trig::tan,
                                           engine::out_kmax<out40>>>([](tan_in x) { return am::tan<out40>(x); })),
        0);
    DD_CHECK(exp,
             b44out,
             symm4,
             engine::exp_core<engine::input_limbs<symm4>, engine::in_mag<symm4>, engine::out_kmax<b44out>>);
    using tanout = id<key{grid{{-1024, 1024}, rational{1, std::uint64_t{1} << 52}}, round_half_away}>;
    EXPECT_EQ(
        (tier_mismatches<tanout,
                         tan_in,
                         engine::trig_core<engine::input_limbs<tan_in>,
                                           engine::in_mag<tan_in>,
                                           engine::trig::tan,
                                           engine::out_kmax<tanout>>>([](tan_in x) { return am::tan<tanout>(x); })),
        0);

    // Two inputs.
    using base = id<"[1/16..8] 1/16 round_half_away">;
    using expo = id<"[-3..3] 1/100 round_half_away">;
    int bad    = 0;
    for (int i = -40; i <= 40; i += 3)
        for (int j = -40; j <= 40; j += 3) {
            const symm4 y = test::store<symm4>(rational{i, 10}), x = test::store<symm4>(rational{j, 10});
            const auto  a2 = engine::evaluate<out52, engine::start_bits<out52>>(
                engine::atan2_core<engine::input_limbs<symm4>>{engine::exact_input(y), engine::exact_input(x)});
            if (am::atan2<out52>(y, x).raw() != a2.raw())
                ++bad;
            using F = detail::wide_rational<2 * engine::input_limbs<symm4> + 1>;
            const F    fx{engine::exact_input(x)}, fy{engine::exact_input(y)};
            const auto h2 = engine::evaluate<out46e, engine::start_bits<out46e>>(
                engine::sqrt_core<2 * engine::input_limbs<symm4> + 1>{fx * fx + fy * fy});
            if (am::hypot<out46e>(x, y).raw() != h2.raw())
                ++bad;
        }
    for (int i = 1; i <= 128; i += 5)
        for (int j = -300; j <= 300; j += 13) {
            const base b  = test::store<base>(i / 16.0);
            const expo e  = test::store<expo>(rational{j, 100});
            const auto r  = test::reported([&] { return am::pow<tanout>(b, e); });
            using core    = engine::pow_core<engine::input_limbs<base>,
                                             engine::input_limbs<expo>,
                                             engine::in_mag<expo>,
                                             engine::out_kmax<tanout>>;
            const auto r2 = engine::evaluate_checked<tanout, engine::start_bits<tanout>>(
                core{engine::exact_input(b), engine::exact_input(e)});
            if (r.has_value() != r2.has_value() || (r && r->raw() != r2->raw()))
                ++bad;
        }
    // pow_base<10> onto a 44-bit output, as the deduced pow10 of a dyadic grid.
    using p10out = id<"[0..1'000'000'000] 1/16384 round_half_away">;
    for (int j = -900; j <= 900; ++j) {
        const auto e = test::store<id<"[-9..9] 1/100 round_half_away">>(rational{j, 100});
        using core   = engine::
            pow_core<2, engine::input_limbs<decltype(e)>, engine::in_mag<decltype(e)>, engine::out_kmax<p10out>>;
        const auto r2 = engine::evaluate<p10out, engine::start_bits<p10out>>(
            core{engine::exact_of<2>(10), engine::exact_input(e)});
        if ((am::pow_base<10, p10out>(e)).raw() != r2.raw())
            ++bad;
    }
    EXPECT_EQ(bad, 0);
}
#undef DD_CHECK

#ifndef LIBQ_MATH_NO_FP
// The dd kernels, full and lean, against the integer path at 150 bits: every error is within the kernel's
// proved bound, for inputs read exactly (doubles) and within 2^-100 (a notch of 1/3, its rounding added at slope 1·|v|).
namespace {
namespace ddk = q::math::detail::dd;
inline constexpr double fpk_pi = q::math::detail::fp::pi_double;

template <num_like In, typename Core, typename F>
double dd_worst_ratio(F kernel) {
    const long long count = static_cast<long long>(grid_of<In>.step_count());
    double          worst = 0;
    for (long long i = 0; i <= count; ++i) {
        const In      x   = In::from_raw(detail::raw_from_offset<In>(static_cast<std::uint64_t>(i)), unsafe);
        const auto    a   = Core{engine::exact_input(x)}.template run<150>();
        const ddk::dd ref = ddk::of_fixed(a.Value, a.Scale);
        const ddk::dd xd  = engine::dd_read(x);
        double        bound;
        const ddk::dd v   = kernel(xd, bound);
        const double  err = std::fabs(ddk::sub(v, ref).Hi);
        bound += engine::dd_input_rel<In> * std::fabs(xd.Hi) * std::max(1.0, std::fabs(v.Hi)) * 1.0001;
        if (err != 0)
            worst = std::max(worst, err / bound);
    }
    return worst;
}

// √(x² + 9/16), for hypot(x, 3/4).
template <std::size_t E>
struct hypot_three_quarters {
    wide_rational<E> X;
    template <int W>
    constexpr auto run() const {
        constexpr std::size_t L = 2 * E + 2;
        using F                 = wide_rational<L>;
        const F x{X};
        return engine::sqrt_core<L>{x * x + F{wide_sint<L>{9}, wide_sint<L>{16}}}.template run<W>();
    }
};

    #define DD_BOUND(kernel, In, ...) \
        EXPECT_LE((dd_worst_ratio<In, __VA_ARGS__>([](ddk::dd x, double& b) { return kernel; })), 1.0) << #kernel
    #define SET_BOUND(fn, In, ...) DD_BOUND(Set::fn(x, b), In, __VA_ARGS__)

template <class Set>
void dd_kernels_within_their_bounds() {
    using big    = id<"[-600..600] 1/8 round_half_away">;
    using turns  = id<"[-1'000'000..1'000'000] 64 round_half_away">;
    using thirds = id<key{grid{{-4, 4}, rational{1, 3 * 128}}, round_half_away}>;
    using fine   = id<key{grid{{rational{-1, 64}, rational{1, 64}}, rational{1, 1 << 20}}, round_half_away}>;
    SET_BOUND(
        sin, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    SET_BOUND(
        cos, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::cos, 1>);
    SET_BOUND(
        sin, turns, engine::trig_core<engine::input_limbs<turns>, engine::in_mag<turns>, engine::trig::sin, 1>);
    SET_BOUND(
        cos, turns, engine::trig_core<engine::input_limbs<turns>, engine::in_mag<turns>, engine::trig::cos, 1>);
    SET_BOUND(sin,
              thirds,
              engine::trig_core<engine::input_limbs<thirds>, engine::in_mag<thirds>, engine::trig::sin, 1>);
    SET_BOUND(cos,
              thirds,
              engine::trig_core<engine::input_limbs<thirds>, engine::in_mag<thirds>, engine::trig::cos, 1>);
    SET_BOUND(
        sin, fine, engine::trig_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::trig::sin, 1>);
    SET_BOUND(
        cos, fine, engine::trig_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::trig::cos, 1>);
    SET_BOUND(exp, sym4, engine::exp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, 8>);
    SET_BOUND(exp, big, engine::exp_core<engine::input_limbs<big>, engine::in_mag<big>, 1000>);
    SET_BOUND(exp, thirds, engine::exp_core<engine::input_limbs<thirds>, engine::in_mag<thirds>, 8>);
    SET_BOUND(exp, fine, engine::exp_core<engine::input_limbs<fine>, engine::in_mag<fine>, 1>);
    SET_BOUND(exp2, sym4, engine::exp2_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, 8>);
    SET_BOUND(exp2, big, engine::exp2_core<engine::input_limbs<big>, engine::in_mag<big>, 1000>);
    using near1 = id<key{grid{{rational{63, 64}, rational{65, 64}}, rational{1, 1 << 20}}, round_half_away}>;
    using huge  = id<key{grid{{rational{1, 1 << 10}, 1LL << 36}, rational{1, 1 << 10}}, round_half_away}>;
    static_assert(engine::dd_input<huge>); // indices below 2^53: read exactly
    SET_BOUND(log, pos64, engine::log_core<engine::input_limbs<pos64>>);
    SET_BOUND(log, near1, engine::log_core<engine::input_limbs<near1>>);
    SET_BOUND(log2, pos64, engine::logb_core<engine::input_limbs<pos64>, 2>);
    SET_BOUND(log10, pos64, engine::logb_core<engine::input_limbs<pos64>, 10>);
    SET_BOUND(tan,
              tan_in,
              engine::trig_core<engine::input_limbs<tan_in>, engine::in_mag<tan_in>, engine::trig::tan, 12>);
    SET_BOUND(
        sinh, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::sinh, 8>);
    SET_BOUND(
        sinh, fine, engine::hyp_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::hyp::sinh, 1>);
    SET_BOUND(
        cosh, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::cosh, 8>);
    SET_BOUND(
        tanh, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::tanh, 1>);
    SET_BOUND(
        tanh, fine, engine::hyp_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::hyp::tanh, 1>);
    SET_BOUND(
        asinh, sym4, engine::ahyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::ahyp::asinh>);
    SET_BOUND(
        asinh, fine, engine::ahyp_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::ahyp::asinh>);
    SET_BOUND(acosh, ge1, engine::ahyp_core<engine::input_limbs<ge1>, engine::in_mag<ge1>, engine::ahyp::acosh>);
    using above1 = id<key{grid{{1, rational{65, 64}}, rational{1, 1 << 20}}, round_half_away}>;
    SET_BOUND(acosh,
              above1,
              engine::ahyp_core<engine::input_limbs<above1>, engine::in_mag<above1>, engine::ahyp::acosh>);
    SET_BOUND(
        atanh, open1, engine::ahyp_core<engine::input_limbs<open1>, engine::in_mag<open1>, engine::ahyp::atanh>);
    SET_BOUND(atan, sym4, engine::atan_core<engine::input_limbs<sym4>>);
    SET_BOUND(atan, thirds, engine::atan_core<engine::input_limbs<thirds>>);
    SET_BOUND(asin, unit_value, engine::asin_core<engine::input_limbs<unit_value>>);
    SET_BOUND(acos, unit_value, engine::acos_core<engine::input_limbs<unit_value>>);
    SET_BOUND(cbrt, sym4, engine::cbrt_core<engine::input_limbs<sym4>>);
    SET_BOUND(cbrt, thirds, engine::cbrt_core<engine::input_limbs<thirds>>);
    SET_BOUND(cbrt, big, engine::cbrt_core<engine::input_limbs<big>>);
    using edge = id<key{grid{{rational{1023, 1024}, 1}, rational{1, 1 << 24}}, round_half_away}>;
    SET_BOUND(asin, edge, engine::asin_core<engine::input_limbs<edge>>);
    SET_BOUND(acos, edge, engine::acos_core<engine::input_limbs<edge>>);
    // A sparse sweep of a wide grid: 4096 points spread over it.
    const auto x = [](long long i) {
        return huge::from_raw(detail::raw_from_offset<huge>(static_cast<std::uint64_t>(i)), unsafe);
    };
    double          worst = 0;
    const long long count = static_cast<long long>(grid_of<huge>.step_count());
    for (long long i = 1; i < count; i += count / 4096 + 1) {
        const auto    a = engine::log_core<engine::input_limbs<huge>>{engine::exact_input(x(i))}.template run<150>();
        double        b = 0;
        const ddk::dd v = Set::log(engine::dd_read(x(i)), b);
        worst           = std::max(worst, std::fabs(ddk::sub(v, ddk::of_fixed(a.Value, a.Scale)).Hi) / b);
    }
    EXPECT_LE(worst, 1.0) << "log huge";
}
} // namespace

TEST(MathAdaptiveTest, lean_dd_kernels_stay_within_their_proved_bounds) {
    LIBQ_RELEASE_ONLY();
    dd_kernels_within_their_bounds<ddk::lean>();
}

TEST(MathAdaptiveTest, full_dd_kernels_stay_within_their_proved_bounds) {
    LIBQ_RELEASE_ONLY();
    dd_kernels_within_their_bounds<ddk::full>();
}

TEST(MathAdaptiveTest, dd_square_roots_stay_within_their_proved_bounds) {
    LIBQ_RELEASE_ONLY();
    DD_BOUND(ddk::sqrt(x, b), pos64, engine::sqrt_core<engine::input_limbs<pos64>>);
    DD_BOUND((ddk::hypot(x, ddk::dd{0.75, 0}, b)), sym4, hypot_three_quarters<engine::input_limbs<sym4>>);
}
    #undef SET_BOUND
    #undef DD_BOUND

// ∛, asin, acos, atan2, ln and atanh of double-double inputs, whose low parts the grids above leave 0:
// random ones over their ranges, next to 0, ±1 and √½, and in every octant.
namespace {
// v exactly, at scale 2^-240 (what lies below is cut).
wide_sint<8> fixed_240(double v) {
    int                i;
    const double       f = std::frexp(v, &i);
    const wide_sint<8> m{static_cast<std::int64_t>(std::ldexp(std::fabs(f), 53))};
    const wide_sint<8> r = i + 187 >= 0 ? m << (i + 187) : m >> -(i + 187);
    return v < 0 ? -r : r;
}
wide_rational<8> exactly(ddk::dd x) { return {fixed_240(x.Hi) + fixed_240(x.Lo), wide_sint<8>{1} << 240}; }

template <class Set>
void double_double_inputs_within_their_bounds() {
    std::mt19937_64                        g{23};
    std::uniform_real_distribution<double> unit{-1, 1};
    double                                 cbrt = 0, arcs = 0, angles = 0, logs = 0;
    // kernel(bound) against the reference a.
    const auto worst = [](double& w, auto kernel, const auto& a) {
        double        bound;
        const ddk::dd v = kernel(bound);
        w               = std::max(w, std::fabs(ddk::sub(v, ddk::of_fixed(a.Value, a.Scale)).Hi) / bound);
    };
    // A value near hi with a random low part.
    const auto with_low = [&](double hi) { return ddk::fast_two_sum(hi, hi * 0x1p-54 * unit(g)); };
    for (int i = 0; i < 8000; ++i) {
        const auto k = static_cast<int>(g() % 50);
        // ∛ from 2^-40 to 2^40.
        const ddk::dd c = with_low(std::ldexp(unit(g), static_cast<int>(g() % 80) - 40));
        worst(cbrt, [&](double& b) { return Set::cbrt(c, b); }, engine::cbrt_core<8>{exactly(c)}.template run<180>());
        // asin and acos.
        const double  h = i % 4 == 0 ? unit(g) : i % 4 == 1 ? 1 - std::ldexp(std::fabs(unit(g)), -k - 1)
                                             : i % 4 == 2 ? std::ldexp(unit(g), -k)
                                                          : 0.7071067811865476 + 0.01 * unit(g);
        const ddk::dd x = h == 1 ? ddk::dd{1, -std::ldexp(1.0, -55 - k)} : with_low(h);
        const ddk::dd n{-x.Hi, -x.Lo};
        for (const ddk::dd a : {x, n}) {
            worst(arcs, [&](double& b) { return Set::asin(a, b); }, engine::asin_core<8>{exactly(a)}.template run<150>());
            worst(arcs, [&](double& b) { return Set::acos(a, b); }, engine::acos_core<8>{exactly(a)}.template run<150>());
        }
        // ln from 2^-40 to 2^40 and next to 1, and atanh next to 0 and ±1.
        const ddk::dd l = i % 2 == 0 ? with_low(std::ldexp(1 + std::fabs(unit(g)), static_cast<int>(g() % 80) - 40))
                                     : with_low(1 + std::ldexp(unit(g), -k - 1));
        worst(logs, [&](double& b) { return Set::log(l, b); }, engine::log_core<8>{exactly(l)}.template run<150>());
        if (std::fabs(x.Hi) < 1)
            worst(logs, [&](double& b) { return Set::atanh(x, b); },
                  engine::ahyp_core<8, 1, engine::ahyp::atanh>{exactly(x)}.template run<150>());
        // atan2: in every octant, near the axes and the diagonals.
        const ddk::dd p = with_low(unit(g));
        const ddk::dd q = i % 3 == 0 ? with_low(unit(g)) : i % 3 == 1 ? with_low(std::ldexp(p.Hi, -k))
                                                                      : with_low(p.Hi * (1 + std::ldexp(1.0, -k)));
        for (const double s : {-1.0, 1.0})
            for (const auto& [y, z] : {std::pair{p, q}, std::pair{q, p}}) {
                const ddk::dd t{z.Hi * s, z.Lo * s};
                worst(angles, [&, y = y](double& b) { return Set::atan2(y, t, b); },
                      engine::atan2_core<8>{exactly(y), exactly(t)}.template run<150>());
            }
    }
    EXPECT_LE(cbrt, 1.0);
    EXPECT_LE(arcs, 1.0);
    EXPECT_LE(angles, 1.0);
    EXPECT_LE(logs, 1.0);
    // On the axes.
    double b;
    EXPECT_EQ(Set::atan2(ddk::dd{0, 0}, ddk::dd{0, 0}, b).Hi, 0);
    EXPECT_EQ(Set::atan2(ddk::dd{0, 0}, ddk::dd{2, 0}, b).Hi, 0);
    EXPECT_EQ(Set::atan2(ddk::dd{0, 0}, ddk::dd{-2, 0}, b).Hi, fpk_pi);
    EXPECT_EQ(Set::atan2(ddk::dd{2, 0}, ddk::dd{0, 0}, b).Hi, fpk_pi / 2);
    EXPECT_EQ(Set::atan2(ddk::dd{-2, 0}, ddk::dd{0, 0}, b).Hi, -fpk_pi / 2);
    EXPECT_EQ(Set::cbrt(ddk::dd{0, 0}, b).Hi, 0);
}
} // namespace

TEST(MathAdaptiveTest, dd_kernels_take_double_double_inputs) {
    double_double_inputs_within_their_bounds<ddk::lean>();
    double_double_inputs_within_their_bounds<ddk::full>();
}

// What the reductions' proofs say of their tables: |u| ≤ lean_cbrt::R on every step of [1, 2),
// and |asin m − jπ/128| ≤ lean_asin::R on every step of m to √½.
TEST(MathAdaptiveTest, dd_table_steps_reduce_as_far_as_proved) {
    using C = ddk::consts<ddk::dd>;
    for (std::size_t i = 0; i < 128; ++i)
        for (const std::size_t end : {i, i + 1})
            EXPECT_LE(std::fabs((1 + static_cast<double>(end) / 128) * C::CbrtPoint[i] - 1), ddk::lean_cbrt::R) << i;
    for (std::size_t k = 0; k < 92; ++k)
        for (const double side : {-0.5, 0.5}) {
            const double m = std::clamp((static_cast<double>(k) + side) / 128, 0.0, 0.7071067811865477);
            EXPECT_LE(std::fabs(std::asin(m) - C::AsinStep[k] * fpk_pi / 128), ddk::lean_asin::R) << k;
        }
}

// The tables written out (math/detail/tables.hpp) are those that the series give, bit for bit.
TEST(MathAdaptiveTest, dd_tables_are_the_computed_ones) {
    using C         = ddk::consts<ddk::dd>;
    const auto same = [](const auto& a, const auto& b) {
        return std::ranges::equal(a, b, [](const auto& x, const auto& y) {
            const auto bits = [](double v) { return std::bit_cast<std::uint64_t>(v); };
            if constexpr (requires { x.C; })
                if (bits(x.C) != bits(y.C))
                    return false;
            if constexpr (requires { x.R; })
                if (bits(x.R) != bits(y.R))
                    return false;
            return bits(x.Hi) == bits(y.Hi) && bits(x.Lo) == bits(y.Lo);
        });
    };
    EXPECT_TRUE(same(C::Angle, ddk::angle_table<ddk::scale_bits>()));
    EXPECT_TRUE(same(C::QuickAtan, ddk::quick_atan_table<ddk::scale_bits>()));
    EXPECT_TRUE(same(C::QuickLog, ddk::quick_log_table<ddk::scale_bits>()));
    EXPECT_TRUE(same(C::Log, ddk::log_table<ddk::scale_bits>()));
    EXPECT_TRUE(same(C::Cbrt, ddk::cbrt_table<ddk::scale_bits>()));
}

// The full kernels' bounds, which the tier takes to 2^94 notches: 2^-97 or less at |x| ≤ 1.
TEST(MathAdaptiveTest, full_dd_bounds_are_fine_enough) {
    EXPECT_LT(ddk::full::trig_bound(1), 0x1p-98);
    EXPECT_LT(ddk::full::exp_rel(1), 0x1p-101);
    EXPECT_LT(ddk::full::log_bound(1), 0x1p-101);
    EXPECT_LT(ddk::full::asin_err(), 0x1p-99);
}

// The 128-bit indices of the dd tier.
TEST(MathAdaptiveTest, dd_indices_past_64_bits) {
    using W = wide_sint<2>;
    std::mt19937_64 g{11};
    for (int i = 0; i < 20000; ++i) {
        // An integer double up to 2^95: 53 bits at some scale.
        const auto   m = static_cast<std::int64_t>(g() >> 11);
        const int    k = static_cast<int>(g() % 43);
        const bool   n = (g() & 1u) != 0;
        const double x = std::ldexp(static_cast<double>(n ? -m : m), k);
        ASSERT_EQ(engine::integer_of<W>(x), W{n ? -m : m} << k);
        // A 128-bit integer as a dd, and back: within 3U².
        W w;
        w.Word[0]        = g();
        w.Word[1]        = static_cast<std::uint64_t>(static_cast<std::int64_t>(g()) >> (g() % 64));
        const ddk::dd d  = engine::dd_of(w);
        const auto    to = [](double v) { // exactly, at scale 2^-64
            int          e;
            const double f = std::frexp(v, &e);
            const auto   t = wide_sint<5>{static_cast<std::int64_t>(std::ldexp(f, 53))};
            return e + 11 >= 0 ? t << (e + 11) : t >> -(e + 11);
        };
        const auto exact = wide_sint<5>{w} << 64;
        const auto err   = abs(to(d.Hi) + to(d.Lo) - exact);
        ASSERT_TRUE(err <= (abs(exact) >> 104) + wide_sint<5>{1}) << i;
        // The slots' range check.
        W c;
        c.Word[0]     = g();
        c.Word[1]     = g() >> (1 + g() % 63);
        const W i_{(g() & 1u) != 0 ? c + W{static_cast<std::int64_t>(g() % 5) - 2} : w};
        ASSERT_EQ(engine::past_slots(i_, c), i_ < W{0} || c < i_);
    }
}

// dd_decide onto 128-bit indices is sound: where it decides, the exact rounding of every value in the bound agrees.
namespace {
template <class Out>
void wide_decisions_are_sound() {
    static_assert(engine::dd_output<Out> && !engine::dd_index64<Out>);
    using R = wide_rational<16>;
    const auto fixed = [](double v) { // exactly, at scale 2^-400
        int          e;
        const double f = std::frexp(v, &e);
        return wide_sint<16>{static_cast<std::int64_t>(std::ldexp(f, 53))} << (e + 347);
    };
    const double notch = engine::notch_p<Out> / engine::notch_q<Out>;
    const double last  = static_cast<double>(upper_of<Out>) / notch; // the largest index
    std::mt19937_64                        g{5};
    std::uniform_real_distribution<double> unit{-1, 1};
    int                                    decided = 0;
    for (int i = 0; i < 20000; ++i) {
        const double b  = std::ldexp(1.0, -static_cast<int>(g() % 30) - 4); // the bound, in notches
        const double j1 = std::nearbyint(last * 0.99 * unit(g) * std::ldexp(1.0, -static_cast<int>(g() % 40)));
        const double at = i % 3 == 0 ? 0.0 : i % 3 == 1 ? 0.5 : unit(g); // on a grid point, a tie, or between
        const ddk::dd t = ddk::fast_two_sum(j1, at + 2.5 * b * unit(g) + std::nearbyint(unit(g) * 1e6));
        const ddk::dd v{t.Hi * notch, t.Lo * notch};
        Out           out;
        if (!engine::dd_decide(v, b * notch, out))
            continue;
        ++decided;
        for (const double side : {-1.0, 1.0}) {
            const R x{fixed(v.Hi) + fixed(v.Lo) + fixed(side * b * notch), wide_sint<16>{1} << 400};
            const auto k = detail::exact_index<Out, engine::out_rounding<Out>>(x).Index;
            ASSERT_EQ(out.raw(), (Out::from_raw(detail::raw_of_slot<Out>(k), unsafe).raw())) << i;
        }
    }
    EXPECT_GT(decided, 10000);
}
} // namespace

TEST(MathAdaptiveTest, dd_decisions_past_64_bits_are_sound) {
    wide_decisions_are_sound<id<"[-4..4] 0x1p-64 round_half_away">>();
    wide_decisions_are_sound<id<"[-4..4] 0x1p-80 round_half_even">>();
    wide_decisions_are_sound<id<"[-4..4] 0x1p-91 round_floor">>();
    wide_decisions_are_sound<id<"[-4..4] 1e-24 round_ceil">>();
    wide_decisions_are_sound<id<"[-5..5] 1e-20 round_toward_zero">>();
}

// dd_decide_parts takes the index of P + (A·E + Rest) off P before the last product: where it decides, the exact
// rounding of every value in the bound agrees, whether Out stores it or has no slot for it.
namespace {
template <class Out>
void part_decisions_are_sound() {
    static_assert(engine::decides_parts<Out>);
    using R = wide_rational<16>;
    const auto fixed = [](double v) { // exactly, at scale 2^-400
        int          e;
        const double f = std::frexp(v, &e);
        return wide_sint<16>{static_cast<std::int64_t>(std::ldexp(f, 53))} << (e + 347);
    };
    const double s = engine::notch_q<Out> / engine::notch_p<Out>, notch = 1 / s;
    const double first = static_cast<double>(lower_of<Out>) * s, last = static_cast<double>(upper_of<Out>) * s;
    std::mt19937_64                        g{6};
    std::uniform_real_distribution<double> unit{-1, 1};
    int                                    decided = 0, past = 0;
    for (int i = 0; i < 20000; ++i) {
        const double b  = std::ldexp(1.0, -static_cast<int>(g() % 30) - 4); // the bound, in notches
        const double j  = i % 5 == 0 // about an end, or anywhere
                            ? last + (static_cast<double>(g() % 9) - 4) * std::ceil(last * 0x1p-52)
                            : std::nearbyint((first + last) / 2 + (last - first) / 2 * unit(g));
        const double at = i % 3 == 0 ? 0.0 : i % 3 == 1 ? 0.5 : unit(g); // on a grid point, a tie, or between
        // A·E is a double, and the rest far smaller than P, but it may be many notches.
        const double a = std::nearbyint(unit(g) * 0x1p20), e = std::nearbyint(unit(g) * 0x1p20) * 0x1p-30;
        const ddk::quick_parts v{j * notch, a * notch, e, (at - a * e + 2.5 * b * unit(g)) * notch};
        Out  out{};
        bool ok = engine::dd_decide_parts<Out, false>(v, engine::parts_limit(b * notch, s), out);
        if (!ok)
            continue;
        ++decided;
        for (const double side : {-1.0, 1.0}) {
            const R x{fixed(v.P) + fixed(v.A * v.E) + fixed(v.Rest) + fixed(side * b * notch), wide_sint<16>{1} << 400};
            const auto k    = detail::exact_index<Out, engine::out_rounding<Out>>(x).Index;
            const auto lo   = decltype(k){0}, hi = decltype(k){static_cast<std::int64_t>(grid_of<Out>.step_count())};
            past += k < lo || k > hi;
            const auto held = k < lo ? lo : k > hi ? hi : k; // (every Out here clamps)
            ASSERT_EQ(out.raw(), (Out::from_raw(detail::raw_of_slot<Out>(held), unsafe).raw())) << i;
        }
    }
    EXPECT_GT(decided, 10000);
    EXPECT_GT(past, 100);
    // What is no number, or past the indices it reads, is not decided.
    using limits = std::numeric_limits<double>;
    for (const double p : {limits::quiet_NaN(), limits::infinity(), 0x1.3p62 * notch}) {
        Out out{};
        EXPECT_FALSE((engine::dd_decide_parts<Out, false>({p, 0, 0, 0}, 0.4, out)));
    }
}
} // namespace

TEST(MathAdaptiveTest, decisions_on_a_kernels_parts_are_sound) {
    part_decisions_are_sound<id<"[-4..4] 0x1p-52 round_half_away|clamp">>();
    part_decisions_are_sound<id<"[-4..4] 0x1p-58 round_half_even|clamp">>();
    part_decisions_are_sound<id<"[1/2..2] 0x1p-55 round_floor|clamp">>();
    part_decisions_are_sound<id<"[-2..-1/2] 0x1p-52 round_ceil|clamp">>();
    part_decisions_are_sound<id<"[-3..5] 0x1p-54 round_toward_zero|clamp">>();
    part_decisions_are_sound<id<"[-1024..1024] 4 round_half_away|clamp">>();
}

// The lean kernels decide nearly every result of a 2^-52 grid by
// themselves: their bounds are below 2^-70.
TEST(MathAdaptiveTest, lean_dd_kernels_decide_double_fine_outputs) {
    using amp52 = id<key{grid{{-1, 1}, rational{1, 1LL << 52}}, round_half_away}>;
    using exp40 = id<key{grid{{0, 4096}, rational{1, 1LL << 40}}, round_half_away}>;
    static_assert(engine::dd_tier<amp52, sym4> && !engine::fp_tier<amp52, engine::fp_sin, sym4>);
    static_assert(engine::dd_tier<exp40, sym4> && !engine::fp_tier<exp40, engine::fp_exp, sym4>);
    const long long count     = static_cast<long long>(grid_of<sym4>.step_count());
    long long       undecided = 0;
    for (long long i = 0; i <= count; ++i) {
        const ddk::dd x =
            engine::dd_read(sym4::from_raw(detail::raw_from_offset<sym4>(static_cast<std::uint64_t>(i)), unsafe));
        double        b;
        amp52         s;
        exp40         e;
        const ddk::dd sin_lean_v = ddk::lean::sin(x, b);
        undecided += !engine::dd_decide(sin_lean_v, b, s);
        const ddk::dd cos_lean_v = ddk::lean::cos(x, b);
        undecided += !engine::dd_decide(cos_lean_v, b, s);
        const ddk::dd exp_lean_v = ddk::lean::exp(x, b);
        undecided += !engine::dd_decide(exp_lean_v, b, e);
    }
    using log48 = id<key{grid{{-8, 8}, rational{1, 1LL << 48}}, round_half_away}>;
    static_assert(engine::dd_tier<log48, pos64> && !engine::fp_tier<log48, engine::fp_log, pos64>);
    const long long n = static_cast<long long>(grid_of<pos64>.step_count());
    for (long long i = 0; i <= n; ++i) {
        const ddk::dd x =
            engine::dd_read(pos64::from_raw(detail::raw_from_offset<pos64>(static_cast<std::uint64_t>(i)), unsafe));
        double        b;
        log48         l;
        const ddk::dd log_lean_v = ddk::lean::log(x, b);
        undecided += !engine::dd_decide(log_lean_v, b, l);
    }
    EXPECT_LE(undecided, (3 * (count + 1) + n + 1) / 1000);
}
#endif

#ifndef LIBQ_MATH_NO_FP
// The double kernels against the integer path at 150 bits: every error is
// within the kernel's proved bound, at every size, and the coarse sizes
// take fewer terms.
namespace {
namespace fpk = q::math::detail::fp;

template <num_like In, typename Core, typename F>
double fp_worst_ratio(F kernel) {
    const long long count = static_cast<long long>(grid_of<In>.step_count());
    double          worst = 0;
    for (long long i = 0; i <= count; ++i) {
        const In      x     = In::from_raw(detail::raw_from_offset<In>(static_cast<std::uint64_t>(i)), unsafe);
        const auto    a     = Core{engine::exact_input(x)}.template run<150>();
        const ddk::dd ref   = ddk::of_fixed(a.Value, a.Scale);
        double        bound = 0;
        const double  v     = kernel(to<double>(x), bound);
        const double  err   = std::fabs(ddk::sub(ddk::dd{v, 0}, ref).Hi);
        if (err > 0)
            worst = std::max(worst, err / bound);
    }
    return worst;
}
} // namespace

    #define FP_BOUND(K, call, In, ...)                                                                                \
        EXPECT_LE((fp_worst_ratio<In, __VA_ARGS__>([](double x, double& b) { return fpk::K<20>::call(x, b); })), 1.0) \
            << #call " 20";                                                                                           \
        EXPECT_LE((fp_worst_ratio<In, __VA_ARGS__>([](double x, double& b) { return fpk::K<36>::call(x, b); })), 1.0) \
            << #call " 36";                                                                                           \
        EXPECT_LE((fp_worst_ratio<In, __VA_ARGS__>([](double x, double& b) { return fpk::K<46>::call(x, b); })), 1.0) \
            << #call " 46";                                                                                           \
        EXPECT_LE((fp_worst_ratio<In, __VA_ARGS__>(                                                                   \
                      [](double x, double& b) { return fpk::K<fpk::full_bits>::call(x, b); })),                       \
                  1.0)                                                                                                \
            << #call " full"

TEST(MathAdaptiveTest, double_kernels_stay_within_their_proved_bounds) {
    LIBQ_RELEASE_ONLY();
    using big   = id<"[-600..600] 1/8 round_half_away">;
    using turns = id<"[-1'000'000..1'000'000] 64 round_half_away">;
    FP_BOUND(
        trig_k, sin, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::sin, 1>);
    FP_BOUND(
        trig_k, cos, sym4, engine::trig_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::trig::cos, 1>);
    FP_BOUND(trig_k,
             sin,
             turns,
             engine::trig_core<engine::input_limbs<turns>, engine::in_mag<turns>, engine::trig::sin, 1>);
    FP_BOUND(exp_k, exp, sym4, engine::exp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, 8>);
    FP_BOUND(exp_k, exp, big, engine::exp_core<engine::input_limbs<big>, engine::in_mag<big>, 1000>);
    FP_BOUND(exp_k, exp2, sym4, engine::exp2_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, 8>);
    FP_BOUND(
        exp_k, sinh, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::sinh, 8>);
    FP_BOUND(
        exp_k, cosh, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::cosh, 8>);
    FP_BOUND(
        exp_k, tanh, sym4, engine::hyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::hyp::tanh, 1>);
    FP_BOUND(atan_k, atan, sym4, engine::atan_core<engine::input_limbs<sym4>>);
    FP_BOUND(asin_k, asin, unit_value, engine::asin_core<engine::input_limbs<unit_value>>);
    FP_BOUND(asin_k, acos, unit_value, engine::acos_core<engine::input_limbs<unit_value>>);
    FP_BOUND(log_k, log, pos64, engine::log_core<engine::input_limbs<pos64>>);
    FP_BOUND(log_k, log2, pos64, engine::logb_core<engine::input_limbs<pos64>, 2>);
    FP_BOUND(log_k, log10, pos64, engine::logb_core<engine::input_limbs<pos64>, 10>);
    FP_BOUND(
        log_k, asinh, sym4, engine::ahyp_core<engine::input_limbs<sym4>, engine::in_mag<sym4>, engine::ahyp::asinh>);
    FP_BOUND(log_k, acosh, ge1, engine::ahyp_core<engine::input_limbs<ge1>, engine::in_mag<ge1>, engine::ahyp::acosh>);
    FP_BOUND(log_k,
             atanh,
             open1,
             engine::ahyp_core<engine::input_limbs<open1>, engine::in_mag<open1>, engine::ahyp::atanh>);
    // sinh, asinh and acosh near 0 (or 1) at a fine notch and over wide ranges.
    using fine  = id<key{grid{{rational{-1, 64}, rational{1, 64}}, rational{1, 1 << 20}}, round_half_away}>;
    using fine1 = id<key{grid{{1, rational{65, 64}}, rational{1, 1 << 20}}, round_half_away}>;
    using wide  = id<"[-1'048'576..1'048'576] 64 round_half_away">;
    using wide1 = id<"[64..1'048'576] 64 round_half_away">;
    FP_BOUND(
        exp_k, sinh, fine, engine::hyp_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::hyp::sinh, 1>);
    FP_BOUND(
        exp_k, sinh, big, engine::hyp_core<engine::input_limbs<big>, engine::in_mag<big>, engine::hyp::sinh, 1000>);
    FP_BOUND(
        log_k, asinh, fine, engine::ahyp_core<engine::input_limbs<fine>, engine::in_mag<fine>, engine::ahyp::asinh>);
    FP_BOUND(
        log_k, asinh, wide, engine::ahyp_core<engine::input_limbs<wide>, engine::in_mag<wide>, engine::ahyp::asinh>);
    FP_BOUND(log_k,
             acosh,
             fine1,
             engine::ahyp_core<engine::input_limbs<fine1>, engine::in_mag<fine1>, engine::ahyp::acosh>);
    FP_BOUND(log_k,
             acosh,
             wide1,
             engine::ahyp_core<engine::input_limbs<wide1>, engine::in_mag<wide1>, engine::ahyp::acosh>);
    FP_BOUND(pow_k, cbrt, sym4, engine::cbrt_core<engine::input_limbs<sym4>>);

    // pow over |y| = |e·ln b| up to 16 (past 42 bits from the log's Hi + Lo).
    using base     = id<"[1/64..64] 1/64 round_half_away">;
    using expo     = id<"[-4..4] 1/8 round_half_away">;
    auto pow_worst = []<int T>() {
        using core   = engine::pow_core<engine::input_limbs<base>,
                                        engine::input_limbs<expo>,
                                        engine::in_mag<expo>,
                                        engine::pow_kmax<base, expo>,
                                        engine::input_bits<base>,
                                        engine::input_bits<expo>>;
        double worst = 0;
        for (std::uint64_t i = 1; i <= static_cast<std::uint64_t>(grid_of<base>.step_count()); i += 7)
            for (std::uint64_t j = 0; j <= static_cast<std::uint64_t>(grid_of<expo>.step_count()); ++j) {
                const base b = base::from_raw(detail::raw_from_offset<base>(i), unsafe);
                const expo e = expo::from_raw(detail::raw_from_offset<expo>(j), unsafe);
                const auto a = core{engine::exact_input(b), engine::exact_input(e)}.template run<150>();
                double     v, bound, y;
                if (!fpk::pow_k<T>::pow(to<double>(b), to<double>(e), v, bound, y))
                    continue;
                worst =
                    std::max(worst, std::fabs(ddk::sub(ddk::dd{v, 0}, ddk::of_fixed(a.Value, a.Scale)).Hi) / bound);
            }
        return worst;
    };
    EXPECT_LE(pow_worst.template operator()<20>(), 1.0) << "pow 20";
    EXPECT_LE(pow_worst.template operator()<52>(), 1.0) << "pow 52";
    EXPECT_LE(pow_worst.template operator()<fpk::full_bits>(), 1.0) << "pow full";

    // atan2 over every pair of a symmetric grid, all four quadrants, the
    // axes and the swapped (|y| > |x|) and π/6-step cases.
    using sq         = id<"[-2..2] 1/16 round_half_away">;
    auto atan2_worst = []<int T>() {
        double              worst = 0;
        const std::uint64_t n     = static_cast<std::uint64_t>(grid_of<sq>.step_count());
        for (std::uint64_t i = 0; i <= n; ++i)
            for (std::uint64_t j = 0; j <= n; ++j) {
                const sq y = sq::from_raw(detail::raw_from_offset<sq>(i), unsafe);
                const sq x = sq::from_raw(detail::raw_from_offset<sq>(j), unsafe);
                if (y == 0 && x == 0)
                    continue;
                const auto a =
                    engine::atan2_core<engine::input_limbs<sq>>{engine::exact_input(y), engine::exact_input(x)}
                        .template run<150>();
                double       bound = 0;
                const double v     = fpk::atan_k<T>::atan2(to<double>(y), to<double>(x), bound);
                worst =
                    std::max(worst, std::fabs(ddk::sub(ddk::dd{v, 0}, ddk::of_fixed(a.Value, a.Scale)).Hi) / bound);
            }
        return worst;
    };
    EXPECT_LE(atan2_worst.template operator()<20>(), 1.0) << "atan2 20";
    EXPECT_LE(atan2_worst.template operator()<36>(), 1.0) << "atan2 36";
    EXPECT_LE(atan2_worst.template operator()<46>(), 1.0) << "atan2 46";
    EXPECT_LE(atan2_worst.template operator()<fpk::full_bits>(), 1.0) << "atan2 full";

    // Coarse outputs get smaller kernels.
    static_assert(fpk::trig_k<engine::fp_target<out8, engine::fp_sin>>::NS < fpk::trig_k<fpk::full_bits>::NS);
    static_assert(fpk::exp_k<engine::fp_target<outdec, engine::fp_exp>>::N < fpk::exp_k<fpk::full_bits>::N);
    static_assert(fpk::log_k<engine::fp_target<out20, engine::fp_log>>::N < fpk::log_k<fpk::full_bits>::N);
    static_assert(fpk::atan_k<engine::fp_target<out20, engine::fp_atan>>::N < fpk::atan_k<fpk::full_bits>::N);
}
    #undef FP_BOUND
#endif

// hypot's integer path holds x² + y² over two different denominators (an
// undersized fraction went wrong past about 2^-46). Checked exactly: with
// x = a/512, y = b/1000 and the result M·2^-48, |M·2^-48 − √(x² + y²)| ≤
// 2^-49 is (2M − 1)²·5^6 ≤ 2^74·P ≤ (2M + 1)²·5^6, P = a²·10^6 + b²·2^18
// (a long double reference is only a double on some targets).
#if defined(__SIZEOF_INT128__) // the reference squares in 128 bits
TEST(MathAdaptiveTest, hypot_on_mixed_grids_at_fine_outputs) {
    using xd   = id<"[-4..4] 1/512 round_half_away">;
    using ym   = id<"[-4..4] 1/1000 round_half_away">;
    using o48  = id<key{grid{{-1024, 1024}, rational{1, std::uint64_t{1} << 48}}, round_half_away}>;
    using u128 = unsigned __int128;
    int bad    = 0;
    for (int i = 0; i <= 4096; i += 97)
        for (int j = 0; j <= 8000; j += 211) {
            const long long a = i - 2048, b = j - 4000;
            const rational  r = static_cast<rational>(
                am::hypot<o48>(test::store<xd>(rational{a, 512}), test::store<ym>(rational{b, 1000})));
            const u128 m2  = u128{r.Num} * ((std::uint64_t{1} << 48) / static_cast<std::uint64_t>(r.Den)) * 2;
            const u128 p74 = u128(static_cast<std::uint64_t>(a * a * 1'000'000 + b * b * (1 << 18))) << 74;
            const u128 lo = m2 == 0 ? 0 : (m2 - 1) * (m2 - 1) * 15625, hi = (m2 + 1) * (m2 + 1) * 15625;
            if (!(lo <= p74 && p74 <= hi))
                ++bad;
        }
    EXPECT_EQ(bad, 0);
}
#endif
} // namespace math_adaptive_tests

// The generated minimax fits (math/detail/minimax.hpp, from Sollya): every
// fit's sampled relative error stays below its certified bound Err and comes
// close to it (a minimax error equioscillates, so its maximum over a fine
// sample is near the supremum). That ties each coefficient set to its own
// bound. The polynomial runs in binary128 from the double coefficients; the
// reference is the dd tier's function (within about 2^-97).
namespace math_minimax_tests {

#ifndef LIBQ_MATH_NO_FP
namespace fpk = q::math::detail::fp;
namespace mm  = fpk::minimax;
namespace ddk = q::math::detail::dd;

namespace {
#ifdef __STDCPP_FLOAT128_T__
using quad = std::float128_t; // (__float128 is x86 only)
#else
using quad = __float128;
#endif

template <std::size_t N>
quad horner(quad z, const std::array<double, N>& c) {
    quad p = c[0];
    for (std::size_t k = 1; k < N; ++k)
        p = p * z + c[k];
    return p;
}
quad of(ddk::dd v) { return static_cast<quad>(v.Hi) + v.Lo; }

// The worst |p/f − 1| over [a, b], in units of the fit's Err.
template <std::size_t N, typename F>
double worst_ratio(const mm::fit<N>& fit, bool odd, double a, double b, F f) {
    constexpr int steps = 4096;
    double        worst = 0;
    for (int i = 0; i <= steps; ++i) {
        const double x = a + (b - a) * i / steps;
        if (x == 0)
            continue;
        const quad p   = odd ? x * horner(static_cast<quad>(x) * x, fit.C) : horner(static_cast<quad>(x), fit.C);
        const quad ref = of(f(ddk::dd{x, 0}));
        const quad rel = (p - ref) / ref;
        worst          = std::max(worst, std::fabs(static_cast<double>(rel)) / fit.Err);
    }
    return worst;
}

template <auto& Fit, typename F>
void expect_fit(const char* name, int n, bool odd, double a, double b, F f) {
    const double r = worst_ratio(Fit, odd, a, b, f);
    EXPECT_LE(r, 1.0) << name << " " << n;
    EXPECT_GE(r, 0.5) << name << " " << n; // the bound belongs to these coefficients
}

template <int Min, int Max, template <int> class Var, typename F>
void expect_fits(const char* name, bool odd, double a, double b, F f) {
    [&]<int... I>(std::integer_sequence<int, I...>) {
        (expect_fit<Var<Min + I>::value>(name, Min + I, odd, a, b, f), ...);
    }(std::make_integer_sequence<int, Max - Min + 1>{});
}
template <int N>
struct asin_of {
    static constexpr const auto& value = mm::asin_fit<N>;
};
template <int N>
struct exp_of {
    static constexpr const auto& value = mm::exp_fit<N>;
};
template <int N>
struct atanh_of {
    static constexpr const auto& value = mm::atanh_fit<N>;
};
template <int N>
struct atan_of {
    static constexpr const auto& value = mm::atan_fit<N>;
};
} // namespace

TEST(MathMinimaxTest, every_fit_stays_within_and_near_its_certified_bound) {
    expect_fits<mm::asin_min, mm::asin_max, asin_of>("asin", true, 0, 0.5, [](ddk::dd x) { return ddk::full::asin(x); });
    expect_fits<mm::exp_min, mm::exp_max, exp_of>(
        "exp", false, -fpk::r_exp, fpk::r_exp, [](ddk::dd x) { return ddk::full::exp(x); });
    expect_fits<mm::atanh_min, mm::atanh_max, atanh_of>(
        "atanh", true, 0, fpk::f_max, [](ddk::dd x) { return ddk::full::atanh(x); });
    expect_fits<mm::atan_min, mm::atan_max, atan_of>(
        "atan", true, 0, fpk::t_max, [](ddk::dd x) { return ddk::full::atan(x); });
}
#endif
} // namespace math_minimax_tests

// Determinism pins for atan2, atan and hypot: exact outputs (`==`) at corner inputs, the same in every build.
// (An accuracy tolerance would pass a drift below it.) The other functions are pinned by docs/certified.md, whose
// hashes libq.tests.certify compares over every input of a grid in each release build; atan2's and hypot's pairs are
// past its limit of 2^20 inputs there. The values are the correctly rounded ones.
namespace determinism_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// rational{expr} == rational{N, D}  (sign carried in D, as the library encodes it)
#define EXACT(expr, N, D) ASSERT_EQ(rational{(expr)}, (rational{N, D}))

// determinism: hypot across grids and corners
TEST(DeterminismTest, determinism_hypot_across_grids_and_corners) {
    using P1 = id<"[-16..16] 1/65536 round_half_away">;
    using P2 = id<"[-4..4] 1/4096 round_half_away">;

    EXACT(math::hypot(P1{0}, P1{0}), 0, 1);              // origin
    EXACT(math::hypot(P1{3}, P1{4}), 5, 1);              // 3-4-5
    EXACT(math::hypot(P1{5}, P1{0}), 5, 1);              // x-axis
    EXACT(math::hypot(P1{0}, P1{7}), 7, 1);              // y-axis
    EXACT(math::hypot(P1{16}, P1{16}), 741455, 32768);   // ~22.627, max magnitude
    EXACT(math::hypot(P1{-16}, P1{-16}), 741455, 32768); // sign-symmetric
    EXACT(math::hypot(P2{3}, P2{4}), 5, 1);
    EXACT(math::hypot(P2{rational{1, 2}}, P2{rational{1, 2}}), 181, 256); // ~0.7071
}

// determinism: atan / atan2 corners across quadrants and axes
TEST(DeterminismTest, determinism_atan_atan2_corners_across_quadrants_and_axes) {
    using AT1 = id<"[-16..16] 1/16384 round_half_away">;
    using AT2 = id<"[-1..1] 1/65536 round_half_away">;

    EXACT(math::atan(AT1{0}), 0, 1);
    EXACT(math::atan(AT1{1}), 3217, 4096);    //  pi/4
    EXACT(math::atan(AT1{-1}), 3217, -4096);  // -pi/4
    EXACT(math::atan(AT1{16}), 24713, 16384); // ~1.5083
    EXACT(math::atan(AT1{-16}), 24713, -16384);
    EXACT(math::atan(AT2{rational{1, 2}}), 15193, 32768); // ~0.4636

    EXACT(math::atan2(AT1{3}, AT1{1}), 1279, 1024);    // Q1
    EXACT(math::atan2(AT1{1}, AT1{-5}), 24119, 8192);  // Q2
    EXACT(math::atan2(AT1{-7}, AT1{-2}), 3787, -2048); // Q3
    EXACT(math::atan2(AT1{-7}, AT1{2}), 2647, -2048);  // Q4
    EXACT(math::atan2(AT1{0}, AT1{4}), 0, 1);          // +x axis
    EXACT(math::atan2(AT1{4}, AT1{0}), 3217, 2048);    // +y axis (pi/2)
}

// tan's domain bounds π by two literals (math/detail/entry.hpp): the engine's own bounds of atan2(0, −1) on 2^-200.
namespace pi_bounds
{
    namespace engine = q::math::detail::engine;
    using q::math::detail::entry::pi_core;
    using q::math::detail::entry::tan_branch::pi_hi;
    using q::math::detail::entry::tan_branch::pi_lo;
    constexpr q::grid_number pi_notch = q::grid_number{1} / q::grid_number{q::detail::grid_int{1} << 200};
    static_assert(engine::lattice_bound<pi_notch, false>(pi_core) == pi_lo);
    static_assert(engine::lattice_bound<pi_notch, true>(pi_core) == pi_hi);
} // namespace pi_bounds
} // namespace determinism_tests

// Pinned defects: each case failed before its fix.
namespace pinned_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// Directed rounding of a result that nears a grid point beyond the precision
// cap: the deep step decides it (tanh(50) floor gave 1).
TEST(MathEngineTest, deep_step_at_the_cap) {
    using F  = id<"[-1..1] 1/65536 round_floor">;
    using C  = id<"[-1..1] 1/65536 round_ceil">;
    using In = id<"[-100..100]">;
    EXPECT_EQ(math::tanh<F>(In{50}), rational(65535, 65536));
    EXPECT_EQ(math::tanh<C>(In{-50}), rational(-65535, 65536));
    using EC = id<"[0..1] 1/1024 round_ceil">;
    EXPECT_EQ((math::exp<EC>(id<"[-100..0]">{-60})), rational(1, 1024));
    using X  = id<key{grid{{0, 1}, per<(std::uint64_t{1} << 40)>}}>;
    using SF = id<key{grid{{0, 1}, per<(std::uint64_t{1} << 40)>}, round_floor}>;
    EXPECT_EQ(test::unwrap(math::sin<SF>(X{rational{3u, std::uint64_t{1} << 40}})).raw(), 2u);
}

// The table tier's slot offset subtracted signed 64-bit value indices: an
// input straddling 2^63 overflowed (not a constant expression; UB at run time).
TEST(MathEngineTest, table_lookup_on_an_input_straddling_two_to_the_63) {
    using X  = id<"[9223372036854775806..9223372036854775908]">;     // 103 slots: a table
    using Xl = id<"[9223372036854775806..9223372036854776908]">;     // too many: computed
    using O  = id<"[0..2] 1/1024 round_half_away">;
    static_assert(math::detail::engine::table_input<X> && !math::detail::engine::table_input<Xl>);
    static_assert(math::atan<O>(X{9223372036854775900u}) == math::atan<O>(Xl{9223372036854775900u}));
    EXPECT_EQ(math::atan<O>(test::store<X>(test::at_run_time(std::uint64_t{9223372036854775900u}))),
              math::atan<O>(Xl{9223372036854775900u}));
    EXPECT_EQ(math::atan<O>(test::store<X>(test::at_run_time(std::uint64_t{9223372036854775806u}))),
              math::atan<O>(Xl{9223372036854775806u}));
}

// tan's error bound grows as tan²: past 2^62 units (|tan| past 2^31) it
// saturated to the 64-bit word, smaller than the real bound, and decide took
// a slot up to 13 off. Near the pole on both sides, against values computed
// exactly (Python Fraction, π to 200 digits).
TEST(MathEngineTest, tan_near_its_pole_with_a_bound_past_64_bits) {
    constexpr std::uint64_t j0 = 7244019458077122842u; // ⌊π/2 · 2^62⌋
    constexpr std::uint64_t p  = std::uint64_t{1} << 62;
    using Lo                   = id<key{grid{{1, rational{j0, p}}, per<p>}}>;
    using Hi                   = id<key{grid{{rational{j0 + 1, p}, 2}, per<p>}}>;
    using O                    = id<"[-1099511627776..1099511627776] 1 round_half_away|clamp">; // ±2^40
    struct row {
        std::uint64_t M; // x = (j0 − M)/2^62 below π/2, (j0 + 1 + M)/2^62 above
        std::int64_t  Below, Above;
    };
    for (const row r : {row{4194304, 1099511527027, -1099511466381},
                        row{5461829, 844348238277, -844348202513},
                        row{12517207, 368427707302, -368427700492},
                        row{354172375, 13021021228, -13021021220}}) {
        const auto m = test::at_run_time(r.M);
        EXPECT_EQ(math::tan<O>(Lo::from_raw(j0 - m - p, unsafe)), r.Below) << r.M;
        EXPECT_EQ(math::tan<O>(Hi::from_raw(m, unsafe)), r.Above) << r.M;
    }
}

// A result next to a rational value v = N/256 by an amount that only the input's grid bounds: the precision cap
// stored v itself, under every mode. The deep step decides the side (Above: past v).
template <policy_flag M> // (clamp: no range of the function to compute)
using next_to = id<key{grid{{-8, 8}, per<256>}, M | clamp}>;

constexpr int rounded_256ths(policy_flag m, int n, bool above) {
    const bool up = m == round_ceil || (m == round_toward_zero && n < 0);
    const bool down = m == round_floor || (m == round_toward_zero && n > 0);
    return above && up ? n + 1 : !above && down ? n - 1 : n;
}

template <policy_flag... M, class F>
void next_to_a_rational(const char* name, F f, int n, bool above) {
    const auto check = [&](auto got, policy_flag m) {
        EXPECT_EQ(got, (rational{rounded_256ths(m, n, above), 256})) << name;
    };
    (check(f.template operator()<next_to<M>>(), M), ...);
}

#define NEXT_TO_ROUNDED(modes, fn, n, above, ...)                                                           \
    next_to_a_rational<modes>(                                                                              \
        #fn " " #__VA_ARGS__,                                                                               \
        []<class O>() {                                                                                     \
            return std::apply([](auto... x) { return math::fn<O>(test::at_run_time(x)...); },               \
                              std::tuple{__VA_ARGS__});                                                     \
        },                                                                                                  \
        n, above)
#define BOTH_WAYS round_floor, round_ceil // (a mode costs its own instantiation)
#define ALL_MODES round_half_away, round_half_even, round_floor, round_ceil, round_toward_zero
#define NEXT_TO(...) NEXT_TO_ROUNDED(BOTH_WAYS, __VA_ARGS__)

// 10^-30 alone on its grid (few bits, a fine notch), and on one around the values below.
constexpr grid_number eps = 1e-30_g;
using tiny_in             = id<key{grid{{-100 * eps, 100 * eps}, eps}}>;
using around              = id<key{grid{{0.5_g, 16}, eps}}>;
using whole               = id<"[-16..16]">;
constexpr tiny_in up{eps}, dn{-eps};
// The same on wide grids, where the deep step counts the bits of the denominator (and of atan2's x) alone.
using wide_in   = id<key{grid{{-1000000, 1000000}, eps}}>;
using open_in   = id<key{grid{{-1 + eps, 1 - eps}, eps}}>;
using from_one  = id<key{grid{{1, 1000000}, eps}}>;
using far_in    = id<key{grid{{-1e40_g, 1e40_g}, 1}}>;
constexpr wide_in wide_up{eps}, wide_dn{-eps};
constexpr open_in open_up{eps}, open_dn{-eps};
constexpr far_in  far_x{1e40_g};

TEST(MathEngineTest, results_next_to_a_rational_value) {
    static_assert(math::atan<next_to<round_ceil>>(up) == per<256> && math::tan<next_to<round_floor>>(dn) == -per<256>);
    // near 0, as their argument
    NEXT_TO(tan, 0, true, up);
    NEXT_TO(tan, 0, false, dn);
    NEXT_TO_ROUNDED(ALL_MODES, atan, 0, true, up);
    NEXT_TO_ROUNDED(ALL_MODES, atan, 0, false, dn);
    NEXT_TO(asin, 0, true, up);
    NEXT_TO(asin, 0, false, dn);
    NEXT_TO(asinh, 0, true, up);
    NEXT_TO(asinh, 0, false, dn);
    NEXT_TO(atanh, 0, true, up);
    NEXT_TO(atanh, 0, false, dn);
    NEXT_TO(atan2, 0, true, up, whole{3});
    NEXT_TO(atan2, 0, false, dn, whole{3});
    // on wide grids
    static_assert(math::asinh<next_to<round_ceil>>(wide_up) == per<256> && math::atan<next_to<round_floor>>(wide_dn) == -per<256>
                  && math::atanh<next_to<round_ceil>>(open_up) == per<256>
                  && math::acosh<next_to<round_ceil>>(from_one{1 + eps}) == per<256>
                  && math::atan2<next_to<round_floor>>(wide_dn, far_x) == -per<256>);
    NEXT_TO_ROUNDED(ALL_MODES, asinh, 0, true, wide_up);
    NEXT_TO_ROUNDED(ALL_MODES, asinh, 0, false, wide_dn);
    NEXT_TO_ROUNDED(ALL_MODES, atan, 0, true, wide_up);
    NEXT_TO_ROUNDED(ALL_MODES, atan, 0, false, wide_dn);
    NEXT_TO_ROUNDED(ALL_MODES, atanh, 0, true, open_up);
    NEXT_TO_ROUNDED(ALL_MODES, atanh, 0, false, open_dn);
    NEXT_TO_ROUNDED(ALL_MODES, acosh, 0, true, from_one{1 + eps});
    NEXT_TO_ROUNDED(ALL_MODES, atan2, 0, true, wide_up, far_x);
    NEXT_TO_ROUNDED(ALL_MODES, atan2, 0, false, wide_dn, far_x);
    // at 1 and the other powers
    NEXT_TO(log, 0, true, around{1 + eps});
    NEXT_TO(log, 0, false, around{1 - eps});
    NEXT_TO_ROUNDED(ALL_MODES, log2, 3 * 256, true, around{8 + eps});
    NEXT_TO_ROUNDED(ALL_MODES, log2, 3 * 256, false, around{8 - eps});
    NEXT_TO(log10, 256, true, around{10 + eps});
    NEXT_TO(log10, 256, false, around{10 - eps});
    NEXT_TO(acosh, 0, true, id<key{grid{{1, 2}, eps}}>{1 + eps});
    NEXT_TO(acos, 0, true, id<key{grid{{-1, 1}, eps}}>{1 - eps});
    NEXT_TO(pow, 2 * 256, true, around{4 + eps}, id<"[-2..2] 1/2">{0.5_g});
    NEXT_TO(pow, 2 * 256, false, around{4 - eps}, id<"[-2..2] 1/2">{0.5_g});
    NEXT_TO(pow, 256, true, id<"[1..10] 1/10">{2.5_g}, up);
    NEXT_TO(pow, 256, false, id<"[1..10] 1/10">{2.5_g}, dn);
    EXPECT_EQ((math::pow_base<2, next_to<round_ceil>>(test::at_run_time(around{1 + eps}))), 2 + per<256>);
    EXPECT_EQ((math::pow_base<10, next_to<round_floor>>(test::at_run_time(dn))), 1 - per<256>);
    // roots, and a sum of squares that is a square and a little more
    NEXT_TO(sqrt, 2 * 256, true, around{4 + eps});
    NEXT_TO(sqrt, 2 * 256, false, around{4 - eps});
    NEXT_TO(cbrt, 2 * 256, true, around{8 + eps});
    NEXT_TO(cbrt, 2 * 256, false, around{8 - eps});
    NEXT_TO(hypot, 5 * 256, true, whole{3}, around{4 + eps});
    NEXT_TO(hypot, 3 * 256, true, whole{3}, up);
    NEXT_TO(hypot, 0, true, up, dn);
}

// tan next to a pole was 0, the slot of its unresolved value; it is past every output's end.
TEST(MathEngineTest, tan_next_to_a_pole_lies_past_the_end) {
    constexpr grid_number below = 1.570796326794896619231321691639751442098_g; // π/2 − 6e-40
    using Lo                    = id<key{grid{{0, below}, 1e-39_g}}>;
    using Hi                    = id<key{grid{{below + 1e-39_g, 2}, 1e-39_g}}>;
    using C                     = id<"[-100..100] 1/256 round_half_away|clamp">;
    constexpr Lo lo{below};
    constexpr Hi hi{below + 1e-39_g};
    static_assert(math::tan<C>(lo) == 100 && math::tan<C>(hi) == -100);
    EXPECT_EQ(math::tan<C>(test::at_run_time(lo)), 100);
    EXPECT_EQ(math::tan<C>(test::at_run_time(hi)), -100);
}

#ifdef LIBQ_SLOW_TESTS // (its constants take 7 s to compile)
// tan onto a notch past 2^-1000: its error bound was a double, ∞/∞ there.
TEST(MathEngineTest, tan_onto_a_notch_past_the_doubles) {
    using fine = id<key{grid{{-2, 2}, 0x1p-1100_g}, round_floor | clamp}>;
    using less = id<key{grid{{-2, 2}, 0x1p-120_g}, round_floor | clamp}>;
    const auto x = test::at_run_time(id<"[-1..1] 1/1024">{0.625_g});
    EXPECT_EQ(less{math::tan<fine>(x)}, math::tan<less>(x));
}
#endif

// An input that its double reads with an error of about its distance to a pole (tan, atanh), or an exponent that
// multiplies the base's error past the result itself (pow): the double tier's bound held to the first order alone,
// and it decided slots that constant evaluation did not give.
TEST(MathEngineTest, an_input_rounded_next_to_a_pole) {
    {
        using In  = id<key{grid{{78591, 78591.65261852906255_g}, 1e-14_g}}>;
        using Out = id<key{grid{{-4000000000000000000_g, 4000000000000000000_g}, 100000000000000_g},
                           round_half_away | clamp}>;
        constexpr In x{78591.65261852906255_g}; // 7e-19 below 25016.5π
        static_assert(math::tan<Out>(x) == 1392400000000000000_g);
        EXPECT_EQ(math::tan<Out>(test::at_run_time(x)), 1392400000000000000_g);
    }
    {
        constexpr grid_number n = 4611686018427388416_g, d = 4611686018427388417_g; // its double is 1 − 2^-52
        using In                = id<key{grid{{0, n / d}, 1536 / d}}>;
        using Out               = id<key{grid{{0, 86.4_g}, 21.6_g}, round_floor}>;
        constexpr In x{n / d};
        static_assert(math::atanh<Out>(x) == 21.6_g); // ½·ln(2^63 + …) = 21.83
        EXPECT_EQ(math::atanh<Out>(test::at_run_time(x)), 21.6_g);
    }
    {
        using B   = id<key{grid{{1, 2}, 1e-17_g}}>;
        using E   = id<"[0..1000000000000000000]">;
        using Out = id<key{grid{{0, 4000000000000000000_g}, 50000000}, round_half_away | clamp}>;
        constexpr B b{1 + 33e-17_g}; // its double is 1 + 22.2e-17
        constexpr E e{54043195528445952};
        static_assert(math::pow<Out>(b, e) == 50000000); // e^17.83
        EXPECT_EQ(math::pow<Out>(test::at_run_time(b), test::at_run_time(e)), 50000000);
    }
}

#ifndef LIBQ_MATH_NO_FP // the double kernels
namespace fpk = q::math::detail::fp;
namespace d {
// The full kernels' values.
double fp_cbrt(double x) {
    double b;
    return fpk::pow_k<fpk::full_bits>::cbrt(x, b);
}
double fp_atan2(double y, double x) {
    double b;
    return fpk::atan_k<fpk::full_bits>::atan2(y, x, b);
}
} // namespace d

//---------------------------------------------------------------------------
// math/detail/fp.hpp — cbrt's negative branch
// math/detail/fp.hpp — atan2 on the axes (x == 0)
//---------------------------------------------------------------------------
// dbl: cbrt of negatives and atan2 on the axes
TEST(MathEngineTest, double_kernels_cbrt_of_negatives_and_atan2_on_the_axes) {
    // cbrt(x<0) = -cbrt(-x). Determinism: exact golden outputs (the engine's own
    // polynomial is bit-identical across platforms; the full kernel's log as
    // Hi + Lo lands these cube roots exactly).
    ASSERT_EQ(d::fp_cbrt(-8.0), -2.0);
    ASSERT_EQ(d::fp_cbrt(-27.0), -3.0);
    ASSERT_EQ(d::fp_cbrt(27.0), 3.0);

    // atan2 with x == 0: the y>0 / y<0 / y==0 axis cases (exact constants).
    ASSERT_EQ((d::fp_atan2(1.0, 0.0)), 0x1.921fb54442d18p+0);   // +pi/2
    ASSERT_EQ((d::fp_atan2(-1.0, 0.0)), -0x1.921fb54442d18p+0); // -pi/2
    ASSERT_EQ((d::fp_atan2(0.0, 0.0)), 0.0);                    //  0
    // and the x<0 reflective branch for good measure
    ASSERT_EQ((d::fp_atan2(1.0, -1.0)), 0x1.2d97c7f3321d2p+1);   //  3pi/4
    ASSERT_EQ((d::fp_atan2(-1.0, -1.0)), -0x1.2d97c7f3321d2p+1); // -3pi/4
}
#endif // !LIBQ_MATH_NO_FP

} // namespace pinned_tests
