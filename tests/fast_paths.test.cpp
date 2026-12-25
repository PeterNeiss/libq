// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
// The integer fast paths against the exact paths they shortcut: every store,
// conversion and quotient below is computed once by the library's public
// operation (which takes the fast path) and once by the exact wide store or
// exact arithmetic (detail::assign_exact, exact_of), over every value of a
// small grid or a sweep past its limits, under every policy.
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/mdspan.hpp>

#include <gtest/gtest.h>

#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <expected>
#include <limits>
#include <mdspan>
#include <random>
#include <string>
#include <vector>

namespace fast_path_tests {
using namespace q;
namespace bd = q::detail;

// The exact store of v into L under flags F: the value, or the error.
template <class L, policy_flag F, class V>
std::expected<L, error> exact_store(const V& v) {
    error ec{};
    L     l{};
    if constexpr (std::floating_point<V>)
        bd::assign_exact<V>(l, bd::exact_of_double<L>(v), make_policy<F>(ec), bd::no_action{});
    else
        bd::assign_exact<V>(l, bd::exact_of(v), make_policy<F>(ec), bd::no_action{});
    if (ec != error{})
        return std::unexpected{ec};
    return l;
}
// The store under test: try_make(v, F) (checked) or the flag constructor.
template <class L, policy_flag F, class V>
std::expected<L, error> fast_store(const V& v) {
    return L::try_make(v, make_policy<F>());
}
template <class V>
std::string text_of(const V& v) {
    if constexpr (std::floating_point<V>) {
        char buf[64];
        std::snprintf(buf, sizeof buf, "%.17g", v);
        return buf;
    } else
        return to_string(bd::as_rational(v));
}
template <class L, policy_flag F, class V>
void expect_same(const V& v, const char* what) {
    const auto f = fast_store<L, F>(v);
    const auto e = exact_store<L, F>(v);
    ASSERT_EQ(f.has_value(), e.has_value()) << what << " v=" << text_of(v);
    if (f) {
        EXPECT_EQ(f->raw(), e->raw()) << what << " v=" << text_of(v);
    } else {
        EXPECT_EQ(f.error(), e.error()) << what;
    }
}

template <policy_flag F>
void integer_sweep() {
    using n60   = id<"[-600..600] 60">;
    using n72   = id<"[-7..14] 7/2">;
    using un    = id<"[1..601] 60">;
    using half  = id<"[1/2..201/2] 1">;
    using q88   = id<"[0..255] 1/256">;
    using n53   = id<"[-5..5] 5/3">;                      // period·K odd: the parity carries
    using nhalf = id<"[-7/2..9/2] 1">;                    // unanchored below 0
    for (std::int64_t n = -1000; n <= 1000; ++n) {
        expect_same<n60, F>(n, "n60");
        expect_same<n72, F>(n, "n72");
        expect_same<un, F>(n, "un");
        expect_same<half, F>(n, "half");
        expect_same<q88, F>(n, "q88");
        expect_same<n53, F>(n, "n53");
        expect_same<nhalf, F>(n, "nhalf");
    }
}

TEST(FastPathTest, integer_stores_match_the_exact_store) {
    integer_sweep<checked>();
    integer_sweep<round_floor>();
    integer_sweep<round_ceil>();
    integer_sweep<round_toward_zero>();
    integer_sweep<round_half_away>();
    integer_sweep<round_half_even>();
    integer_sweep<clamp>();
    integer_sweep<clamp | round_floor>();
    integer_sweep<wrap>();
    integer_sweep<wrap | round_half_even>();
    integer_sweep<wrap | round_half_away>();
    integer_sweep<wrap | round_toward_zero>();
    integer_sweep<wrap | round_floor>();
    integer_sweep<wrap | round_ceil>();
}

template <class L, class R, policy_flag F>
void num_sweep(const char* what) {
    for (const R r : values<R>)
        expect_same<L, F>(r, what);
}
template <policy_flag F>
void cross_grid() {
    using dec2  = id<"[-50..50] 1/100">;
    using q88   = id<"[0..20] 1/256">;
    using n72   = id<"[-7..14] 7/2">;
    using s32   = id<"[-2000..2000]">;
    using n60   = id<"[-600..600] 60">;
    using dec3  = id<"[-5..5] 1/1000">;
    using q114  = id<"[-1..1] 1/16384">;
    using small = id<"[-10..10]">;
    num_sweep<q88, dec2, F>("dec2->q88");
    num_sweep<n72, q88, F>("q88->n72");
    num_sweep<n60, s32, F>("s32->n60");
    num_sweep<dec3, dec2, F>("dec2->dec3");
    num_sweep<small, s32, F>("s32->small");
    num_sweep<q114, q88, F>("q88->q114");
    // unanchored targets: Lower off the notch's multiples, above and below 0
    using un    = id<"[1..601] 60">;
    using uneg  = id<"[-599..601] 60">;
    using half  = id<"[1/2..201/2] 1">;
    using nhalf = id<"[-7/2..9/2] 1">;
    num_sweep<un, n60, F>("n60->un");
    num_sweep<un, s32, F>("s32->un");
    num_sweep<uneg, s32, F>("s32->uneg");
    num_sweep<half, s32, F>("s32->half");
    num_sweep<half, dec2, F>("dec2->half");
    num_sweep<nhalf, dec2, F>("dec2->nhalf");
    num_sweep<nhalf, small, F>("small->nhalf");
    num_sweep<nhalf, half, F>("half->nhalf");
}

TEST(FastPathTest, cross_grid_stores_match_the_exact_store) {
    cross_grid<round_floor>();
    cross_grid<round_ceil>();
    cross_grid<round_half_away>();
    cross_grid<round_half_even>();
    cross_grid<clamp | round_floor>();
    cross_grid<clamp | round_half_even>();
    cross_grid<wrap | round_half_even>();
    cross_grid<wrap | round_toward_zero>();
    cross_grid<round_toward_zero>();
    cross_grid<clamp | round_half_away>();
    cross_grid<wrap | round_half_away>();
    cross_grid<wrap | round_floor>();
}

// Products stored back onto their factors' grid: a Q16.16 product's
// numerator spans most of int64.
template <policy_flag F>
void products_stored_back() {
    using q1616                   = id<"[-30000..30000] 1/65536">; // raw: value·65536, ±1966080000
    using half                    = id<"[1/2..201/2] 1">;
    constexpr std::int32_t raws[] = {-1966080000,
                                     -1966079999,
                                     -1966014465,
                                     -1966014463,
                                     -1842623211,
                                     -65536,
                                     0,
                                     1,
                                     65536,
                                     33920000,
                                     1966079999,
                                     1966080000};
    for (const std::int32_t a : raws)
        for (const std::int32_t b : raws)
            expect_same<q1616, F>(q1616::from_raw(a, unsafe) * q1616::from_raw(b, unsafe), "q1616*q1616");
    for (const auto a : values<half>)
        for (const auto b : {half{0.5_q}, half{1.5_q}, half{50.5_q}, half{100.5_q}})
            expect_same<half, F>(a * b, "half*half");
}

TEST(FastPathTest, products_stored_back_match_the_exact_store) {
    products_stored_back<round_half_even>();
    products_stored_back<round_floor>();
    products_stored_back<round_toward_zero>();
    products_stored_back<clamp | round_floor>();
    products_stored_back<clamp | round_half_away>();
    products_stored_back<wrap | round_half_even>();
    products_stored_back<wrap | round_toward_zero>();
    products_stored_back<unsafe | round_half_even>();
}

template <policy_flag F>
void double_sweep() {
    using dec2         = id<"[-1000..1000] 1/100">;
    using dec3         = id<"[-50..50] 1/1000">;
    using n60          = id<"[-600..600] 60">;
    using n72          = id<"[-7..14] 7/2">;
    using un           = id<"[1..601] 60">;
    using half         = id<"[1/2..201/2] 1">;
    using s64          = id<"[-4000000000000000000..4000000000000000000]">;
    using deg          = id<"[-180..180) 1/1000">; // limits that no double holds
    using third        = id<"[-1/3..10/3] 1/3">;
    std::uint64_t x    = 0x9e3779b97f4a7c15u;
    auto          next = [&] { return x = x * 6364136223846793005u + 1442695040888963407u; };
    auto          each = [&](double v) {
        expect_same<dec2, F>(v, "dec2");
        expect_same<dec3, F>(v, "dec3");
        expect_same<n60, F>(v, "n60");
        expect_same<n72, F>(v, "n72");
        expect_same<un, F>(v, "un");
        expect_same<half, F>(v, "half");
        expect_same<s64, F>(v, "s64");
        expect_same<deg, F>(v, "deg");
        expect_same<third, F>(v, "third");
    };
    for (int k = -2000; k <= 2000; k += 7) {
        // grid points, ties and their neighbours in double
        for (const double base : {k / 100.0,
                                  (k + 0.5) / 100.0,
                                  k / 1000.0,
                                  (k + 0.5) / 1000.0,
                                  k * 0.5,
                                  k * 7.0 / 4.0,
                                  k * 30.0,
                                  k * 60.0})
            for (const double v : {base, std::nextafter(base, -1e300), std::nextafter(base, 1e300), -base})
                each(v);
    }
    for (int i = 0; i < 4000; ++i) {
        const double u = static_cast<double>(next() >> 11) * 0x1p-53;
        each((u - 0.5) * 2400.0);
        each((u - 0.5) * 9.0e18);
        each((u - 0.5) * 1e13); // past double_slot_reach for some grids
    }
    // around the limits, a period away, and at both ends of double
    for (const double limit : {-1000.0, -180.0, -1.0 / 3, 179.999, 179.9995, 180.0, 10.0 / 3, 3.5, 540.0, 1e17, 0x1p63,
                               0x1p64, 1e300, 5e-324})
        for (const double v : {limit, std::nextafter(limit, -1e301), std::nextafter(limit, 1e301), limit - 0.0005,
                               limit + 0.0005, limit - 1.0 / 6, limit + 1.0 / 6, -limit})
            each(v);
}

TEST(FastPathTest, double_stores_match_the_exact_store) {
    double_sweep<round_floor>();
    double_sweep<round_ceil>();
    double_sweep<round_toward_zero>();
    double_sweep<round_half_away>();
    double_sweep<round_half_even>();
    double_sweep<checked>();
    double_sweep<clamp | round_half_even>();
    double_sweep<clamp>();
}
TEST(FastPathTest, wrapped_doubles_match_the_exact_store) {
    double_sweep<wrap | round_floor>();
    double_sweep<wrap | round_ceil>();
    double_sweep<wrap | round_toward_zero>();
    double_sweep<wrap | round_half_away>();
    double_sweep<wrap | round_half_even>();
}

// to<float>'s tie test reads float's dropped bits off the double: against
// the float round trip (which decides ties at every scale) on random doubles
// and on constructed ties and their neighbours. It may send a tiny value or
// one past float's range to the exact path, but never misses a tie.
TEST(FastPathTest, the_float_tie_test_matches_the_round_trip) {
    auto round_trip = [](double d) {
        const float f = static_cast<float>(d);
        if (!std::isfinite(f))
            return true;
        const double g = static_cast<double>(f) + 2 * (d - static_cast<double>(f));
        return g != static_cast<double>(f) && static_cast<double>(static_cast<float>(g)) == g;
    };
    auto check = [&](double d) {
        if (!std::isfinite(d))
            return;
        const bool bits = bd::narrow_midpoint<float>(d), tie = round_trip(d);
        if (tie) {
            EXPECT_TRUE(bits) << d;
        } else if (std::fabs(d) >= 0x1p-126 && std::fabs(d) <= std::numeric_limits<float>::max()) {
            EXPECT_FALSE(bits) << d;
        }
    };
    std::mt19937_64 g{7};
    for (int i = 0; i < 200000; ++i) {
        check(std::bit_cast<double>(g()));
        const float f = std::bit_cast<float>(static_cast<std::uint32_t>(g()));
        if (std::isfinite(f) && f != 0) {
            const double h = (static_cast<double>(std::nextafter(f, std::numeric_limits<float>::infinity())) +
                              static_cast<double>(f)) /
                             2;
            for (const double d : {h, -h, std::nextafter(h, 0.0), std::nextafter(h, 1e300)})
                check(d);
        }
    }
    for (const double d : {0.0, -0.0, 0x1p-126, 0x1p-127, 0x1.000001p-126, 0x1.fffffep127, 0x1.ffffffp127, 5e-324})
        check(d);
}

// to_string of a binary notch prints from the raw: against the general
// fraction printer over every value.
template <class B>
void binary_text() {
    for (const B b : values<B>) {
        const bd::rational r = bd::as_rational(b);
        EXPECT_EQ(to_string(b), bd::fraction_to_string_u64(r.Den < 0, r.Num, bd::abs_den(r.Den), 0));
    }
}
TEST(FastPathTest, binary_notches_print_as_the_fraction_printer) {
    binary_text<id<"[0..255] 1/256">>();
    binary_text<id<"[-2..2] 1/16384">>();
    binary_text<id<"[-1..1] 1/524288">>();
    binary_text<id<"[-3..5] 1/2">>();
    using q1616 = id<"[-100000..100000] 1/65536">; // a sample
    for (const std::int64_t step : {std::int64_t{0},
                                    std::int64_t{1},
                                    std::int64_t{65535},
                                    std::int64_t{65536},
                                    std::int64_t{6553600000} - 1,
                                    std::int64_t{6553600000},
                                    std::int64_t{6553600001},
                                    std::int64_t{13107200000} - 3,
                                    std::int64_t{13107200000}}) {
        const q1616        b = q1616::from_step(step).value();
        const bd::rational r = bd::as_rational(b);
        EXPECT_EQ(to_string(b), bd::fraction_to_string_u64(r.Den < 0, r.Num, bd::abs_den(r.Den), 0));
    }
}

// dot<Out> sums the products in int64 and rounds once: against the exact
// total stored by the exact store, totals past Out's range included.
template <class Out, policy_flag F>
void dot_sweep(std::mt19937_64& g) {
    using q = id<"[-2..2] 1/16384">;
    for (int trial = 0; trial < 2000; ++trial) {
        std::array<q, 8> a{}, b{};
        for (std::size_t i = 0; i < 8; ++i) {
            a[i] = q::from_raw(static_cast<std::int32_t>(g() % 65537) - 32768, unsafe);
            b[i] = q::from_raw(static_cast<std::int32_t>(g() % 65537) - 32768, unsafe);
        }
        const auto d     = dot<Out>(std::mdspan{a.data(), std::extents<std::size_t, 8>{}},
                                    std::mdspan{b.data(), std::extents<std::size_t, 8>{}});
        auto       exact = a[0] * b[0];
        using E          = id<key{grid{{-32, 32}, per<(std::int64_t{1} << 28)>}, unsafe}>; // the exact total: |Σ| ≤ 32
        E total          = E{exact};
        for (std::size_t i = 1; i < 8; ++i)
            total = E{total + a[i] * b[i]};
        const auto e = exact_store<Out, F>(total);
        if constexpr (requires { d.has_value(); }) {
            ASSERT_EQ(d.has_value(), e.has_value());
            if (d) {
                EXPECT_EQ(d->raw(), e->raw());
            } else {
                EXPECT_EQ(d.error(), e.error());
            }
        } else {
            EXPECT_EQ(d.raw(), e->raw());
        }
    }
}
TEST(FastPathTest, dot_products_round_once_as_the_exact_total) {
    std::mt19937_64 g{11};
    dot_sweep<id<"[-8..8] 1/16384 clamp|round_half_away">, clamp | round_half_away>(g);
    dot_sweep<id<"[-32..32] 1/1000 round_half_even">, round_half_even>(g);
    dot_sweep<id<"[-3..3] 1/100 round_floor">, round_floor>(g); // past the range: overflow
}

TEST(FastPathTest, a_full_int64_source_clamps_and_wraps) {
    using full  = id<key{grid{std::numeric_limits<std::int64_t>::min(), std::numeric_limits<std::int64_t>::max()}}>;
    using small = id<"[-10..10] clamp">;
    using ring  = id<"[-10..10] wrap">;
    for (const std::int64_t v : {std::numeric_limits<std::int64_t>::min(),
                                 std::int64_t{-11},
                                 std::int64_t{-10},
                                 std::int64_t{0},
                                 std::int64_t{10},
                                 std::int64_t{11},
                                 std::int64_t{12345},
                                 std::numeric_limits<std::int64_t>::max()}) {
        const full f = full::from_raw(v, unsafe);
        EXPECT_EQ((small{f}.raw()), (exact_store<small, clamp>(f)->raw())) << v;
        EXPECT_EQ((ring{f}.raw()), (exact_store<ring, wrap>(f)->raw())) << v;
    }
}

TEST(FastPathTest, the_clamp_hook_hears_the_exact_overshoot) {
    using T = id<"[0..100] 1/100 clamp">;
    for (const auto a : values<id<"[0..100] 1/4">>)
        for (const auto b : values<id<"[0..100] 1/4">>) {
            T                  x{a, clamp};
            const bd::rational sum   = *bd::try_add(bd::as_rational(a), bd::as_rational(b));
            bool               fired = false;
            x.on_clamp([&](auto&, const auto& over) {
                fired = true;
                EXPECT_EQ(to<double>(over), static_cast<double>(*bd::try_sub(sum, bd::rational{100}))); // exact: quarters
            }) += T{b, clamp};
            EXPECT_EQ(fired, sum > bd::rational{100});
        }
}

TEST(FastPathTest, a_wide_product_clamps_and_wraps) {
    using s64 = id<"[-4000000000000000000..4000000000000000000]">;
    using c64 = id<"[-4000000000000000000..4000000000000000000] clamp">;
    using w64 = id<"[-4000000000000000000..4000000000000000000] wrap">;
    for (const std::int64_t a : {std::int64_t{-3000000000},
                                 std::int64_t{-7},
                                 std::int64_t{0},
                                 std::int64_t{9},
                                 std::int64_t{2000000000},
                                 std::int64_t{3999999999}})
        for (const std::int64_t b :
             {std::int64_t{-4000000000}, std::int64_t{-1}, std::int64_t{3}, std::int64_t{2000000001}}) {
            c64 x = c64::from_raw(a, unsafe);
            x *= c64::from_raw(b, unsafe);
            const auto exact = exact_store<c64, clamp>(s64::from_raw(a, unsafe) * s64::from_raw(b, unsafe));
            EXPECT_EQ(x.raw(), exact->raw()) << a << " * " << b;
            w64 y = w64::from_raw(a, unsafe);
            y *= w64::from_raw(b, unsafe);
            const auto folded = exact_store<w64, wrap>(s64::from_raw(a, unsafe) * s64::from_raw(b, unsafe));
            EXPECT_EQ(y.raw(), folded->raw()) << a << " * " << b << " (wrap)";
        }
}

template <class X>
long long plain(const X& x) {
    if constexpr (requires { *x; })
        return *x;
    else
        return x;
}
template <class T>
void steps_and_values() {
    for (std::int64_t i = -3; i <= static_cast<std::int64_t>(bd::max_index_of<T>) + 3; ++i) {
        const auto f = T::from_step(i);
        if (i < 0 || i > static_cast<std::int64_t>(bd::max_index_of<T>)) {
            EXPECT_EQ(f.error(), error::overflow);
            continue;
        }
        ASSERT_TRUE(f) << i;
        EXPECT_EQ(static_cast<std::int64_t>(f->step()), i);
        const bd::rational v = bd::as_rational(*f);
        EXPECT_EQ(to<double>(*f), static_cast<double>(v));
        EXPECT_EQ(f->template to<float>(), static_cast<float>(bd::nearest_float<double>(bd::exact_of(*f))));
        EXPECT_EQ(bd::rational(bd::to_value(f->numerator()), bd::to_value(f->denominator())), v);
        EXPECT_EQ((plain(to<long long>(*f, round_floor))), bd::floor(v));
        EXPECT_EQ((plain(to<long long>(*f, round_ceil))), bd::ceil(v));
        EXPECT_EQ((plain(to<long long>(*f, round_half_away))), bd::round(v));
        EXPECT_EQ((plain(to<long long>(*f, round_toward_zero))), bd::trunc(v));
    }
}

TEST(FastPathTest, steps_and_conversions_out_of_lattices) {
    steps_and_values<id<"[-7..14] 7/2">>();
    steps_and_values<id<"[1/2..201/2] 1">>();
    steps_and_values<id<"[1..601] 60">>();
    steps_and_values<id<"[-2..2] 1/1000">>();
    steps_and_values<id<"[0..3] 1/65536">>();
}

template <class A, class B, class Out = id<"[-1000..1000] 1/100 round_half_even">>
void divmod_and_onto() {
    for (const A a : values<A>)
        for (const B b : values<B>) {
            const bd::rational ra = bd::as_rational(a), rb = bd::as_rational(b);
            const auto [q, r]     = divmod(a, b, round_floor);
            const std::int64_t qe = bd::floor(*bd::try_div(ra, rb));
            EXPECT_EQ(bd::to_value(q), qe);
            EXPECT_EQ(bd::as_rational(r), *bd::try_sub(ra, *bd::try_mul(bd::rational{qe}, rb)));
            const std::expected<Out, error> p  = mul<Out>(a, b);
            const auto                      pe = exact_store<Out, round_half_even>(a * b);
            ASSERT_EQ(bool(p), bool(pe));
            if (p) {
                EXPECT_EQ(p->raw(), pe->raw());
            }
            const std::expected<Out, error> d  = div<Out>(a, b);
            const auto                      de = exact_store<Out, round_half_even>(a / b);
            ASSERT_EQ(bool(d), bool(de));
            if (d) {
                EXPECT_EQ(d->raw(), de->raw());
            }
        }
}

// div(a, b, mode) off the native paths: the exact quotient rounded once
// onto the multiples of a's notch, as the exact store rounds a / b.
template <class X>
const auto& value_of(const X& x) {
    if constexpr (requires { x.has_value(); })
        return *x;
    else
        return x;
}
template <class A, class B, policy_flag F>
void div_onto_dividend_notch(const char* what) {
    std::vector<B> divisors;
    if constexpr (notch_of<B> != 0)
        divisors.assign(values<B>.begin(), values<B>.end());
    else // a continuous divisor: a few values
        divisors = {B{1_q}, B{"13/12"_q}, B{"7/3"_q}, B{2.75_q}, B{4_q}};
    for (const A a : values<A>)
        for (const B b : divisors) {
            if (b == 0)
                continue;
            const auto d = div(a, b, make_policy<F>());
            using Q      = std::remove_cvref_t<decltype(value_of(d))>;
            static_assert(notch_of<Q> == notch_of<A>, "the dividend's notch");
            const auto e = exact_store<Q, F>(value_of(a / b));
            ASSERT_TRUE(e.has_value()) << what;
            EXPECT_EQ(value_of(d).raw(), e->raw()) << what << " " << text_of(a) << " / " << text_of(b);
        }
}
template <policy_flag F>
void div_modes() {
    using dec2 = id<"[-3..3] 1/100">;
    using q114 = id<"[-1..1] 1/16384">;
    using n60  = id<"[-600..600] 60">;
    using udec = id<"[1/200..401/200] 1/100">; // unanchored
    using s8   = id<"[-9..9]">;
    using nz   = id<"[1..13]">;
    using d3   = id<"[-2..2] 1/1000">;
    using cont = id<"[1..4] <12>">;
    div_onto_dividend_notch<dec2, s8, F>("dec2/s8");
    div_onto_dividend_notch<dec2, nz, F>("dec2/nz");
    div_onto_dividend_notch<q114, s8, F>("q114/s8");
    div_onto_dividend_notch<n60, d3, F>("n60/d3");
    div_onto_dividend_notch<udec, nz, F>("udec/nz");
    div_onto_dividend_notch<udec, s8, F>("udec/s8");
    div_onto_dividend_notch<dec2, cont, F>("dec2/cont");
}

// x /= b on a type that rounds, off the native paths: the exact quotient
// stored once onto x's own lattice (an unanchored one too), not rounded
// onto multiples of its notch first.
TEST(FastPathTest, a_rounding_type_divides_once_onto_its_lattice) {
    using udec = id<"[1/200..401/200] 1/100 clamp|round_half_even">;
    using nz   = id<"[1..13]">;
    for (const udec a : values<udec>)
        for (const nz b : values<nz>) {
            udec x = a;
            x /= b;
            EXPECT_EQ(x.raw(), (exact_store<udec, clamp | round_half_even>(a / b)->raw()))
                << text_of(a) << " / " << text_of(b);
        }
}

TEST(FastPathTest, div_with_a_mode_rounds_onto_the_dividend_notch) {
    div_modes<round_floor>();
    div_modes<round_ceil>();
    div_modes<round_toward_zero>();
    div_modes<round_half_away>();
    div_modes<round_half_even>();
}

TEST(FastPathTest, divmod_and_rounded_quotients_on_lattices) {
    divmod_and_onto<id<"[-3..3] 1/16">, id<"[1/4..2] 1/4">>();
    divmod_and_onto<id<"[-1..1] 1/100">, id<"[1..9]">>();
    divmod_and_onto<id<"[-70..70] 7">, id<"[1/2..3] 1/2">>();
    // an Out most products and quotients overflow: the error, as the exact store's
    using narrow = id<"[-1..1] 1/100 round_half_even">;
    divmod_and_onto<id<"[-3..3] 1/16">, id<"[1/4..2] 1/4">, narrow>();
    divmod_and_onto<id<"[-70..70] 7">, id<"[1/2..3] 1/2">, narrow>();
}

TEST(FastPathTest, exact_cast_and_the_predicates_match_the_exact_store) {
    using n72 = id<"[-7..14] 7/2">;
    using q88 = id<"[0..255] 1/256">;
    for (std::int64_t n = -300; n <= 300; ++n) {
        const auto e = exact_store<n72, checked>(n);
        const auto c = exact_cast<n72>(n);
        ASSERT_EQ(bool(c), bool(e)) << n;
        if (!c) {
            EXPECT_EQ(c.error(), e.error()) << n;
        }
        EXPECT_EQ(conversion_overflows<n72>(n), !e && e.error() == error::overflow) << n;
        EXPECT_EQ(conversion_rounds<n72>(n), !e && e.error() == error::rounding_error) << n;
        EXPECT_EQ(conversion_overflows<q88>(n), n < 0 || n > 255) << n;
        EXPECT_FALSE(conversion_rounds<q88>(n)) << n;
    }
}

// The least doubles, whose denominators reach 2^1074: off the grid is a rounding_error, never a limit's clamp, and
// a directed mode takes them to 0 or its neighbour.
template <class L>
void tiny_doubles() {
    const L up = L::try_make(detail::point_v<notch_of<L>>).value();
    for (const double v : {5e-324, 1e-323, 1.5e-323, 1e-320, 0x1p-1022, 1e-300}) {
        EXPECT_EQ(L::try_make(v), std::unexpected{error::rounding_error}) << v;
        EXPECT_EQ(L::try_make(-v), std::unexpected{error::rounding_error}) << v;
        EXPECT_EQ(L::try_make(v, clamp), std::unexpected{error::rounding_error}) << v;
        EXPECT_EQ(L::try_make(v, round_ceil), up) << v;
        EXPECT_EQ(L::try_make(v, round_floor), 0) << v;
        EXPECT_EQ(L::try_make(-v, round_ceil), 0) << v;
        EXPECT_EQ(L::try_make(-v, round_floor), -up) << v;
        EXPECT_EQ(L::try_make(v, round_half_away), 0) << v;
        EXPECT_FALSE(conversion_overflows<L>(v)) << v;
        EXPECT_TRUE(conversion_rounds<L>(v)) << v;
    }
}
TEST(FastPathTest, the_least_doubles_are_off_the_grid) {
    tiny_doubles<id<"[-4000000000..4000000000] 1/1000003">>();
    tiny_doubles<id<"[-0x1p200..0x1p200] 0x1p-200">>();
    tiny_doubles<id<"[-1/3..1/3] 1/3000000021">>();
    tiny_doubles<id<"[-999999999999/1000000007..999999999999/1000000007] 1/3000000021">>();
}

// Counts in a few limbs (id/detail/count_slot.hpp): a store, a product and a quotient whose integers pass int64,
// against the exact wide fractions, at the ends of both grids, around 0 and at random, under every policy.
// A small grid gives all its values.
template <class T>
std::vector<T> samples(int random) {
    if constexpr (bd::steps_of<T>() < bd::grid_int{64}) {
        std::vector<T> all;
        for (const T x : values<T>)
            all.push_back(x);
        return all;
    }
    static std::mt19937_64 gen{7};
    using W         = bd::wide_sint<4>;
    const W     top = static_cast<W>(bd::steps_of<T>());
    std::vector<W> slots{W{0}, W{1}, W{2}, top / W{2}, top - W{2}, top - W{1}, top};
    if constexpr (lower_of<T> < 0) {
        constexpr W zero = static_cast<W>(bd::floor_quotient(-lower_of<T>, notch_of<T>));
        for (int d = -3; d < 4; ++d)
            slots.push_back(zero + W{d});
    }
    for (int i = 0; i < random; ++i)
        slots.push_back(((W{gen() >> 1} << 64) + W{gen()}) % (top + W{1}));
    std::vector<T> v;
    for (const W& k : slots)
        v.push_back(T::from_raw(bd::raw_of_slot<T>(k), unsafe));
    return v;
}
template <class L, policy_flag F, class K>
std::expected<L, error> exact_value_store(const K& v) {
    error ec{};
    L     l{};
    bd::assign_exact<bd::rational>(l, v, make_policy<F>(ec), bd::no_action{});
    if (ec != error{})
        return std::unexpected{ec};
    return l;
}
template <class V>
auto as_expected(const V& v) {
    if constexpr (bd::is_expected_v<V>)
        return v;
    else
        return std::expected<V, error>{v};
}
template <class L, policy_flag F>
void same_result(const std::expected<L, error>& got, const std::expected<L, error>& want, const auto&... operands) {
    ASSERT_EQ(got.has_value(), want.has_value()) << ((bd::exact_to_string(bd::exact_of(operands)) + " ") + ...) << F;
    if (got)
        EXPECT_EQ(got->raw(), want->raw()) << ((bd::exact_to_string(bd::exact_of(operands)) + " ") + ...) << F;
    else
        EXPECT_EQ(got.error(), want.error()) << F;
}
template <class F>
void under_every_policy(F f) {
    [&]<policy_flag... M>(std::integer_sequence<policy_flag, M...>) {
        (f.template operator()<M | checked>(), ...);
        (f.template operator()<M | clamp>(), ...);
        (f.template operator()<M | wrap>(), ...);
    }(std::integer_sequence<policy_flag, round_toward_zero, round_half_away, round_floor, round_ceil,
                            round_half_even>{});
    f.template operator()<checked>();
    f.template operator()<clamp>();
}
template <class L, class R>
void count_stores() {
    static_assert(bd::assignment<L, R>::template stores_count<round_floor, bd::no_action>);
    const auto v = samples<R>(200);
    under_every_policy([&]<policy_flag F>() {
        if constexpr (bd::may_store<L, R, F>)
            for (const R& x : v)
                same_result<L, F>(fast_store<L, F>(x), exact_store<L, F>(x), x);
    });
}
template <class L, class A, class B>
void count_products() {
    static_assert(bd::product_count<L, A, B, round_floor>::ok);
    const auto a = samples<A>(20);
    const auto b = samples<B>(20);
    under_every_policy([&]<policy_flag F>() {
        for (const A& x : a)
            for (const B& y : b)
                same_result<L, F>(as_expected(mul<L>(x, y, bd::flag<F>{})),
                                  exact_value_store<L, F>(bd::exact_of(x) * bd::exact_of(y)), x, y);
    });
}
template <class L, class A, class B>
void count_quotients() {
    static_assert(bd::quotient_count<L, A, B, round_floor>::ok);
    const auto a = samples<A>(20);
    const auto b = samples<B>(20);
    under_every_policy([&]<policy_flag F>() {
        for (const A& x : a)
            for (const B& y : b)
                if (y != 0)
                    same_result<L, F>(as_expected(div<L>(x, y, bd::flag<F>{})),
                                      exact_value_store<L, F>(bd::exact_of(x) / bd::exact_of(y)), x, y);
    });
}

template <int Bits>
constexpr grid_number power{bd::grid_int{1} << Bits};
using wave50 = id<"[-2..2] 0x1p-50">;
using q16_16 = id<"[-32768..32768) 1/65536">;

TEST(FastPathTest, stores_of_wide_counts_match_the_exact_store) {
    count_stores<wave50, id<"[-4..4] 0x1p-60">>();
    count_stores<id<"[-1..1] 1/1000000007">, id<"[-1.25..1.25] 0x1p-61">>();  // a prime denominator
    count_stores<id<"[-21..21] 7/10000000000">, wave50>();                      // a notch with a numerator
    count_stores<id<"[1/7..50/7] 1/14">, id<"[-1/3..29/3] 1/1000000007000000000">>();       // off 0 on both sides
    count_stores<id<"[0..1000] 0x1p-50">, id<"[-5e8..5e8] 1e-17">>();         // three limbs, past the 64-bit rational
    count_stores<id<"[-9e18..9e18]">, id<"[-0x1p100..0x1p100] 1/1000">>();    // a wide raw
}
TEST(FastPathTest, products_of_wide_counts_match_the_exact_store) {
    count_products<wave50, wave50, wave50>();
    count_products<id<"[-2500..2500] 1e-15">, id<"[-50..50] 1e-17">, id<"[-50..50] 1e-17">>();
    count_products<id<"[0..0x1p36] 0x1p-4">, id<"[0..262144] 0x1p-14">, id<"[0..262144] 0x1p-14">>();
    count_products<id<"[-10..10] 1/3">, id<"[1/7..50/7] 1/14">, wave50>();
    count_products<q16_16, q16_16, q16_16>();
    count_products<id<"[-60000..60000] 0x1p-36">, id<"[-30000..30000] 1/10000">, wave50>(); // Den = 5^4·2^18
    count_products<id<"[-1000..1000] 1/3486784401">, id<"[-9e18..9e18]">, id<"[-9e18..9e18]">>(); // three limbs
}
// The product of two counts of up to 64 bits, exact in two limbs and in more: its signs and its ends.
template <class A, class B>
void exact_products() {
    for (const A& x : samples<A>(40))
        for (const B& y : samples<B>(40))
            EXPECT_EQ(bd::exact_of(x * y), bd::exact_of(x) * bd::exact_of(y))
                << bd::exact_to_string(bd::exact_of(x)) << ' ' << bd::exact_to_string(bd::exact_of(y));
}
TEST(FastPathTest, wide_products_are_exact) {
    using all  = id<"[-9223372036854775808..9223372036854775807]">;
    using upto = id<"[0..18446744073709551615]">; // past int64
    exact_products<all, all>();
    exact_products<all, upto>();
    exact_products<upto, upto>();
    exact_products<wave50, wave50>();
    exact_products<all, id<"[1/7..50/7] 1/14">>();
    exact_products<id<"[-0x1p100..0x1p100] 1/1000">, all>(); // four limbs
}
// The sum of a constant and a rate times a number, a + r·t: its lattice misses 0, so its unit is finer than its notch
// and the raw is an exact quotient, here of 128 bits.
template <class A, class R, class T>
void exact_sums() {
    using term = decltype(R{} * T{});
    using sum  = decltype(A{} + term{});
    constexpr grid_number unit{gcd(bd::unit_of<A>, bd::unit_of<term>)};
    static_assert(bd::divides_units<sum, unit>);
    static_assert(bd::is_wide_int_v<bd::index_work_t<sum, A, unit, term, unit, unit>>);
    for (const T& t : samples<T>(300)) {
        EXPECT_EQ(bd::exact_of(A{} + R{} * t), bd::exact_of(A{}) + bd::exact_of(R{}) * bd::exact_of(t));
        EXPECT_EQ(bd::exact_of(A{} - R{} * t), bd::exact_of(A{}) + -(bd::exact_of(R{}) * bd::exact_of(t)));
    }
}
TEST(FastPathTest, sums_off_zero_are_exact) {
    using t52 = id<"[-50..50] 0x1p-52">;
    exact_sums<id<"[5249/50000]">, id<"[-537899/100000]">, t52>();
    exact_sums<id<"[1157/2000]">, id<"[2645719/2000]">, t52>();
    exact_sums<id<"[-1/3]">, id<"[1000000007]">, t52>();
    exact_sums<id<"[1/3]">, id<"[1/5]">, id<"[-0x1p30..0x1p30] 0x1p-40">>(); // a raw past 64 bits
    exact_sums<id<"[1/7]">, id<"[22/7]">, id<"[-1000000000..1000000000] 1/1000000007">>();
}
// Sums into an unsafe 64-bit number whose exact range passes int64: its low bits, forward and back.
TEST(FastPathTest, unsafe_sums_of_64_bits_match_the_exact_sum) {
    using total = id<"[-9e18..9e18] unsafe">;
    using index = id<"[-1/3..8999999999999999999/3] 1 unsafe">; // counts from its lower limit
    std::mt19937_64 gen{9};
    const auto      run = [&]<class T, class D>(T t, D) {
        auto exact = bd::exact_of(t);
        for (int i = 0; i < 2000; ++i) {
            const std::int64_t r = static_cast<std::int64_t>(gen()) >> 14;
            const D d = D::from_raw(static_cast<bd::raw_t<D>>(std::signed_integral<bd::raw_t<D>> || r > 0 ? r : -r), unsafe);
            if (i % 3 != 0) { // it stays far inside, and the exact sum of the types does not
                t += d;
                exact = exact + bd::exact_of(d);
            } else {
                t -= d;
                exact = exact + -bd::exact_of(d);
            }
            ASSERT_EQ(bd::exact_of(t), exact) << i;
        }
    };
    run(total{0}, id<"[-9e18..9e18]">{});
    run(total{0}, id<"[1000..18000000000000000000]">{}); // a delta that counts from 1000
    run(index::from_raw(1'500'000'000'000'000'000, unsafe), id<"[-9e18..9e18]">{});
}
// Numerators past 64 bits whose divisor is odd·2^s, with s large enough for 64 bits past the shift and just too small,
// and divisors past 64 bits themselves: a product of two.
template <int Bits, int Twos>
using odd_and_twos = id<key{grid{{-power<Bits>, power<Bits>}, bd::rational{1, 625} * grid_number{1} / power<Twos>}}>;
TEST(FastPathTest, constant_divisors_with_twos_match_the_exact_store) {
    using coarse = id<"[-1000..1000] 1/16">;
    [&]<int... D>(std::integer_sequence<int, D...>) {
        (count_stores<coarse, odd_and_twos<12, 28 + 4 * D>>(), ...);
        (count_stores<id<"[-60000..60000] 0x1p-36">, odd_and_twos<13 + D, 54>>(), ...);
    }(std::make_integer_sequence<int, 6>{});
}
// R's values at every half notch of L around 0, and up to three of R's own steps beside it.
template <class L, class R>
void next_to_ties() {
    using W = bd::wide_sint<4>;
    const W zero = static_cast<W>(bd::exact_quotient(-lower_of<R>, notch_of<R>));
    const W half = static_cast<W>(bd::exact_quotient(notch_of<L>, notch_of<R> * grid_number{2}));
    under_every_policy([&]<policy_flag F>() {
        if constexpr (bd::may_store<L, R, F>)
            for (int k = -7; k <= 7; ++k)
                for (int d = -3; d <= 3; ++d) {
                    const R x = R::from_raw(bd::raw_of_slot<R>(zero + W{k} * half + W{d}), unsafe);
                    same_result<L, F>(fast_store<L, F>(x), exact_store<L, F>(x), x);
                }
    });
}
template <int Twos>
using past_64_bits = id<key{grid{{grid_number{-2}, grid_number{2}},
                                 grid_number{1} / (grid_number{81} * grid_number{298023223876953125} * power<Twos>)}}>;
TEST(FastPathTest, constant_divisors_past_64_bits_match_the_exact_store) {
    count_stores<id<"[-1..1] 0x1p-50">, past_64_bits<43>>();
    count_stores<id<"[-1..1] 0x1p-20">, past_64_bits<10>>();
    count_stores<id<"[-1..1] 1/1000">, past_64_bits<3>>();
    next_to_ties<id<"[-1..1] 0x1p-40">, past_64_bits<43>>();
    next_to_ties<id<"[-1..1] 0x1p-8">, past_64_bits<10>>();
    next_to_ties<id<"[-60000..60000] 0x1p-36">, odd_and_twos<13, 54>>(); // and one of 64 bits past a shift
}
TEST(FastPathTest, quotients_of_wide_counts_match_the_exact_store) {
    count_quotients<q16_16, q16_16, q16_16>();
    count_quotients<id<"[0..262144] 0x1p-14">, id<"[-0x1p28..0x1p28] 0x1p-12">, id<"[-0x1p24..0x1p24] 0x1p-20">>();
    count_quotients<id<"[-10..10] 1/3">, wave50, id<"[-1..1] 1/1000">>();
    count_quotients<id<"[-9e18..9e18]">, id<"[-9e18..9e18]">, id<"[-1000..1000] 1/8">>();
    count_quotients<id<"[-100..100] 1/7">, id<"[1/7..50/7] 1/14">, id<"[-9/2..11/2]">>();
    // periods of 2^k: a mask folds them
    count_quotients<id<"[-0x1p20..0x1p20) 1/4096">, q16_16, q16_16>();
    count_quotients<id<"[-3..4]">, id<"[-1e9..1e9] 1/4">, id<"[-1000..1000] 1/8">>();
    count_quotients<id<"[0..0x1p40) 1/1024">, id<"[-1e9..1e9] 1/4">, id<"[-1000..1000] 1/8">>();
}
// Small counts, every value of both grids: the 32-bit lanes, and the quotients through a double.
TEST(FastPathTest, small_counts_match_the_exact_store) {
    using half   = id<"[-7..7] 1/2">;
    using third  = id<"[-5/3..4] 1/3">;
    using whole  = id<"[-20..20]">;
    using narrow = id<"[-1..3/2] 1/4">;         // most values pass its limits
    using off    = id<"[-7/3..29/3] 1/2">;      // off 0
    using above  = id<"[3..21] 3/2">;
    count_stores<narrow, id<"[-5..5] 1/12">>();
    count_stores<off, id<"[-5..5] 1/12">>();
    count_stores<above, id<"[-9/2..9/2] 1/7">>();
    count_stores<id<"[-5..5] 5/3">, whole>();
    count_products<narrow, half, third>();
    count_products<off, whole, third>();
    count_products<above, half, half>();
    count_products<id<"[-3..3] 1/7">, off, narrow>();
    count_quotients<narrow, half, third>();
    count_quotients<whole, half, narrow>();
    count_quotients<id<"[0..5] 1/3">, id<"[0..9] 1/2">, id<"[1..12]">>();
    count_quotients<id<"[-3..3] 1/5">, off, whole>();
}
// The store into an error_set, without a branch, in the narrowest integers: against the checked one, for raws of every
// width, with offsets and factors between the two grids.
template <class L, class R>
void recorded_stores() {
    const auto v = samples<R>(200);
    for (const L& before : {samples<L>(0).front(), samples<L>(0).back()})
        for (const R& x : v) {
            error_set set;
            L         got     = before;
            got.on_error(set) = x;
            const auto want = L::try_make(x);
            EXPECT_EQ(got, want.value_or(before)) << bd::exact_to_string(bd::exact_of(x));
            EXPECT_EQ(set.empty(), want.has_value()) << bd::exact_to_string(bd::exact_of(x));
            if (!want) {
                EXPECT_TRUE(set.contains(want.error()));
            }
        }
}
TEST(FastPathTest, stores_into_an_error_set_match_the_checked_store) {
    recorded_stores<id<"[0..200]">, id<"[0..255]">>();
    recorded_stores<id<"[0..200]">, id<"[0..256]">>();
    recorded_stores<id<"[0..200]">, id<"[-1..400]">>();
    recorded_stores<id<"[-100..100]">, id<"[-128..127]">>();
    recorded_stores<id<"[-128..127]">, id<"[-256..254]">>();
    recorded_stores<id<"[-32768..32767]">, id<"[-65536..65534]">>();
    recorded_stores<id<"[0..65535]">, id<"[0..131070]">>();
    recorded_stores<id<"[1000..1100]">, id<"[900..1200]">>();                 // offsets
    recorded_stores<id<"[0..60] 1/4">, id<"[-10..70]">>();                    // a factor of 4
    recorded_stores<id<"[-1000..1000] 1/65536">, id<"[-1001..1001] 1/256">>();
    recorded_stores<id<"[1/2..201/2] 1">, id<"[-7/2..401/2] 1">>();
    recorded_stores<id<"[0..2147483647]">, id<"[-1..2147483648]">>();
    recorded_stores<id<"[-2147483648..2147483647]">, id<"[-4294967296..4294967294]">>();
    recorded_stores<id<"[-4e18..4e18]">, id<"[-4.5e18..4.5e18]">>();
}
// Counts whose numerators end just below and just above 31, 63 and 127 bits, where the work type changes.
template <int Bits>
using about = id<key{grid{{-power<Bits>, power<Bits>}, bd::rational{1, 5}}}>;
template <int Bits>
void bordering_counts() {
    [&]<int... D>(std::integer_sequence<int, D...>) {
        (count_stores<id<"[-1000..1000] 1/8">, about<Bits - 8 + D>>(), ...);
    }(std::make_integer_sequence<int, 5>{});
}
TEST(FastPathTest, counts_at_the_borders_of_the_work_types) {
    bordering_counts<31>();
    bordering_counts<63>();
    bordering_counts<127>();
}
// Doubles next to every tie and every notch of a few steps, at notches that a double holds and at others:
// adding a half before the floor would round the greatest double below 1/2 up.
template <class L, policy_flag F>
void ties_of_doubles() {
    const double notch = bd::point_v<notch_of<L>>.template to<double>();
    for (int k = -9; k <= 9; ++k)
        for (const double at : {k * notch, (k + 0.5) * notch}) {
            double down = at, up = at;
            for (int i = 0; i < 3; ++i) {
                expect_same<L, F>(down, "below");
                expect_same<L, F>(up, "above");
                down = std::nextafter(down, -1e300), up = std::nextafter(up, 1e300);
            }
        }
    expect_same<L, F>(-0.0, "-0");
}
TEST(FastPathTest, doubles_next_to_ties_match_the_exact_store) {
    under_every_policy([]<policy_flag F>() {
        ties_of_doubles<id<"[-100..100]">, F>();
        ties_of_doubles<id<"[-5..5]">, F>();
        ties_of_doubles<id<"[-4..4] 0x1p-20">, F>();
        ties_of_doubles<id<"[-4..4] 1/10">, F>();
        ties_of_doubles<id<"[-0x1p40..0x1p40] 0x1p20">, F>();
        ties_of_doubles<id<"[0..200] 1/3">, F>();
        ties_of_doubles<id<"[-9e18..9e18]">, F>();
        ties_of_doubles<id<"[-64..64] 4">, F>();     // past a notch of 1 the least doubles have no quotient
        ties_of_doubles<id<"[-600..600] 60">, F>();
    });
}
// Notches past 2^-51: v·K in 128 bits.
template <class L, policy_flag F>
void fine_doubles() {
#if LIBQ_HAS_INT128
    static_assert(bd::fine_double_lattice<L>);
#endif
    std::mt19937_64 gen{5};
    ties_of_doubles<L, F>();
    const double lo = bd::point_v<lower_of<L>>.template to<double>(), hi = bd::point_v<upper_of<L>>.template to<double>();
    for (const double at : {lo, hi, 0.0, 1.0, 0.1, 5e-324, 0x1p-1022, 0x1p-120, 0x1p-74, 0x1p-60}) {
        expect_same<L, F>(at, "end");
        expect_same<L, F>(-at, "end");
        expect_same<L, F>(std::nextafter(at, 1e300), "end");
        expect_same<L, F>(std::nextafter(at, -1e300), "end");
    }
    for (int i = 0; i < 300; ++i) {
        const double v = std::ldexp(static_cast<double>(static_cast<std::int64_t>(gen())), -63 - static_cast<int>(gen() % 70));
        expect_same<L, F>(v * hi, "random");
        expect_same<L, F>(v, "random");
    }
}
TEST(FastPathTest, doubles_onto_fine_notches_match_the_exact_store) {
    under_every_policy([]<policy_flag F>() {
        fine_doubles<id<"[-50..50] 1e-17">, F>(); // the slot passes int64
        fine_doubles<id<"[0..1) 1e-18">, F>();
        fine_doubles<id<"[0..200] 1/30000000000000001">, F>();
        fine_doubles<id<"[-5e8..5e8] 1e-10">, F>();
    });
}
// Comparisons whose common units pass 64 bits, of two nums and of a num and a scalar: against the exact values.
template <class A, class B>
void exact_order() {
    for (const A& x : samples<A>(60))
        for (const B& y : samples<B>(60)) {
            const auto a = bd::exact_of(x), b = bd::exact_of(y);
            EXPECT_EQ(x == y, a == b) << bd::exact_to_string(a) << ' ' << bd::exact_to_string(b);
            EXPECT_EQ(x < y, a < b) << bd::exact_to_string(a) << ' ' << bd::exact_to_string(b);
            EXPECT_EQ(y < x, b < a) << bd::exact_to_string(a) << ' ' << bd::exact_to_string(b);
        }
}
TEST(FastPathTest, wide_comparisons_match_the_exact_order) {
    exact_order<id<"[-4..4] 0x1p-60">, id<"[-1..1] 1/1000000007">>();
    exact_order<id<"[-9e18..9e18]">, id<"[-8..8] 0x1p-60">>();
    exact_order<id<"[-0x1p100..0x1p100] 1/1000">, id<"[-5e8..5e8] 1e-17">>();
    exact_order<id<"[-0x1p100..0x1p100] 1/1000">, id<"[-0x1p100..0x1p100] 1/8">>();
    exact_order<id<"[1/7..50/7] 1/14">, id<"[-1/3..29/3] 1/1000000007000000000">>();
}
TEST(FastPathTest, wide_nums_against_scalars) {
    using wide = id<"[-0x1p100..0x1p100] 1/1000">;
    const std::int64_t ends[] = {std::numeric_limits<std::int64_t>::min(), -1, 0, 1, 7,
                                 std::numeric_limits<std::int64_t>::max()};
    for (const wide& x : samples<wide>(100)) {
        const auto a = bd::exact_of(x);
        for (const std::int64_t n : ends) {
            const auto b = bd::exact_of(n);
            EXPECT_EQ(x == n, a == b) << bd::exact_to_string(a) << ' ' << n;
            EXPECT_EQ(x < n, a < b) << bd::exact_to_string(a) << ' ' << n;
            EXPECT_EQ(x > n, b < a) << bd::exact_to_string(a) << ' ' << n;
        }
    }
    for (const std::int64_t n : ends) {
        const wide x{n};
        EXPECT_TRUE(x == n && !(x < n) && !(x > n)) << n;
        EXPECT_TRUE(wide::try_make(0.001_q).value() + x > n) << n;
    }
}
// The hooks still hear of what passes the limits, by the exact overshoot and carry.
TEST(FastPathTest, hooks_of_wide_counts) {
    using fine = id<"[-4..4] 0x1p-60">;
    using fold = id<"[-2..2) 0x1p-50 round_floor">;
    const fine x{3.5_q};
    id<"[-2..2] 0x1p-50 round_floor"> y;
    double over{}, turns{};
    y.on_clamp([&](auto&, auto by) { over = by.template to<double>(); }) = x;
    EXPECT_EQ(y, 2_q);
    EXPECT_EQ(over, 1.5);
    fold z;
    z.on_wrap([&](auto&, auto by) { turns = by.template to<double>(); }) = x;
    EXPECT_EQ(z, -0.5_q);
    EXPECT_EQ(turns, 1);
}
} // namespace fast_path_tests
