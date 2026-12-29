// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// math::exp of multivectors whose parts commute (units/detail/geoalg_exp_center.hpp): rotors of 4-D space and of
// spacetime, screw motions, and all of 3-D space, against a power series over the blades in long double; the
// exact parts; the double-double path against the integer one; the deduced type and the rules for a named one;
// constant evaluation.

#define LIBQ_MATH_INSTRUMENT 1
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

#include "support.hpp"

#include <gtest/gtest.h>

#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <random>
#include <tuple>
#include <type_traits>
#include <utility>

namespace q::units::geoalg_center_tests {
using namespace q;
using q::math::driver;

namespace {
// Four vectors squaring to +1, three to -1, and a null one, named in this order.
inline constexpr auto n0 = basis_vector<"a0", geometric<0>>;
inline constexpr auto e1 = basis_vector<"e1", geometric<+1>>;
inline constexpr auto e2 = basis_vector<"e2", geometric<+1>>;
inline constexpr auto e3 = basis_vector<"e3", geometric<+1>>;
inline constexpr auto e4 = basis_vector<"e4", geometric<+1>>;
inline constexpr auto g1 = basis_vector<"g1", geometric<-1>>;
inline constexpr auto g2 = basis_vector<"g2", geometric<-1>>;
inline constexpr auto g3 = basis_vector<"g3", geometric<-1>>;

using coef = id<"[-2..2] 1/64">;
template <auto U, class N = coef>
using on = id<quantity_key<U, N>>;
template <policy_flag F>
using out = id<key{grid{{-1048576, 1048576}, 0x1p-24_q}, F}>;

// The parts of the even elements over four vectors, and of all elements over three, in the library's order.
template <auto A, auto B, auto C, auto D, class N = coef>
using even4 = multivector<N, on<A * B, N>, on<A * C, N>, on<A * D, N>, on<B * C, N>, on<B * D, N>,
                          on<C * D, N>, on<A * B * C * D, N>>;
template <auto A, auto B, auto C, class N = coef>
using all3 = multivector<N, on<A, N>, on<B, N>, on<C, N>, on<A * B, N>, on<A * C, N>, on<B * C, N>,
                         on<A * B * C, N>>;
inline constexpr std::array<unsigned, 8> even_masks{0, 3, 5, 9, 6, 10, 12, 15}, all_masks{0, 1, 2, 4, 3, 5, 6, 7};

using parts_ld = std::array<long double, 16>;
struct algebra {
    std::array<int, 4> square;
    // The sign of the product of two basis blades (bit masks), 0 where a null vector meets itself.
    int sign(unsigned a, unsigned b) const {
        int s = 1;
        for (unsigned v = 0; v < 4; ++v)
            if (b >> v & 1) {
                if (__builtin_popcount(a >> (v + 1)) & 1)
                    s = -s;
                if (a >> v & 1)
                    s *= square[v];
                a ^= 1u << v;
            }
        return s;
    }
    parts_ld product(const parts_ld& x, const parts_ld& y) const {
        parts_ld r{};
        for (unsigned a = 0; a < 16; ++a)
            for (unsigned b = 0; b < 16; ++b)
                r[a ^ b] += static_cast<long double>(sign(a, b)) * x[a] * y[b];
        return r;
    }
    parts_ld exp(parts_ld x) const {
        for (long double& v : x)
            v /= 64;
        parts_ld r{1}, t{1};
        for (int k = 1; k < 30; ++k) {
            t = product(t, x);
            for (unsigned a = 0; a < 16; ++a) {
                t[a] /= k;
                r[a] += t[a];
            }
        }
        for (int k = 0; k < 6; ++k)
            r = product(r, r);
        return r;
    }
};

template <class R>
const auto& value(const R& r) {
    if constexpr (requires { r.has_value(); })
        return r.value();
    else
        return r;
}
template <class P>
long double number(const P& p) {
    if constexpr (quantity_like<P>)
        return p.numerical_value_in(unit_type<P::unit>{}).template to<double>();
    else
        return p.template to<double>();
}
template <class X, std::size_t... J>
X make(const std::array<int, 8>& k, std::index_sequence<J...>) {
    return X{detail::part_of_number<std::tuple_element_t<J, typename X::parts_type>>(
        *coef::try_make(rational{k[J], 64}))...};
}

// The parts of exp(x) that are not the reference rounded, over random x (some parts 0, some equal).
template <class X, policy_flag F>
int mismatches(const algebra& g, const std::array<unsigned, 8>& masks, int count) {
    std::mt19937 rng{7};
    int          bad = 0;
    for (int n = 0; n < count; ++n) {
        std::array<int, 8> k{};
        for (int& v : k)
            v = n % 3 == 0   ? static_cast<int>(rng() % 257) - 128
                : rng() % 2 ? 0
                            : 32 * (static_cast<int>(rng() % 5) - 2);
        parts_ld x{};
        for (std::size_t i = 0; i < 8; ++i)
            x[masks[i]] = k[i] / 64.0L;
        const parts_ld want = g.exp(x);
        const auto     r    = math::exp<out<F>>(make<X>(k, std::make_index_sequence<8>{}));
        [&]<std::size_t... J>(std::index_sequence<J...>) {
            const auto check = [&](long double got, long double v) {
                const long double tol = 1e-14L * (1 + std::fabs(v)), step = 0x1p-24L;
                return F == round_floor ? got <= v + tol && v - got < step + tol : std::fabs(got - v) <= step / 2 + tol;
            };
            ((bad += !check(number(std::get<J>(value(r).parts())), want[masks[J]])), ...);
        }(std::make_index_sequence<8>{});
    }
    return bad;
}
} // namespace

TEST(GeoalgExpCenterTest, rotors_of_4d_space) {
    const algebra g{{1, 1, 1, 1}};
    EXPECT_EQ((mismatches<even4<e1, e2, e3, e4>, round_half_away>(g, even_masks, 1500)), 0);
    EXPECT_EQ((mismatches<even4<e1, e2, e3, e4>, round_floor>(g, even_masks, 500)), 0);
}
TEST(GeoalgExpCenterTest, rotors_of_spacetime) {
    const algebra g{{1, -1, -1, -1}};
    EXPECT_EQ((mismatches<even4<e1, g1, g2, g3>, round_half_away>(g, even_masks, 1500)), 0);
    EXPECT_EQ((mismatches<even4<e1, g1, g2, g3>, round_floor>(g, even_masks, 500)), 0);
}
TEST(GeoalgExpCenterTest, screw_motions) {
    const algebra g{{0, 1, 1, 1}};
    EXPECT_EQ((mismatches<even4<n0, e1, e2, e3>, round_half_away>(g, even_masks, 1500)), 0);
    EXPECT_EQ((mismatches<even4<n0, e1, e2, e3>, round_floor>(g, even_masks, 500)), 0);
}
TEST(GeoalgExpCenterTest, all_of_3d_space) {
    EXPECT_EQ((mismatches<all3<e1, e2, e3>, round_half_away>(algebra{{1, 1, 1, 0}}, all_masks, 1500)), 0);
    EXPECT_EQ((mismatches<all3<e1, e2, g1>, round_half_away>(algebra{{1, 1, -1, 0}}, all_masks, 1500)), 0);
}

// The double-double path stores what the integer path does, and leaves it only the parts it can't tell:
// fine and coarse notches, directed rounding, a clamp; arguments from tiny to past the range.
namespace {
using any = id<"[-8..8] 0x1p-26 round_half_away">;
template <class X>
X any_argument(std::mt19937& rng, int n) {
    const auto pick = [&](std::size_t) {
        const double size = n % 4 == 0 ? 8 : n % 4 == 1 ? 1 : std::ldexp(8.0, -static_cast<int>(rng() % 24));
        const double unit = static_cast<double>(rng() % 2001) / 1000 - 1;
        return n % 3 == 0 && rng() % 2 ? any{0_q} : *any::try_make(unit * size);
    };
    return [&]<std::size_t... J>(std::index_sequence<J...>) {
        return X{detail::part_of_number<std::tuple_element_t<J, typename X::parts_type>>(pick(J))...};
    }(std::make_index_sequence<8>{});
}
template <class X, class Out>
void both_paths(int count, int most_by_integers) {
    std::mt19937 rng{11};
    int          integers = 0;
    for (int n = 0; n < count; ++n) {
        const X    x    = any_argument<X>(rng, n);
        const auto runs = driver.IntegerRuns.load();
        const auto fast = math::exp<Out>(x);
        integers += driver.IntegerRuns.load() != runs;
        driver.IntegerOnly.store(true);
        const auto slow = math::exp<Out>(x);
        driver.IntegerOnly.store(false);
        if constexpr (requires { fast.has_value(); }) {
            ASSERT_EQ(fast.has_value(), slow.has_value()) << to_string(x);
            if (!fast)
                continue;
        }
        ASSERT_TRUE(value(fast) == value(slow)) << to_string(x);
    }
    if (q::math::detail::engine::fp_tier_available) {
        EXPECT_LE(integers, most_by_integers);
    }
}
} // namespace
TEST(GeoalgExpCenterTest, both_paths_agree) {
    using fine   = id<"[-1000000..1000000] 0x1p-45 round_half_even">;
    using down   = id<"[-1000000..1000000] 1/1000000000 round_floor">;
    using coarse = id<"[-1..1] 1/100 round_half_away | clamp">;
    using space  = even4<e1, e2, e3, e4, any>;
    using time   = even4<e1, g1, g2, g3, any>;
    using motion = even4<n0, e1, e2, e3, any>;
    both_paths<space, fine>(600, 90);
    both_paths<space, down>(600, 90);
    both_paths<time, fine>(600, 90);
    both_paths<time, coarse>(600, 90);
    both_paths<motion, fine>(600, 90);
    both_paths<motion, down>(600, 90);
}

// A rotor of two planes is the product of the two rotors.
TEST(GeoalgExpCenterTest, two_planes_are_two_rotors) {
    using wide = id<"[-2..2] 0x1p-40 round_half_away">;
    using fine = id<"[-1..1] 0x1p-20 round_half_away">;
    for (int m = -128; m <= 128; m += 32) {
        const auto a    = *coef::try_make(rational{m, 64}) * (e1 * e2);
        const auto b    = *coef::try_make(rational{37 - m / 2, 64}) * (e3 * e4);
        const auto both = math::exp<fine>(a + b);
        const auto each = math::exp<wide>(a) * math::exp<wide>(b);
        const auto far  = [&](auto blade) { return std::fabs(number(part(both, blade)) - number(part(each, blade))); };
        EXPECT_LE(far(one), 0x1.01p-21L);
        EXPECT_LE(far(e1 * e2), 0x1.01p-21L);
        EXPECT_LE(far(e3 * e4), 0x1.01p-21L);
        EXPECT_LE(far(e1 * e2 * e3 * e4), 0x1.01p-21L);
    }
}

// The parts that are rational although others are not, and every tie among them rounded once.
TEST(GeoalgExpCenterTest, exact_parts) {
    using num   = id<"[-8..8] 1/4 round_half_away">;
    using fine  = id<"[-100..100] 0x1p-20 round_half_away">;
    using tie   = id<"[-100..100] round_half_away">;
    const num z = 0_q, h{0.5}, one_and_half{1.5};
    driver.Guesses.store(0);
    // A translation: 1 + y, and a product of null parts.
    EXPECT_EQ(math::exp<fine>(num{3} * (n0 * e1) + z * (e2 * e3)), 1_q + 3_q * (n0 * e1));
    EXPECT_EQ(math::exp<tie>(one_and_half * (n0 * e1) + z * (e2 * e3)), 1_q + 2_q * (n0 * e1));
    // A blade that nothing reaches: 0, with the others transcendental.
    const auto r = math::exp<fine>(z * (e1 * e2) + num{1} * (e3 * e4));
    EXPECT_EQ(part(r, e1 * e2), 0_q);
    EXPECT_EQ(part(r, e1 * e2 * e3 * e4), 0_q);
    // Where the terms with an exponent other than 0 cancel: two parts are ½, the others (e² + 1)/2 and (e² - 1)/2.
    const auto s = value(math::exp<fine>(num{1} + num{1} * (e1 * g1) + h * (n0 * e2) + h * (n0 * e1 * e2 * g1)));
    EXPECT_EQ(part(s, n0 * e2), 0.5_q);
    EXPECT_EQ(part(s, n0 * e1 * e2 * g1), 0.5_q);
    EXPECT_LE(std::fabs(number(part(s, one)) - (std::exp(2.0L) + 1) / 2), 0x1p-21L);
    EXPECT_EQ(driver.Guesses.load(), 0u);
}

TEST(GeoalgExpCenterTest, deduced_type_and_named_types) {
    using angle = id<"[-4..4] 1/1024 round_half_away">;
    // Every part of a rotor of 4-D space is at most 1; the fourth part comes from the product of the planes.
    const auto r = math::exp(angle{1} * (e1 * e2) + angle{0.5} * (e3 * e4));
    using num    = id<"[-1..1] 1/1024 round_half_away">;
    static_assert(std::same_as<std::remove_const_t<decltype(r)>,
                               multivector<num, on<e1 * e2, num>, on<e3 * e4, num>, on<e1 * e2 * e3 * e4, num>>>);
    EXPECT_EQ(to_string(math::exp(angle{0} * (e1 * e2) + angle{0} * (e3 * e4))),
              "1 + 0 e1·e2 + 0 e3·e4 + 0 e1·e2·e3·e4");
    // A type too narrow for some x gives an expected.
    using low = id<"[-1/2..1/2] 1/1024 round_half_away">;
    EXPECT_EQ(math::exp<low>(angle{0} * (e1 * e2) + angle{0} * (e3 * e4)).error(), error::overflow);
    // A screw motion's parts with the null vector grow with the distance.
    const auto m = math::exp(angle{1} * (n0 * e1) + angle{1} * (e2 * e3));
    EXPECT_LE(std::fabs(number(part(m, n0 * e1 * e2 * e3)) - std::sin(1.0L)), 0x1p-11L);
}

TEST(GeoalgExpCenterTest, constant_evaluation) {
    using fine       = id<"[-1..1] 0x1p-30 round_half_away">;
    constexpr auto k = math::exp<fine>(0.5_q * (e1 * e2) + 0.25_q * (e3 * e4));
    const auto     a = id<"[0..1] 1/4">{0.5}, b = id<"[0..1] 1/4">{0.25};
    EXPECT_EQ(k, (math::exp<fine>(a * (e1 * e2) + b * (e3 * e4))));
    // (Quaternions too.)
    constexpr auto q = math::exp<fine>(0.5_q * (e1 * e2) + 0.25_q * (e2 * e3));
    EXPECT_EQ(q, (math::exp<fine>(a * (e1 * e2) + b * (e2 * e3))));
}

// Inputs without a notch, and large arguments.
TEST(GeoalgExpCenterTest, fractions_and_large_arguments) {
    using third = id<"[-2..2] <64>">;
    using fine  = id<"[-1..1] 0x1p-30 round_half_away">;
    const auto r = math::exp<fine>(third{rational{1, 3}} * (e1 * e2) + third{rational{2, 7}} * (e3 * e4));
    EXPECT_LE(std::fabs(number(part(r, one)) - std::cos(1 / 3.0L) * std::cos(2 / 7.0L)), 0x1p-31L);
    using turns = id<"[-1000000..1000000] 1/64">;
    const auto t = math::exp<fine>(turns{123456.5} * (e1 * e2) + turns{-654321.25} * (e3 * e4));
    EXPECT_LE(std::fabs(number(part(t, one)) - std::cos(123456.5L) * std::cos(654321.25L)), 0x1p-31L);
    using big  = id<"[-300..300] 1/64">;
    using huge = id<"[-0x1p1000..0x1p1000] 1/64 round_half_away">;
    const auto  b = value(math::exp<huge>(big{250} * (e1 * g1) + big{1} * (e2 * e3)));
    const auto  v = number(part(b, one)), w = std::cosh(250.0L) * std::cos(1.0L);
    EXPECT_LE(std::fabs(v / w - 1), 1e-15L);
}
} // namespace q::units::geoalg_center_tests
