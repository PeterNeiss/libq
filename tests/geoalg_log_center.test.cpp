// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// math::sqrt and math::log of multivectors whose parts commute (units/detail/geoalg_log_center.hpp):
// 4-D space, spacetime, screw motions, 3-D space and two null vectors, against a table from 60-digit arithmetic;
// the exact parts, the domain, the deduced type, and constant evaluation.

#define LIBQ_MATH_INSTRUMENT 1
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp>

#include "geoalg_log_center_data.hpp"

#include <gtest/gtest.h>

#include <cmath>
#include <cstddef>
#include <span>
#include <tuple>
#include <type_traits>
#include <utility>

namespace q::units::geoalg_log_center_tests {
using namespace q;
using q::detail::rational;
using q::math::driver;

namespace {
inline constexpr auto n0 = basis_vector<"a0", geometric<0>>;
inline constexpr auto n1 = basis_vector<"a1", geometric<0>>;
inline constexpr auto e1 = basis_vector<"e1", geometric<+1>>;
inline constexpr auto e2 = basis_vector<"e2", geometric<+1>>;
inline constexpr auto e3 = basis_vector<"e3", geometric<+1>>;
inline constexpr auto e4 = basis_vector<"e4", geometric<+1>>;
inline constexpr auto g1 = basis_vector<"g1", geometric<-1>>;
inline constexpr auto g2 = basis_vector<"g2", geometric<-1>>;
inline constexpr auto g3 = basis_vector<"g3", geometric<-1>>;

using coef = id<"[-128..128] 1/16">;
template <policy_flag F>
using out = id<key{grid{{-1048576, 1048576}, 0x1p-30_q}, F}>;
template <auto U>
using on = id<quantity_key<U, coef>>;
template <auto A, auto B, auto C, auto D>
using even4 = multivector<coef, on<A * B>, on<A * C>, on<A * D>, on<B * C>, on<B * D>, on<C * D>, on<A * B * C * D>>;
template <auto A, auto B, auto C>
using all3 = multivector<coef, on<A>, on<B>, on<C>, on<A * B>, on<A * C>, on<B * C>, on<A * B * C>>;

template <class X, std::size_t... J>
X make(const row& r, std::index_sequence<J...>) {
    return X{detail::part_of_number<std::tuple_element_t<J, typename X::parts_type>>(
        *coef::try_make(rational{r.X[J], 16}))...};
}
// The parts of an f(x) that are not the table's, and the wrong verdicts on the domain.
template <class X, class Call>
int mismatches(std::span<const row> rows, bool down, Call f) {
    int bad = 0;
    for (const row& r : rows) {
        const auto v = f(make<X>(r, std::make_index_sequence<8>{}));
        if (v.has_value() != r.Ok) {
            ++bad;
            continue;
        }
        if (!r.Ok) {
            bad += v.error() != error::domain_error;
            continue;
        }
        [&]<std::size_t... J>(std::index_sequence<J...>) {
            ((bad += detail::number_of_part(std::get<J>(v->parts())) !=
                     rational{(down ? r.Down : r.Nearest)[J], std::int64_t{1} << 30}),
             ...);
        }(std::make_index_sequence<8>{});
    }
    return bad;
}
template <class X>
void check(std::span<const row> roots, std::span<const row> logs) {
    driver.Guesses.store(0);
    EXPECT_EQ((mismatches<X>(roots, false, [](const X& x) { return math::sqrt<out<round_half_away>>(x); })), 0);
    EXPECT_EQ((mismatches<X>(roots, true, [](const X& x) { return math::sqrt<out<round_floor>>(x); })), 0);
    EXPECT_EQ((mismatches<X>(logs, false, [](const X& x) { return math::log<out<round_half_away>>(x); })), 0);
    EXPECT_EQ((mismatches<X>(logs, true, [](const X& x) { return math::log<out<round_floor>>(x); })), 0);
    EXPECT_EQ(driver.Guesses.load(), 0u);
}
} // namespace

TEST(GeoalgLogCenterTest, space_of_4_dimensions) { check<even4<e1, e2, e3, e4>>(sqrt_space4, log_space4); }
TEST(GeoalgLogCenterTest, spacetime) { check<even4<e1, g1, g2, g3>>(sqrt_spacetime, log_spacetime); }
TEST(GeoalgLogCenterTest, screw_motions) { check<even4<n0, e1, e2, e3>>(sqrt_motions, log_motions); }
TEST(GeoalgLogCenterTest, all_of_3d_space) { check<all3<e1, e2, e3>>(sqrt_space3, log_space3); }
TEST(GeoalgLogCenterTest, two_null_vectors) { check<even4<n0, n1, e1, e2>>(sqrt_two_null, log_two_null); }

// log undoes exp, and √ halves the angles of a rotor.
TEST(GeoalgLogCenterTest, log_and_exp) {
    using angle  = id<"[-2..2] 1/64">;
    using fine   = id<"[-4..4] 0x1p-40 round_half_away">;
    using back   = id<"[-1048576..1048576] 1/1024 round_half_away">;
    const auto x = angle{0.5} * (e1 * e2) + angle{1.25} * (e3 * e4);
    const auto r = math::exp<fine>(x);
    const auto l = math::log<back>(r);
    ASSERT_TRUE(l.has_value());
    EXPECT_EQ(*l, x);
    const auto half = math::sqrt<back>(r);
    ASSERT_TRUE(half.has_value());
    EXPECT_EQ(*half, math::exp<back>(angle{0.25} * (e1 * e2) + angle{0.625} * (e3 * e4)));
}

// Angles in a rational ratio: (1 + e12)² (1 + e34) has the angles π/2 and π/4, so the parts are π/2 and π/4,
// and where they cancel the part is 0, decided without a guess.
TEST(GeoalgLogCenterTest, angles_in_a_ratio) {
    using num  = id<"[-64..64]">;
    using down = id<"[-1048576..1048576] 1/1048576 round_floor">;
    driver.Guesses.store(0);
    const num  two{2};
    const auto r = math::log<down>(two * (e1 * e2) + num{0} * (e3 * e4) + two * (e1 * e2 * e3 * e4));
    ASSERT_TRUE(r.has_value());
    EXPECT_EQ(part(*r, e1 * e2 * e3 * e4), 0_q);
    EXPECT_EQ(part(*r, e1 * e2), (*down::try_make(rational{1647099, 1048576})));
    EXPECT_EQ(part(*r, e3 * e4), (*down::try_make(rational{823549, 1048576})));
    EXPECT_EQ(driver.Guesses.load(), 0u);
}

TEST(GeoalgLogCenterTest, deduced_types_and_domains) {
    using low    = id<"[1..4] 1/64 round_half_away">;
    using turn   = id<"[-1..1] 1/64 round_half_away">;
    const auto x = low{2} + turn{0.5} * (e1 * e2) + turn{0.25} * (e3 * e4);
    const auto r = math::sqrt(x); // the scalar part is above 0, and e1234 has none: no expected
    const auto l = math::log(x);
    static_assert(detail::is_multivector_v<std::remove_cvref_t<decltype(r)>>);
    EXPECT_EQ(r, (math::sqrt<per<64>>(x)));
    EXPECT_NEAR(part(l, one).to<double>(), 0.5 * std::log(4.3125), 0.05);
    // No scalar part that is proven positive: -1 has no root here, as no plane is preferred.
    const turn z{0};
    EXPECT_EQ(math::sqrt(turn{-1} + z * (e1 * e2) + z * (e3 * e4)).error(), error::domain_error);
    EXPECT_EQ(math::log(z + z * (e1 * e2) + z * (e3 * e4)).error(), error::domain_error);
    EXPECT_EQ(to_string(*math::sqrt(z + z * (e1 * e2) + z * (e3 * e4))), "0 + 0 e1·e2 + 0 e3·e4 + 0 e1·e2·e3·e4");
    // Where the blade squares to -1, -1 has the root I.
    EXPECT_EQ(part(*math::sqrt(turn{-1} + z * e1 + z * (e2 * e3)), e1 * e2 * e3), 1_q);
}

TEST(GeoalgLogCenterTest, constant_evaluation) {
    using fine       = id<"[-100..100] 1/1048576 round_half_away">;
    constexpr auto r = math::sqrt<fine>(3_q + 0.5_q * (e1 * e2) + 0.25_q * (e3 * e4));
    constexpr auto l = math::log<fine>(3_q + 0.5_q * (e1 * e2) + 0.25_q * (e3 * e4));
    using c          = id<"[0..3] 1/4">;
    const auto x     = c{3} + c{0.5} * (e1 * e2) + c{0.25} * (e3 * e4);
    EXPECT_EQ(r, math::sqrt<fine>(x));
    EXPECT_EQ(l, math::log<fine>(x));
}
} // namespace q::units::geoalg_log_center_tests
