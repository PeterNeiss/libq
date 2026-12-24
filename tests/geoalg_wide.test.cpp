// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// math::exp, log and sqrt of multivectors on grids past 64 bits, inputs and
// outputs (units/detail/geoalg_exp.hpp, geoalg_log.hpp): the dd tier's full
// kernels against the exact engine, under LIBQ_MATH_INSTRUMENT. Apart from
// geoalg_exp.test.cpp for the build: each case compiles wide tables.

#define LIBQ_MATH_INSTRUMENT 1
#include <q/units.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/math.hpp>

#include <gtest/gtest.h>

#include <cstdint>
#include <random>
#include <type_traits>

namespace q::units::geoalg_wide_tests {
using namespace q;
using q::math::driver;

namespace {
// G(3,0) and its quaternion units.
inline constexpr auto e1 = basis_vector<"e₁", geometric<+1>, {.ascii = "e1"}>;
inline constexpr auto e2 = basis_vector<"e₂", geometric<+1>, {.ascii = "e2"}>;
inline constexpr auto e3 = basis_vector<"e₃", geometric<+1>, {.ascii = "e3"}>;
inline constexpr auto i  = unit<"i", e1 * e2>;
inline constexpr auto j  = unit<"j", e3 * e1>;
inline constexpr auto k  = unit<"k", e2 * e3>;

// A random value of T: one in four next to 0 or small.
template <class T>
T random_part(std::mt19937_64& g) {
    using W = detail::wide_sint<4>;
    const W last{static_cast<W>(grid_of<T>.step_count())}, zero{-static_cast<W>(detail::slot_base<T>)};
    W       u{0};
    for (int limb = 0; limb < 3; ++limb)
        u = (u << 62) + W{static_cast<std::int64_t>(g() >> 2)};
    W slot{u % (last + W{1})};
    if (g() % 4 == 0) // within 2 steps of 0, or a small value
        slot = zero + (g() % 2 == 0 ? W{static_cast<std::int64_t>(g() % 5) - 2} : (slot - zero) >> static_cast<int>(g() % 60));
    if (slot.negative() || last < slot)
        slot = last;
    return T::from_raw(detail::raw_of_slot<T>(slot), unsafe);
}

// exp, log and √ of random values of Dom onto Cod, the dd tier against the exact engine: the same values and the same
// errors, and none that the engine guesses. make(f) builds a value from f(grid), a random number of a grid.
template <class Dom, class Cod, class Make>
void wide_grids_agree(const char* what, Make make) {
#ifndef LIBQ_MATH_NO_FP
    namespace ga = detail::gaexp;
    static_assert(ga::tier_facts<ga::facts<Dom, Cod>>::full_ok && !ga::tier_facts<ga::facts<Dom, Cod>>::lean_ok);
    static_assert(ga::closed_tiers<ga::facts<Dom, Cod>, ga::closed_fn::log>::full_ok);
#endif
    std::mt19937_64 g{17};
    int             bad_exp = 0, bad_log = 0, bad_sqrt = 0;
    const auto      before  = driver.Guesses.load();
    const auto      both    = [](auto f) {
        driver.IntegerOnly = false;
        const auto fast    = f();
        driver.IntegerOnly = true;
        const bool same    = fast == f();
        driver.IntegerOnly = false;
        return same;
    };
    for (int n = 0; n < 300; ++n) {
        const Dom x = make([&]<class T>(std::type_identity<T>) { return random_part<T>(g); });
        bad_exp += !both([&] { return math::exp<Cod>(x); });
        bad_log += !both([&] { return math::log<Cod>(x); });
        bad_sqrt += !both([&] { return math::sqrt<Cod>(x); });
    }
    EXPECT_EQ(bad_exp, 0) << what;
    EXPECT_EQ(bad_log, 0) << what;
    EXPECT_EQ(bad_sqrt, 0) << what;
    EXPECT_EQ(driver.Guesses.load(), before) << what;
}

} // namespace

namespace {
using I             = id<"[-1..1] 0x1p-64 round_half_away">;
using O             = id<"[-64..64] 0x1p-64 round_half_away">;
constexpr auto part = std::type_identity<I>{};
} // namespace

TEST(GeoalgWideTest, wide_grids_agree_with_the_exact_engine) {
    // A boost (a domain error where |b| ≥ s).
    wide_grids_agree<multivector<I, id<quantity_key<e1, I>>>, multivector<O, id<quantity_key<e1, O>>>>(
        "split", [](auto r) { return r(part) + r(part) * e1; });
    // A rotation, onto a decimal notch from doubles.
    using D          = id<"[-1..1] 1/1024 round_half_away">;
    using P          = id<"[-64..64] 1e-24 round_floor">;
    static constexpr auto d = std::type_identity<D>{};
    wide_grids_agree<multivector<D, id<quantity_key<i, D>>>, multivector<P, id<quantity_key<i, P>>>>(
        "complex onto 1e-24", [](auto r) { return r(d) + r(d) * i; });
}

// The same kernels on one blade and on three, 60 s of compile time: in the weekly CI run.
#ifdef LIBQ_SLOW_TESTS
TEST(GeoalgWideTest, rotations_agree_with_the_exact_engine) {
    wide_grids_agree<multivector<I, id<quantity_key<i, I>>>, multivector<O, id<quantity_key<i, O>>>>(
        "complex", [](auto r) { return r(part) + r(part) * i; });
    wide_grids_agree<multivector<I, id<quantity_key<i, I>>, id<quantity_key<j, I>>, id<quantity_key<k, I>>>,
                     multivector<O, id<quantity_key<i, O>>, id<quantity_key<j, O>>, id<quantity_key<k, O>>>>(
        "quaternion", [](auto r) { return r(part) + r(part) * i + r(part) * j + r(part) * k; });
}
#endif
} // namespace q::units::geoalg_wide_tests
