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

// exp's quick pass (doubles in, every blade squaring to -1, notches past 2^-47) against the integer path: the same
// values under every rounding mode, down to notches of which its bound is a tenth.
namespace {
template <class Cod, class Dom, class Fn>
void quick_pass_agrees(const char* what, int samples, Fn fn) {
    std::mt19937_64 g{29};
    int             bad{0};
    const auto      before = driver.Guesses.load();
    for (int n = 0; n < samples; ++n) {
        const Dom x = [&]<class... P>(std::type_identity<multivector<P...>>) {
            return Dom{detail::part_of_number<P>(random_part<typename detail::number_traits<P>::number>(g))...};
        }(std::type_identity<Dom>{});
        const auto fast    = fn(x);
        driver.IntegerOnly = true;
        bad += !(fast == fn(x));
        driver.IntegerOnly = false;
    }
    EXPECT_EQ(bad, 0) << what;
    EXPECT_EQ(driver.Guesses.load(), before) << what;
}
template <class Cod, class Dom, bool Quick = true>
void quick_exp_agrees(const char* what, int samples = 4000) {
#ifndef LIBQ_MATH_NO_FP
    static_assert(detail::gaexp::quick_tier<detail::gaexp::facts<Dom, Cod>>::ok == Quick);
#endif
    quick_pass_agrees<Cod, Dom>(what, samples, [](const Dom& x) { return math::exp<Cod>(x); });
}
template <class Cod, class Dom, bool QuickLog = true, bool QuickSqrt = true>
void quick_log_and_sqrt_agree(const char* what, int samples = 4000) {
#ifndef LIBQ_MATH_NO_FP
    namespace ga = detail::gaexp;
    using F      = ga::facts<Dom, Cod>;
    using L      = ga::log_facts<Dom>;
    static_assert(ga::quick_closed<F, ga::closed_fn::log, L>::ok == QuickLog);
    static_assert(ga::quick_closed<F, ga::closed_fn::sqrt, L>::ok == QuickSqrt);
#endif
    quick_pass_agrees<Cod, Dom>(what, samples, [](const Dom& x) { return math::log<Cod>(x); });
    quick_pass_agrees<Cod, Dom>(what, samples, [](const Dom& x) { return math::sqrt<Cod>(x); });
}
template <class T>
using rotation = multivector<T, id<quantity_key<i, T>>>;
template <class T>
using bivector = multivector<id<quantity_key<i, T>>, id<quantity_key<j, T>>, id<quantity_key<k, T>>>;
template <class T>
using quaternion = multivector<T, id<quantity_key<i, T>>, id<quantity_key<j, T>>, id<quantity_key<k, T>>>;
} // namespace
TEST(GeoalgWideTest, the_quick_pass_of_exp_agrees_with_the_integer_path) {
    using near = id<"[-4..4] 1/16384">;
    using fine = id<"[-2..2] 0x1p-44">; // z is no double
    using far  = id<"[-500..500] 1/1024">;
    quick_exp_agrees<rotation<id<"[-64..64] 0x1p-52 round_half_away">>, rotation<near>>("complex, 2^-52");
    quick_exp_agrees<rotation<id<"[-64..64] 0x1p-50 round_floor">>, rotation<fine>>("complex, floor");
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-52 round_half_away">>, bivector<near>>("rotor, 2^-52");
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-52 round_ceil">>, bivector<fine>>("rotor, ceil");
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-58 round_half_even">>, bivector<near>>("rotor, 2^-58", 20'000);
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-58 round_toward_zero">>, bivector<fine>>(
        "rotor, 2^-58, z in two parts", 20'000);
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-52 round_half_away">>, bivector<far>>("rotor, large angles");
    quick_exp_agrees<quaternion<id<"[-8..8] 1e-15 round_half_away">>, bivector<near>>("rotor, a decimal notch");
    quick_exp_agrees<quaternion<id<"[-8..8] 0x1p-55 round_half_away">>, quaternion<fine>>("quaternion, 2^-55", 20'000);
    // A coarser part beside a fine one, and an output of one blade in the other's order: j is e₃e₁ = -e₁e₃.
    using mixed = multivector<id<"[-1..1] 0x1p-20 round_half_away">,
                              id<quantity_key<e1 * e3, id<"[-1..1] 0x1p-54 round_half_away">>>>;
    quick_exp_agrees<mixed, multivector<id<"[-1..0] 1/1024">, id<quantity_key<j, near>>>>("a signed blade");
    // A clamp leaves what is past its ends to the range check.
    quick_exp_agrees<quaternion<id<"[-1/2..1/2] 0x1p-52 round_half_away|clamp">>, bivector<near>>("rotor, clamped");
    // Too fine for its bound; a blade squaring to +1; the double tier's notches.
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-62 round_half_away">>, bivector<near>, false>("rotor, 2^-62", 500);
    using large = id<"[-8192..8192] 0x1p-50 round_half_away">;
    using boost = multivector<large, id<quantity_key<e1, large>>>;
    quick_exp_agrees<boost, multivector<near, id<quantity_key<e1, near>>>, false>("split", 500);
    quick_exp_agrees<quaternion<id<"[-1..1] 0x1p-20 round_half_away">>, bivector<near>, false>("rotor, 2^-20", 500);
}

TEST(GeoalgWideTest, the_quick_passes_of_log_and_sqrt_agree_with_the_integer_path) {
    using near = id<"[-4..4] 1/16384">;
    using fine = id<"[-2..2] 0x1p-44">;
    using far  = id<"[-100000..100000] 1/8">;
    using neg  = id<"[-4..-1/16] 1/16384">;
    quick_log_and_sqrt_agree<rotation<id<"[-64..64] 0x1p-52 round_half_away">>, rotation<near>>("complex, 2^-52");
    quick_log_and_sqrt_agree<rotation<id<"[-64..64] 0x1p-56 round_floor">>, rotation<fine>>("complex, floor");
    quick_log_and_sqrt_agree<rotation<id<"[-1000..1000] 0x1p-50 round_ceil">>, rotation<far>>("complex, large");
    quick_log_and_sqrt_agree<rotation<id<"[-64..64] 1e-15 round_half_even">>, rotation<near>>(
        "complex, a decimal notch");
    quick_log_and_sqrt_agree<rotation<id<"[-8..8] 0x1p-59 round_half_away">>, rotation<near>>(
        "complex, 2^-59", 8'000);
    quick_log_and_sqrt_agree<quaternion<id<"[-64..64] 0x1p-52 round_half_away">>, quaternion<near>>(
        "quaternion, 2^-52");
    quick_log_and_sqrt_agree<quaternion<id<"[-8..8] 0x1p-59 round_toward_zero">>, quaternion<fine>>(
        "quaternion, 2^-59", 8'000);
    quick_log_and_sqrt_agree<quaternion<id<"[-1000..1000] 0x1p-50 round_half_even">>, quaternion<far>>(
        "quaternion, large");
    // A negative scalar part, and an output in the other order of a blade.
    using turned = multivector<neg, id<quantity_key<j, near>>>;
    using out    = id<"[-8..8] 0x1p-54 round_half_away">;
    quick_log_and_sqrt_agree<multivector<out, id<quantity_key<e1 * e3, out>>>, turned>("left of 0");
    // A clamp leaves values past its ends to the integer path.
    quick_log_and_sqrt_agree<rotation<id<"[-1/2..1/2] 0x1p-52 round_half_away|clamp">>, rotation<near>>("clamped");
    // Too fine for the kernel of ln.
    quick_log_and_sqrt_agree<rotation<id<"[-8..8] 0x1p-64 round_half_away">>, rotation<near>, false>(
        "complex, 2^-64", 500);
    // A notch of 1/3: no doubles.
    using thirds = id<"[-4..4] 1/3000">;
    quick_log_and_sqrt_agree<rotation<id<"[-64..64] 0x1p-52 round_half_away">>, rotation<thirds>, false, false>(
        "thirds", 500);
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
