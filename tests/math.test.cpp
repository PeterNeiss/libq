// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The math functions: exact results on rounding boundaries, the
// inverse hyperbolics, grids rounding toward zero, angles over many turns,
// sign/copysign, and the counting functions.

#include <q/id.hpp>
#include <q/id/casts.hpp>
#include <q/id/detail/numbers.hpp>
#include <q/id/detail/rational.hpp>
#include <q/id/formats.hpp>
#include <q/id/io.hpp>
#include <q/id/predicates.hpp>
#include <q/id/random.hpp>
#include <q/math.hpp>
#include <q/units/math.hpp>

#include <gtest/gtest.h>

#include "support.hpp"

using q::test::exact;

#include <cfloat>
#include <cmath>
#include <compare>
#include <cstdint>
#include <expected>
#include <limits>
#include <numeric>
#include <random>
#include <ranges>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

// The rational results of the math functions, placed on a rounding boundary.
//
// A result can sit on a rounding boundary (a grid point, or a midpoint
// between two) only if it is rational: every boundary is. Each core's exact()
// stores the rational results; every other result is irrational, so the Ziv
// driver decides it at some precision. These tests put each rational result
// on a tie or a grid point and check every rounding mode, at compile time
// (the integer path) and at run time (the double and dd tiers first). A
// missed rational result shows up here as a wrong tie or a wrong side.
// Every input has at least 256 slots: a smaller one would be a compile-time
// table at run time too, and never reach the double and dd tiers.
//
// The lists, with the theorem that makes them complete (rational x):
//   exp, sinh, cosh, tanh                 x = 0             Lindemann–Weierstrass
//   exp2                                  x an integer      2^(p/q) is rational iff q | p
//   log, acosh                            x = 1             Lindemann–Weierstrass
//   log2, log10                           x = 2^k, 10^k     2 and 10 are not perfect powers
//   asinh, atanh, sin, tan, atan, asin    x = 0             Lindemann–Weierstrass
//   cos                                   x = 0             Lindemann–Weierstrass
//   acos                                  x = 1             Lindemann–Weierstrass
//   atan2(y, x)                           y = 0, x > 0      Lindemann–Weierstrass
//   sqrt, cbrt, hypot                     a rational square or cube   rational root theorem
//   pow(b, p/q)                           b^p a q-th power  rational root theorem
//   sin, cos of a degree or a turn        sin, cos ∈ {0, ±1/2, ±1}    Niven
namespace math_exact_tests {
using namespace q;
using namespace q::formats;

namespace am = q::math;
namespace un = q;

namespace {
template <policy_flag M>
using ints = id<key{grid{-64, 64}, M}>;
template <policy_flag M>
using halves = id<key{grid{{-64, 64}, per<2>}, M}>;
template <policy_flag M>
using quarters = id<key{grid{{-64, 64}, per<4>}, M}>;

// A result as an exact value: a num, an expected one, or a quantity's number.
template <class R>
constexpr rational exact_value(const R& r) {
    if constexpr (requires { r.has_value(); })
        return r.has_value() ? exact_value(*r) : rational{-999'999};
    else if constexpr (un::quantity_like<R>)
        return rational{r.numerical_value_in(un::unit_type<R::unit>{})};
    else
        return rational{r};
}

// The result under each rounding mode: nearest (ties away from zero), half
// to even, floor, ceil, toward zero.
struct expected_results {
    rational Nearest, Even, Floor, Ceil, Zero;
};

// F is a captureless lambda []<class O>() { return fn<O>(x); }.
// (Out clamps: pow over a base grid that reaches 0 has no range the library
// bounds, so its named output needs clamp; every result here is in range.)
template <policy_flag M, template <policy_flag> class G, class F>
void expect_mode(rational want, const char* mode) {
    using Out                       = G<M | clamp>;
    static constexpr rational ctime = exact_value(F{}.template operator()<Out>());
    const rational            rtime = exact_value(F{}.template operator()<Out>());
    EXPECT_EQ(ctime, want) << mode << " at compile time";
    EXPECT_EQ(rtime, want) << mode << " at run time";
}

template <template <policy_flag> class G, class F>
void expect_modes(F, expected_results w) {
    expect_mode<round_half_away, G, F>(w.Nearest, "round_half_away");
    expect_mode<round_half_even, G, F>(w.Even, "round_half_even");
    expect_mode<round_floor, G, F>(w.Floor, "round_floor");
    expect_mode<round_ceil, G, F>(w.Ceil, "round_ceil");
    expect_mode<round_toward_zero, G, F>(w.Zero, "round_toward_zero");
}

// A result on a grid point: every mode gives it.
template <template <policy_flag> class G, class F>
void expect_point(F f, rational v) {
    expect_modes<G>(f, {v, v, v, v, v});
}

// The inputs, named by the values the tests store, on notches fine enough for
// at least 256 slots (no table).
using q4  = id<"[-4..4] 1/64">;
using q8  = id<"[-4..4] 1/64">;
using i8  = id<"[-8..8] 1/16">;
using pos = id<"[1/100..1024] 1/100">;
using pq4 = id<"[1/4..4] 1/128">;
using u4  = id<"[-1..1] 1/128">;
using deg = id<"[-360..360]">;
using nq4 = id<"[0..4] 1/64">; // sqrt's and pow's base domain: no negative values
using n8  = id<"[0..8] 1/32">;
template <class... In>
inline constexpr bool no_table = (!math::detail::engine::table_input<In> && ...);
static_assert(no_table<q4, q8, i8, pos, pq4, u4, deg, nq4, n8>);
} // namespace

TEST(MathExactTest, roots_of_squares_and_cubes_are_ties) {
    // √(9/4) = 3/2 and ∛(27/8) = 3/2, between 1 and 2.
    expect_modes<ints>([]<class O>() { return am::sqrt<O>(nq4{2.25}); }, {2, 2, 1, 2, 1});
    expect_modes<ints>([]<class O>() { return am::cbrt<O>(q8{3.375}); }, {2, 2, 1, 2, 1});
    expect_modes<ints>([]<class O>() { return am::cbrt<O>(q8{-3.375}); }, {-2, -2, -2, -1, -1});
    // √(25/4) = 5/2: the even neighbour is 2.
    expect_modes<ints>([]<class O>() { return am::sqrt<O>(id<"[0..8] 1/32">{6.25}); }, {3, 2, 2, 3, 2});
    // hypot(3/2, 2) = 5/2, hypot(−3/2, −2) too.
    expect_modes<ints>([]<class O>() { return am::hypot<O>(q4{1.5}, q4{2}); }, {3, 2, 2, 3, 2});
    expect_modes<ints>([]<class O>() { return am::hypot<O>(q4{-1.5}, q4{-2}); }, {3, 2, 2, 3, 2});
    // √4 = 2 and ∛(−8) = −2: grid points.
    expect_point<ints>([]<class O>() { return am::sqrt<O>(nq4{4}); }, 2);
    expect_point<ints>([]<class O>() { return am::cbrt<O>(i8{-8}); }, -2);
}

TEST(MathExactTest, exp2_of_an_integer) {
    // 2^−1 = 1/2, between 0 and 1; 2^−2 = 1/4 between 0 and 1/2.
    expect_modes<ints>([]<class O>() { return am::exp2<O>(i8{-1}); }, {1, 0, 0, 1, 0});
    expect_modes<halves>([]<class O>() { return am::exp2<O>(i8{-2}); }, {rational{1, 2}, 0, 0, rational{1, 2}, 0});
    expect_point<ints>([]<class O>() { return am::exp2<O>(i8{3}); }, 8);
    expect_point<ints>([]<class O>() { return am::exp2<O>(i8{0}); }, 1);
}

TEST(MathExactTest, logs_of_exact_powers) {
    expect_point<ints>([]<class O>() { return am::log2<O>(pos{8}); }, 3);
    expect_point<ints>([]<class O>() { return am::log2<O>(pq4{0.25}); }, -2);
    expect_point<ints>([]<class O>() { return am::log10<O>(pos{1000}); }, 3);
    expect_point<ints>([]<class O>() { return am::log10<O>(pos{rational{1, 100}}); }, -2);
    expect_point<ints>([]<class O>() { return am::log<O>(pos{1}); }, 0);
}

TEST(MathExactTest, pow_with_a_rational_exponent) {
    using thirds     = id<"[-3..3] 1/3">;
    using half_steps = id<"[-3..3] 1/2">;
    // (1/4)^(1/2) = 1/2: a tie between 0 and 1.
    expect_modes<ints>([]<class O>() { return am::pow<O>(nq4{0.25}, half_steps{0.5}); }, {1, 0, 0, 1, 0});
    // (9/4)^(3/2) = 27/8: a tie between 13/4 and 14/4.
    expect_modes<quarters>([]<class O>() { return am::pow<O>(nq4{2.25}, half_steps{1.5}); },
                           {rational{7, 2}, rational{7, 2}, rational{13, 4}, rational{7, 2}, rational{13, 4}});
    // 8^(2/3) = 4 and 8^(−2/3) = 1/4.
    expect_point<ints>([]<class O>() { return am::pow<O>(n8{8}, thirds{rational{2, 3}}); }, 4);
    expect_modes<halves>([]<class O>() { return am::pow<O>(n8{8}, thirds{rational{-2, 3}}); },
                         {rational{1, 2}, 0, 0, rational{1, 2}, 0});
}

TEST(MathExactTest, zero_and_one_are_exact) {
    // Grid points: a result a hair off 0 or 1 would floor or ceil to a neighbour.
    expect_point<ints>([]<class O>() { return am::exp<O>(i8{0}); }, 1);
    expect_point<ints>([]<class O>() { return am::sin<O>(i8{0}); }, 0);
    expect_point<ints>([]<class O>() { return am::cos<O>(i8{0}); }, 1);
    expect_point<ints>([]<class O>() { return am::atan<O>(i8{0}); }, 0);
    expect_point<ints>([]<class O>() { return am::asin<O>(u4{0}); }, 0);
    expect_point<ints>([]<class O>() { return am::acos<O>(u4{1}); }, 0);
    expect_point<ints>([]<class O>() { return am::atan2<O>(i8{0}, i8{1}); }, 0);
    expect_point<ints>([]<class O>() { return am::sinh<O>(i8{0}); }, 0);
    expect_point<ints>([]<class O>() { return am::cosh<O>(i8{0}); }, 1);
    expect_point<ints>([]<class O>() { return am::tanh<O>(i8{0}); }, 0);
    expect_point<ints>([]<class O>() { return am::asinh<O>(i8{0}); }, 0);
    expect_point<ints>([]<class O>() { return am::acosh<O>(id<"[1..8] 1/64">{1}); }, 0);
    expect_point<ints>(
        []<class O>() { return am::atanh<O>(id<"[-3/4..3/4] 1/256">{0}); }, 0);
}

TEST(MathExactTest, niven_angles_in_degrees) {
    using un::si::degree;
    // sin 30° = cos 60° = 1/2 and sin −30° = −1/2: ties.
    expect_modes<ints>([]<class O>() { return am::sin<O>(un::id<un::quantity_key<degree, deg>>{30, degree}); }, {1, 0, 0, 1, 0});
    expect_modes<ints>([]<class O>() { return am::cos<O>(un::id<un::quantity_key<degree, deg>>{60, degree}); }, {1, 0, 0, 1, 0});
    expect_modes<ints>([]<class O>() { return am::sin<O>(un::id<un::quantity_key<degree, deg>>{-30, degree}); },
                       {-1, 0, -1, 0, 0});
    expect_modes<ints>([]<class O>() { return am::cos<O>(un::id<un::quantity_key<degree, deg>>{240, degree}); },
                       {-1, 0, -1, 0, 0});
    // 0 and ±1: grid points.
    expect_point<ints>([]<class O>() { return am::cos<O>(un::id<un::quantity_key<degree, deg>>{90, degree}); }, 0);
    expect_point<ints>([]<class O>() { return am::sin<O>(un::id<un::quantity_key<degree, deg>>{180, degree}); }, 0);
    expect_point<ints>([]<class O>() { return am::sin<O>(un::id<un::quantity_key<degree, deg>>{-90, degree}); }, -1);
}

// fn<Mode>(x): the rounding mode on the call, for an input whose type has
// none. The output rounds by exactly Mode.
TEST(MathExactTest, mode_on_the_deduced_call) {
    using x_t = id<"[1..16] 1/64">; // no rounding policy
    static_assert(math::sqrt(x_t{2}, round_floor) == 1.40625_q && math::sqrt(x_t{2}, round_ceil) == 1.421875_q);
    static_assert(math::exp(x_t{1.5}, round_floor) < math::exp(x_t{1.5}, round_ceil));
    static_assert(detail::rounding_of(policy_of<decltype(math::sqrt(x_t{2}, round_toward_zero))>) ==
                  detail::round_mode::trunc);
    static_assert(math::pow_base<2>(x_t{3}, round_half_away) == 8);
    static_assert(
        math::atan2(x_t{1}, x_t{1}, round_half_away) ==
        math::atan2(id<"[1..16] 1/64 round_half_away">{1}, id<"[1..16] 1/64 round_half_away">{1}));
    EXPECT_EQ(math::log2(x_t{8}, round_floor), 3);
}
} // namespace math_exact_tests

// math::asinh / acosh / atanh: shared domains, auto output grids, exact anchors,
// and agreement with <cmath> within one output notch on every engine.
namespace inverse_hyperbolic_tests {
using namespace q;
using namespace q::formats;

namespace {
using A                     = id<"[-64..64] 1/1024 round_half_away">;
using C                     = id<"[1..64] 1/1024 round_half_away">;
using T                     = id<"[-0.9990234375..0.9990234375] 1/1024 round_half_away">;
constexpr double notch_size = 1.0 / 1024;

template <class R>
double value(const R& r) {
    return r.template to<double>();
}
} // namespace

TEST(InverseHyperbolicTest, anchors_are_exact_and_constexpr_on_the_integer_engine) {
    static_assert(rational{math::asinh(A{0})} == 0);
    static_assert(rational{math::acosh(C{1})} == 0);
    static_assert(rational{math::atanh(T{0})} == 0);
    EXPECT_EQ(rational{math::asinh(A{0})}, 0);
    EXPECT_EQ(rational{math::acosh(C{1})}, 0);
    EXPECT_EQ(rational{math::atanh(T{0})}, 0);
}

TEST(InverseHyperbolicTest, auto_output_grids_hold_the_endpoint_images) {
    using AR = decltype(math::asinh(A{0}));
    static_assert(lower_of<AR> <= rational{-48523, 10000} &&
                  upper_of<AR> >= rational{48523, 10000}); // asinh(64) ≈ 4.8523
    using CR = decltype(math::acosh(C{1}));
    static_assert(lower_of<CR> == 0 && upper_of<CR> >= rational{48520, 10000}); // acosh(64) ≈ 4.8520
    static_assert(notch_of<CR> == notch_of<C>);
}

TEST(InverseHyperbolicTest, every_engine_matches_cmath_within_one_notch) {
    for (double x = -64; x <= 64; x += 0.5) {
        EXPECT_NEAR(value(math::asinh(test::store<A>(x))), std::asinh(x), notch_size) << x;
    }
    for (double x = 1; x <= 64; x += 0.25) {
        EXPECT_NEAR(value(math::acosh(test::store<C>(x))), std::acosh(x), notch_size) << x;
    }
    for (double x = -0.9990234375; x <= 0.9990234375; x += 0.0625) {
        EXPECT_NEAR(value(math::atanh(test::store<T>(x))), std::atanh(x), notch_size) << x;
    }
    // Near the poles of atanh the ratio form keeps full precision.
    EXPECT_NEAR(value(math::atanh(T{0.9990234375})), std::atanh(0.9990234375), notch_size);
}

TEST(InverseHyperbolicTest, explicit_output_and_decimal_grids) {
    using I = id<"[-20..20] round_half_away">;    // integer grid
    EXPECT_EQ(rational{math::asinh(I{3})}, 2);    // asinh(3) ≈ 1.818 → 2
    using Out = id<"[0..8] 1/256 round_half_away">;
    EXPECT_NEAR(value(math::acosh<Out>(C{2})), std::acosh(2.0), 1.0 / 256);
}
} // namespace inverse_hyperbolic_tests

// Transcendentals need rounding permission. This exercises
// `q::math` on rounding grids: integer-index storage and non-dyadic
// (1/100) grids — using exact
// special values that are bit-exact on both engines and any grid containing them.
namespace math_snap_grids_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

// transcendentals on integer and 1/100 grids
TEST(MathRoundingTest, transcendentals_on_integer_and_hundredth_grids) {
    // round_half_away is a rounding mode.
    using Ang = id<"[-8..8] 1/16384 round_half_away">; // integer-index storage
    ASSERT_EQ(rational{math::sin(Ang{0})}, 0);
    ASSERT_EQ(rational{math::cos(Ang{0})}, 1);
    ASSERT_EQ(rational{math::atan(Ang{0})}, 0);

    using Sq = id<"[0..16] 1/100 round_half_away">; // non-dyadic 1/100 grid
    ASSERT_EQ(rational{math::sqrt(Sq{0})}, 0);
    ASSERT_EQ(rational{math::sqrt(Sq{4})}, 2);

    using Lg = id<"[1..1000] 1/100 round_half_away">;
    ASSERT_EQ(rational{math::log10(Lg{1})}, 0);
    ASSERT_EQ(rational{math::log10(Lg{100})}, 2);

    using Cb = id<"[-8..8] 1/100 round_half_away">;
    ASSERT_EQ(rational{math::cbrt(Cb{0})}, 0);
    ASSERT_EQ(rational{math::cbrt(Cb{8})}, 2);
    ASSERT_EQ(rational{math::cbrt(Cb{-8})}, -2);

    using Hy = id<"[-10..10] 1/100 round_half_away">;
    ASSERT_EQ(rational{math::sinh(Hy{0})}, 0);
    ASSERT_EQ(rational{math::cosh(Hy{0})}, 1);
    ASSERT_EQ(rational{math::tanh(Hy{0})}, 0);

    using Ex = id<"[-4..4] 1/100 round_half_away">;
    ASSERT_EQ(rational{math::exp(Ex{0})}, 1);

    // pow of a positive base: plain; 2^4 snaps exactly onto the 1/100 grid.
    using B = id<"[1..16] 1/100 round_half_away">;
    using E = id<"[-4..8] 1/100 round_half_away">;
    auto p  = math::pow(B{2}, E{4});
    ASSERT_EQ(rational{p}, 16);
}
} // namespace math_snap_grids_tests

// docs/advanced/math-engine.md "Angles over many turns": a wrapping radians grid folds modulo
// span + notch (not 2π); an unwrapped radians angle and a turn phase converted
// at the call do not drift.
namespace math_turns_tests {
using namespace q;
using namespace q::formats;

TEST(MathTurnsTest, a_wrapping_radians_grid_folds_modulo_span_plus_notch) {
    using wrapped = id<"[0..6.28125] 1/64 wrap|round_half_away">;
    using inc_t   = id<"[0..8] 1/64 round_half_away">;
    wrapped w{0};
    w += inc_t{6.296875}; // span + notch: back to 0
    EXPECT_EQ(rational{w}, 0);
    wrapped v{0};
    v += inc_t{6.28125}; // ≈ 2π is not a full fold
    EXPECT_EQ(rational{v}, (rational{201, 32}));
}

TEST(MathTurnsTest, a_turn_phase_wraps_exactly_and_converts_at_the_call) {
    using turn_t  = id<key{grid{{0, 1 - 1.0 / 4096}, per<4096>}, wrap | round_half_away}>;
    using angle_t = id<"[0..8] 1/16384 round_half_away">;
    turn_t       phase{0};
    const turn_t step{rational{777, 4096}};
    for (int k = 0; k < 4096 * 3; ++k)
        phase += step;             // 777·3 whole turns
    EXPECT_EQ(rational{phase}, 0); // no drift

    turn_t     q{0.25};
    const auto s = math::sin<math::unit_amplitude<16384>>(angle_t{q * math::two_pi});
    EXPECT_EQ(rational{s}, 1); // sin(π/2), on the 1/16384 grid
}

TEST(MathTurnsTest, an_unwrapped_radians_angle_stays_exact) {
    using big   = id<"[0..1048576] 1/64 round_half_away">;
    using inc_t = id<"[0..1] 1/64 round_half_away">;
    big   x{0};
    error ec{}; // (a sum the grids cannot prove: reported)
    for (int n = 0; n < 100000; ++n)
        x.on_error(ec) += inc_t{0.25};
    EXPECT_EQ(rational{x}, 25000); // exact after ~4000 turns
    EXPECT_EQ(ec, error{});
}
} // namespace math_turns_tests

// Counting and number theory (math/integer.hpp): factorial, binomial,
// falling_factorial, rising_factorial, multinomial, gcd and lcm. Their result
// grids, every value on small ranges against plain loops and the identities,
// values past 64 bits, the named-output forms and compile-time evaluation. Inputs
// pass through a volatile, so the run-time paths run.
namespace math_integer_tests {
using namespace q;
using namespace q::formats;

using detail::big_int;

namespace {
int at_run_time(int v) {
    volatile int x = v;
    return x;
}

std::uint64_t factorial_ref(std::uint64_t n) {
    std::uint64_t f = 1;
    for (std::uint64_t i = 2; i <= n; ++i)
        f *= i;
    return f;
}
std::uint64_t binomial_ref(std::uint64_t n, std::uint64_t k) {
    if (k > n)
        return 0;
    std::uint64_t c = 1;
    for (std::uint64_t i = 1; i <= k; ++i)
        c = c * (n - k + i) / i;
    return c;
}
std::uint64_t falling_ref(std::uint64_t n, std::uint64_t k) {
    if (k > n)
        return 0;
    std::uint64_t p = 1;
    for (std::uint64_t i = 0; i < k; ++i)
        p *= n - i;
    return p;
}

consteval grid_number g(big_int v) { return grid_number{v}; }
} // namespace

TEST(MathIntegerTest, result_grids) {
    using n20 = id<"[0..20]">;
    static_assert(grid_of<decltype(math::factorial(n20{}))> == grid{1, 2432902008176640000});
    static_assert(grid_of<decltype(math::factorial(id<"[3..5]">{}))> == grid{6, 120});
    static_assert(grid_of<decltype(math::factorial(5_q))> == grid{120});
    static_assert(sizeof(math::factorial(n20{})) == 8);

    // falling: 0 where k can pass n; P(10, 5) at the top.
    static_assert(grid_of<decltype(math::falling_factorial(id<"[0..10]">{}, id<"[0..5]">{}))> == grid{0, 30240});
    static_assert(grid_of<decltype(math::falling_factorial(id<"[5..10]">{}, id<"[0..3]">{}))> == grid{1, 720});
    // rising: 0 when n can be 0 with k ≥ 1.
    static_assert(grid_of<decltype(math::rising_factorial(id<"[0..10]">{}, id<"[0..5]">{}))> == grid{0, 240240});
    static_assert(grid_of<decltype(math::rising_factorial(id<"[2..4]">{}, id<"[1..3]">{}))> == grid{2, 120});
    // binomial: the peak at the k nearest n/2, the least at an end of k's range.
    static_assert(grid_of<decltype(math::binomial(id<"[0..60]">{}, id<"[0..60]">{}))> ==
                  grid{0, 118264581564861424});
    static_assert(grid_of<decltype(math::binomial(id<"[10..20]">{}, id<"[0..5]">{}))> == grid{1, 15504});
    static_assert(grid_of<decltype(math::binomial(id<"[10..20]">{}, id<"[3..4]">{}))> == grid{120, 4845});
    static_assert(grid_of<decltype(math::multinomial(id<"[0..2]">{}, id<"[0..2]">{}))> == grid{1, 6});

    // gcd and lcm keep the lattice their operands share.
    static_assert(grid_of<decltype(math::gcd(id<"[-30..30]">{}, id<"[-30..30]">{}))> == grid{0, 30});
    static_assert(grid_of<decltype(math::gcd(id<"[0..100] 2">{}, id<"[0..100] 4">{}))> == grid{{0, 100}, 2});
    static_assert(grid_of<decltype(math::gcd(id<"[1..30]">{}, id<"[1..30]">{}))> == grid{1, 30});
    static_assert(grid_of<decltype(math::gcd(12_q, 18_q))> == grid{6});
    static_assert(grid_of<decltype(math::lcm(id<"[1..30]">{}, id<"[1..30]">{}))> == grid{1, 900});
    static_assert(grid_of<decltype(math::lcm(id<"[0..5]">{}, id<"[1..5]">{}))> == grid{0, 25});
    static_assert(grid_of<decltype(math::lcm(id<"[2..30] 2">{}, id<"[3..30] 3">{}))> == grid{{6, 900}, 6});
    static_assert(grid_of<decltype(math::lcm(4_q, 6_q))> == grid{12});
}

TEST(MathIntegerTest, compile_time) {
    static_assert(math::factorial(10_q) == 3628800);
    static_assert(math::binomial(49_q, 6_q) == 13983816);
    static_assert(math::falling_factorial(8_q, 3_q) == 336);
    static_assert(math::rising_factorial(5_q, 3_q) == 210);
    static_assert(math::multinomial(1_q, 4_q, 4_q, 2_q) == 34650); // MISSISSIPPI
    static_assert(math::gcd(-12_q, 18_q) == 6 && math::lcm(-4_q, 6_q) == 12);
    static_assert(math::binomial(id<"[0..60]">{60}, id<"[0..60]">{30}) == 118264581564861424);
}

TEST(MathIntegerTest, small_ranges_against_loops) {
    using n60 = id<"[0..60]">;
    for (int n = 0; n <= 20; ++n)
        EXPECT_TRUE(math::factorial(test::store<id<"[0..20]">>(at_run_time(n))) ==
                    factorial_ref(static_cast<std::uint64_t>(n)))
            << n;
    for (int n = 0; n <= 60; ++n)
        for (int k = 0; k <= 60; ++k) {
            const auto c = math::binomial(test::store<n60>(at_run_time(n)), test::store<n60>(at_run_time(k)));
            EXPECT_TRUE(c == binomial_ref(static_cast<std::uint64_t>(n), static_cast<std::uint64_t>(k)))
                << n << " " << k;
            if (k <= n) { // symmetry
                EXPECT_TRUE(c == math::binomial(test::store<n60>(n), test::store<n60>(n - k)));
            }
        }
    using n20 = id<"[0..20]">;
    for (int n = 0; n <= 20; ++n)
        for (int k = 0; k <= 20; ++k) {
            const auto p = math::falling_factorial(test::store<n20>(at_run_time(n)), test::store<n20>(at_run_time(k)));
            EXPECT_TRUE(p == falling_ref(static_cast<std::uint64_t>(n), static_cast<std::uint64_t>(k)))
                << n << " " << k;
            // C(n, k)·k! = P(n, k)
            EXPECT_TRUE(
                math::binomial(test::store<n20>(n), test::store<n20>(k)) * math::factorial(test::store<n20>(k)) == p);
        }
    using n12 = id<"[0..12]">;
    for (int n = 0; n <= 12; ++n)
        for (int k = 0; k <= 12; ++k) {
            const auto r = math::rising_factorial(test::store<n12>(at_run_time(n)), test::store<n12>(at_run_time(k)));
            const std::uint64_t want =
                k == 0   ? 1
                : n == 0 ? 0
                         : falling_ref(static_cast<std::uint64_t>(n + k - 1), static_cast<std::uint64_t>(k));
            EXPECT_TRUE(r == want) << n << " " << k;
        }
    using n8 = id<"[0..8]">;
    for (int a = 0; a <= 8; ++a)
        for (int b = 0; b <= 8; ++b)
            for (int c = 0; c <= 8; ++c) {
                const auto m = math::multinomial(
                    test::store<n8>(at_run_time(a)), test::store<n8>(at_run_time(b)), test::store<n8>(at_run_time(c)));
                const std::uint64_t want =
                    binomial_ref(static_cast<std::uint64_t>(a + b), static_cast<std::uint64_t>(b)) *
                    binomial_ref(static_cast<std::uint64_t>(a + b + c), static_cast<std::uint64_t>(c));
                EXPECT_TRUE(m == want) << a << " " << b << " " << c;
            }
    using z = id<"[-30..30]">;
    for (int a = -30; a <= 30; ++a)
        for (int b = -30; b <= 30; ++b) {
            EXPECT_TRUE(math::gcd(test::store<z>(at_run_time(a)), test::store<z>(at_run_time(b))) == std::gcd(a, b))
                << a << " " << b;
            EXPECT_TRUE(math::lcm(test::store<z>(at_run_time(a)), test::store<z>(at_run_time(b))) == std::lcm(a, b))
                << a << " " << b;
        }
}

TEST(MathIntegerTest, past_64_bits) {
    const auto f25 = math::factorial(test::store<id<"[0..25]">>(at_run_time(25)));
    EXPECT_EQ(to_string(f25), "15511210043330985984000000");
    const auto f100 = math::factorial(test::store<id<"[0..100]">>(at_run_time(100)));
    static_assert(detail::wide_index_storage<std::remove_const_t<decltype(f100)>>);
    EXPECT_EQ(to_string(f100),
              "93326215443944152681699238856266700490715968264381621468592963895217599993229915608941"
              "463976156518286253697920827223758251185210916864000000000000000000000000");
    using n100 = id<"[0..100]">;
    EXPECT_EQ(to_string(math::binomial(test::store<n100>(at_run_time(100)), test::store<n100>(at_run_time(50)))),
              "100891344545564193334812497256");
    // Pascal at C(1000, 500), 300 digits.
    using n1000   = id<"[0..1000]">;
    using n999    = id<"[0..999]">;
    const auto c  = math::binomial(test::store<n1000>(at_run_time(1000)), test::store<n1000>(at_run_time(500)));
    const auto c1 = math::binomial(test::store<n999>(at_run_time(999)), test::store<n999>(at_run_time(499)));
    const auto c2 = math::binomial(test::store<n999>(at_run_time(999)), test::store<n999>(at_run_time(500)));
    EXPECT_TRUE(c == c1 + c2);
    EXPECT_EQ(to_string(c).size(), 300u);
    // P(30, 25) = 30!/5!
    EXPECT_TRUE(math::falling_factorial(test::store<id<"[0..30]">>(at_run_time(30)),
                                        test::store<id<"[0..30]">>(at_run_time(25))) ==
                math::factorial(test::store<id<"[0..30]">>(30)) / 120_q);

    // gcd and lcm of wide values: 2^150·3 and 2^120·9 share 2^120·3.
    using wide         = id<key{grid{0, g(big_int{1} << 160)}}>;
    constexpr auto a   = g((big_int{1} << 150) * big_int{3});
    constexpr auto b   = g((big_int{1} << 120) * big_int{9});
    const wide     wa  = a;
    const wide     wb  = b;
    const auto     gab = math::gcd(wa, wb);
    EXPECT_TRUE(gab == std::cw<g((big_int{1} << 120) * big_int{3})>);
    EXPECT_TRUE(math::lcm(wa, wb) == std::cw<g((big_int{1} << 150) * big_int{9})>);
    // An odd exponent and a power of two are coprime (RSA's e and φ, smaller).
    EXPECT_TRUE(math::gcd(id<"[0..65537]">{65537}, wide{std::cw<g(big_int{1} << 130)>}) == 1);
}

TEST(MathIntegerTest, into_forms) {
    using n10 = id<"[0..10]">;
    EXPECT_TRUE((math::factorial<id<"[0..1000] clamp">>(test::store<n10>(at_run_time(7)))) ==
                1000); // 5040 saturates
    using checked_out = id<"[0..1000]">;
    EXPECT_EQ(math::factorial<checked_out>(test::store<n10>(at_run_time(7))).error(), error::overflow);
    EXPECT_TRUE((math::binomial<id<"[0..255]">>(test::store<n10>(at_run_time(10)),
                                                  test::store<n10>(at_run_time(5)))) == 252);
    EXPECT_TRUE((math::gcd<id<"[0..100]">>(test::store<n10>(at_run_time(4)), test::store<n10>(at_run_time(6)))) ==
                2);
    EXPECT_TRUE((math::lcm<id<"[0..100]">>(test::store<n10>(at_run_time(4)), test::store<n10>(at_run_time(6)))) ==
                12);
    EXPECT_TRUE((math::multinomial<id<"[0..100]">>(test::store<n10>(at_run_time(2)),
                                                     test::store<n10>(at_run_time(2)))) == 6);
    EXPECT_TRUE((math::falling_factorial<id<"[0..100]">>(test::store<n10>(at_run_time(5)),
                                                           test::store<n10>(at_run_time(2)))) == 20);
    EXPECT_TRUE((math::rising_factorial<id<"[0..100]">>(test::store<n10>(at_run_time(5)),
                                                          test::store<n10>(at_run_time(2)))) == 30);
}

// gcd and lcm of fractional lattices: x = a·u, y = b·u for u the gcd of the
// value units (1/6 for halves and thirds), so gcd(x, y) = u·gcd(a, b) and
// lcm(x, y) = u·lcm(a, b), on the lattices uℤ and lcm(1/2, 1/3)ℤ = ℤ.
TEST(MathIntegerTest, fractional_lattices) {
    using halves = id<"[-4..4] 1/2">;
    using thirds = id<"[0..3] 1/3">;
    static_assert(grid_of<decltype(math::gcd(halves{}, thirds{}))> == grid{{0, 4}, rational{1, 6}});
    static_assert(grid_of<decltype(math::lcm(halves{}, thirds{}))> == grid{0, 72}); // |x·y| / (1/6)
    for (int i = 0; i <= 16; ++i)
        for (int j = 0; j <= 9; ++j) {
            const auto x = halves::from_raw(static_cast<halves::raw_type>(i - 8), unsafe);
            const auto y = thirds::from_raw(static_cast<thirds::raw_type>(j), unsafe);
            const long a = 3 * std::abs(i - 8), b = 2 * j; // x = ±a/6, y = b/6
            EXPECT_EQ(rational{math::gcd(x, y)}, (rational{std::gcd(a, b), 6})) << i << " " << j;
            EXPECT_EQ(rational{math::lcm(x, y)}, (rational{std::lcm(a, b), 6})) << i << " " << j;
        }
    EXPECT_EQ(rational{math::gcd(1.5_q, "4/3"_q)}, (rational{1, 6}));
    EXPECT_EQ(rational{math::lcm(1.5_q, "4/3"_q)}, 12);
}
} // namespace math_integer_tests

// Pinned defects: each case failed before its fix.
namespace pinned_tests {
using namespace q;
using namespace q::formats;
using namespace q::detail;

template <typename X, typename Y>
void expect_copysign_fmod_match_rational() {
    for (const X x : num_range<X>{})
        for (const Y y : num_range<Y>{}) {
            const rational rx{x}, ry{y};
            EXPECT_EQ(rational{math::copysign(x, y)}, ry < 0 ? -abs(rx) : abs(rx));
            if (ry != 0) {
                const auto  r    = math::fmod(x, y);
                const exact want = exact{rx} - trunc(exact{rx} / exact{ry}) * exact{ry};
                if constexpr (is_expected_v<decltype(r)>)
                    EXPECT_EQ(exact{*r}, want);
                else
                    EXPECT_EQ(exact{r}, want);
            }
        }
}
template <typename X>
void expect_algebraic_matches_rational() {
    for (const X x : num_range<X>{}) {
        const rational r{x};
        EXPECT_EQ(rational{math::abs(x)}, abs(r));
        EXPECT_EQ(rational{math::floor(x)}, rational{floor(r)});
        EXPECT_EQ(rational{math::ceil(x)}, rational{ceil(r)});
        EXPECT_EQ(rational{math::round(x)}, rational{round(r)});
        EXPECT_EQ(rational{math::trunc(x)}, rational{trunc(r)});
    }
}

// tan at a pole on a one-limb output: the "unresolved" error ~0 read as −1,
// inverted the interval, and decided 0.
// (The input's branch now ends just below π/2: a grid holding the pole is a
// compile error, fail/tan_pole.)
TEST(MathTest, tan_near_a_pole_overflows) {
    constexpr std::int64_t top = 1727108826178; // ⌊2^40·π/2⌋: the last point below the pole
    using In  = id<key{grid{{0, rational{top, std::int64_t{1} << 40}}, per<(std::uint64_t{1} << 40)>}, round_half_away}>;
    using Out = id<"[-4..4] 1/8 round_half_away">;
    using Clamped = id<"[-4..4] 1/8 round_half_away|clamp">;
    for (int d = 0; d <= 2; ++d) {
        const auto x = In::from_raw(static_cast<In::raw_type>(top - d), unsafe);
        EXPECT_EQ(test::reported([&] { return math::tan<Out>(x); }).error(), error::overflow);
        EXPECT_EQ(math::tan<Clamped>(x), 4);
    }
}

// A deduced result needs no rounding mode on its input: it rounds by the
// input's mode, else to nearest, and its type carries that mode.
TEST(MathTest, deduced_output_rounds_to_nearest_by_default) {
    const id<"[0..3]"> plain{1}; // checked, no rounding mode
    const auto           s = math::sin(plain);
    static_assert(has_flag(policy_of<decltype(s)>, round_half_away));
    EXPECT_EQ(s, 1);                                         // sin 1 ≈ 0.84: the nearest integer
    EXPECT_EQ(math::sin(id<"[0..3] round_floor">{1}), 0);    // the input's own mode
    EXPECT_EQ(math::sqrt(id<"[0..9]">{2}), 1);               // √2 ≈ 1.41
}

// The range gates of the math kernels read a grid's largest magnitude: one
// reaching 2^63 wrapped to −1 and passed every gate.
TEST(MathTest, gates_fail_closed_on_huge_grids) { static_assert(math::detail::engine::in_max<uint64> > 1e18); }

// pow of an exact rational result with a non-integer exponent sat on a
// rounding boundary and was guessed at the precision cap.
TEST(MathTest, pow_with_a_rational_exponent_is_exact) {
    using half = id<"[0..2] 1/2">;
    using qtr  = id<"[0..4] 1/4">;
    // (clamp: pow over a base grid reaching 0 has no bounded range, so a named
    // output names its range handling; every result here is in range)
    using up4    = id<"[0..4] 1/4 round_ceil|clamp">;
    using down4  = id<"[0..4] 1/4 round_floor|clamp">;
    using up8    = id<"[0..4] 1/8 round_ceil|clamp">;
    using down16 = id<"[0..16] round_floor|clamp">;
    EXPECT_EQ(math::pow<up4>(qtr{2.25_r}, half{0.5_r}), 1.5_r);
    EXPECT_EQ(math::pow<down4>(qtr{2.25_r}, half{0.5_r}), 1.5_r);
    EXPECT_EQ(math::pow<up8>(qtr{2.25_r}, half{1.5_r}), 3.375_r);
    EXPECT_EQ(math::pow<down16>(id<"[0..16]">{4}, half{0.5}), 2);
}

// A second exponent sign was accepted ("1e-+5" read as 1e5).
TEST(MathTest, pow_exponent_one_keeps_the_sign) {
    using B = id<"[0..1'000'000]">;
    EXPECT_EQ(parse<B>(std::string_view{"1e-+5"}).error(), error::invalid_format);
    EXPECT_EQ(parse<B>(std::string_view{"1e+-5"}).error(), error::invalid_format);
    EXPECT_EQ(*parse<B>(std::string_view{"1e+5"}), 100000);
}

// pow with a zero base: 0^y = 0 for y > 0, 0^0 = 1, a pole for y < 0.
TEST(MathTest, pow_of_a_zero_base) {
    using B   = id<"[0..4] 1/4">;
    using E   = id<"[-2..2] 1/2">;
    using Out = id<"[0..16] 1/16 round_half_away|clamp">; // (a base reaching 0: clamp, as above)
    EXPECT_EQ(*math::pow<Out>(B{0}, E{1.5}), 0);
    EXPECT_EQ(*math::pow<Out>(B{0}, E{0}), 1);
    EXPECT_EQ(math::pow<Out>(B{0}, E{-1}).error(), error::division_by_zero);
    EXPECT_EQ(*math::pow<Out>(B{2}, E{2}), 4);
    // (A base grid reaching below 0 is a compile error: fail/pow_negative_base.)
}

// floor / ceil / round / trunc of a value past INT64_MAX narrowed through
// int64.
TEST(MathTest, integer_roundings_past_int64) {
    const uint64 q{18446744073709551615u};
    EXPECT_EQ(math::floor(q).to<std::uint64_t>(), 18446744073709551615u);
    EXPECT_EQ(math::ceil(q).to<std::uint64_t>(), 18446744073709551615u);
    EXPECT_EQ(math::round(q).to<std::uint64_t>(), 18446744073709551615u);
    EXPECT_EQ(math::trunc(q).to<std::uint64_t>(), 18446744073709551615u);
}

// fmod's rational path divided loudly: a quotient past 64 bits stopped the
// build instead of taking the exact path.
TEST(MathTest, fmod_quotient_past_64_bits) {
    using X      = id<"[0..1000] 1/1024 round_half_away">;
    using Y      = id<key{grid{{0, 1}, rational{1, 1ll << 60}}, round_half_away}>;
    const auto r = math::fmod(X{rational{999999, 1024}}, Y{rational{17, 1ll << 60}});
    EXPECT_EQ(rational{*r}, (rational{15, 1ll << 60}));
}

// A wrap output of exp, exp2, sinh, cosh or pow_base stood in 2^(KMax+2) for
// a result past Out's range, and decide() took any two indices past it as
// one: the wrapped slot was wrong.
TEST(MathTest, wrap_output_folds_the_true_value) {
    using In   = id<"[-20..20] 1/16">;
    using Wide = id<key{grid{{-rational{1ll << 40}, rational{1ll << 40}}, rational{1, 1024}}, round_half_away | clamp}>;
    using Wrap = id<"[-1..1] 1/1024 round_half_away|wrap">;
    int bad    = 0;
    for (std::int64_t k = -320; k <= 320; k += 3) {
        const In x = test::store<In>(rational{k, 16});
        bad += !(Wrap{math::exp<Wide>(x), wrap} == math::exp<Wrap>(x));
        bad += !(Wrap{math::exp2<Wide>(x), wrap} == math::exp2<Wrap>(x));
        bad += !(Wrap{math::sinh<Wide>(x), wrap} == math::sinh<Wrap>(x));
        bad += !(Wrap{math::cosh<Wide>(x), wrap} == math::cosh<Wrap>(x));
        bad += !(Wrap{math::pow_base<3, Wide>(x), wrap} == math::pow_base<3, Wrap>(x));
    }
    EXPECT_EQ(bad, 0);
    // pow, with a base reaching 0 (bounded: the exponent is not negative).
    using B = id<"[0..9] 1/4">;
    using P = id<"[0..6] 1/2">;
    for (int i = 0; i <= 36; i += 5)
        for (int e = 0; e <= 12; ++e) {
            const B b = test::store<B>(rational{i, 4});
            const P p = test::store<P>(rational{e, 2});
            bad += !(Wrap{math::pow<Wide>(b, p), wrap} == math::pow<Wrap>(b, p));
        }
    EXPECT_EQ(bad, 0);
}

// asinh formed x² + 1 in a word sized for |x|: past about 2^(S/2) the square
// overflowed and the result came out near log|x|, ln 2 short.
TEST(MathTest, asinh_of_a_large_argument) {
    using I64 = std::int64_t;
    using O   = id<"[0..64] 0x1p-56 round_floor">;
    // floor(asinh(1e9)·2^56) (mpmath, 300 bits).
    const auto r = math::asinh<O>(id<"[0..1000000000]">{1000000000});
    EXPECT_EQ(rational(r), (rational{1543215194964068268ull, 1ull << 56}));
    static_assert([] {
        using P      = id<"[0..64] 0x1p-20 round_half_away">;
        const auto c = math::asinh<P>(id<key{grid{0, I64{1} << 40}}>{I64{1} << 40});
        return c > 28.41_r && c < 28.43_r; // asinh(2^40) = 28.4190_r…; log(2^40) is 27.7_r
    }());
}

// A deduced exp (or pow) whose range reaches a tiny result (e^-57 ≈ 2^-82)
// divided by zero while forming its bound.
TEST(MathTest, deduced_exp_with_a_tiny_endpoint) {
    using X = id<"[-57..10] round_half_away">;
    EXPECT_EQ(math::exp(X{-57}), 0);
    EXPECT_EQ(math::exp(X{0}), 1);
}

// abs(INT64_MIN) negated it in int64.
TEST(MathTest, abs_of_int64_min) {
    using I64             = std::int64_t;
    constexpr I64 I64_MIN = std::numeric_limits<I64>::min();
    using X               = id<key{grid{I64_MIN, 0}}>;
    static_assert(math::abs(X{I64_MIN}) == rational{std::uint64_t{1} << 63});
    EXPECT_EQ(math::abs(X{-5}), 5);
}

// abs and copysign read uint64's value index (up to 2^64 − 1) as an int64:
// abs(2^64 − 1) was 1. copysign of INT64_MIN with a sign never negative
// negated it in int64 (an overflow).
TEST(MathTest, abs_and_copysign_past_int64) {
    using I64                       = std::int64_t;
    constexpr I64           I64_MIN = std::numeric_limits<I64>::min();
    constexpr std::uint64_t U64_MAX = std::numeric_limits<std::uint64_t>::max();
    using Pos                       = id<"[0..1]">;
    using Neg                       = id<"[-1..0]">;
    static_assert(math::abs(uint64{U64_MAX}) == U64_MAX);
    static_assert(math::copysign(uint64{U64_MAX}, Pos{1}) == U64_MAX);
    static_assert(math::copysign(uint64{U64_MAX}, Neg{-1}) == -18446744073709551615_q);
    static_assert(math::copysign(int64{I64_MIN}, Pos{1}) == std::uint64_t{1} << 63);
    static_assert(math::copysign(int64{I64_MIN}, Neg{-1}) == I64_MIN);
    EXPECT_EQ(math::abs(uint64{test::at_run_time((std::uint64_t{1} << 63) + 5)}), (std::uint64_t{1} << 63) + 5);
    EXPECT_EQ(math::copysign(uint64{test::at_run_time(U64_MAX - 2)}, Pos{0}), U64_MAX - 2);
    EXPECT_EQ(math::copysign(int64{test::at_run_time(I64_MIN)}, Pos{1}), std::uint64_t{1} << 63);
}

// pow_base with a builtin Base past int64 passed it to the double and dd
// tiers as an int64 template argument (a narrowing error), and an __int128
// Base's bit width was its low limb's.
TEST(MathTest, pow_base_with_a_builtin_base_past_int64) {
    using O = id<"[0..1] 1/1024 round_half_away">;
    using X = id<"[-1..0] 1/64">;
    using Y = id<"[0..2]">;
    static_assert(math::pow_base<9223372036854775809ull, O>(X{-1}) == 0);
    static_assert(math::pow_base<18446744073709551615ull, O>(X{rational{-1, 64}}) ==
                  math::pow_base<18446744073709551615_g, O>(X{rational{-1, 64}}));
    static_assert(math::pow_base<9223372036854775809ull>(Y{2}) == 85070591730234615884290395931651604481_q);
    EXPECT_EQ((math::pow_base<9223372036854775809ull, O>(test::store<X>(test::at_run_time(-1)))), 0);
#if LIBQ_HAS_INT128
    []<class W>(std::type_identity<W>) {
        if constexpr (std::integral<W>) { // __int128 under the GNU dialects
            constexpr W base = W{1} << 100;
            static_assert(math::pow_base<base>(Y{2}) ==
                          1606938044258990275541962092341162602522202993782792835301376_q);
            static_assert(math::pow_base<base, O>(X{-1}) == 0);
        }
    }(std::type_identity<__int128>{});
#endif
}

//---------------------------------------------------------------------------
// raw_from_offset (id/detail/storage.hpp) with a signed offset, reached from the
// integer fast path of math::fmod (fmod_int_fast, math.hpp). Needs non-rational integer grids and a divisor
// that excludes zero. math::fmod was otherwise only static_assert-tested.
//---------------------------------------------------------------------------
// math::fmod integer fast path (raw_from_offset int64)
TEST(MathTest, fmod_integer_fast_path) {
    using in_t      = id<"[-8..8] 1/16384 round_half_away">;          // integer-backed
    using divisor_t = id<"[1..8] 1/16384 round_half_away">;           // excludes zero
    using out_t     = id<"[-8..8] 1/16384 round_half_away">;

    ASSERT_TRUE((static_cast<rational>(math::fmod<out_t>(in_t{7_r}, divisor_t{3_r})) == 1));
    ASSERT_TRUE((static_cast<rational>(math::fmod<out_t>(in_t{-7_r}, divisor_t{3_r})) == -1)); // signed offset
    ASSERT_TRUE((static_cast<rational>(math::fmod<out_t>(in_t{5.5_r}, divisor_t{2_r})) == rational{3u, 2}));
}

TEST(MathTest, integer_copysign_and_fmod_match_rationals) {
    expect_copysign_fmod_match_rational<id<"[-2..2] 1/4 round_half_away">,
                                        id<"[-3..3] 1/2 round_half_away">>();
    expect_copysign_fmod_match_rational<id<"[0..20] round_half_away">, id<"[1..7] round_half_away">>();
    expect_copysign_fmod_match_rational<id<"[-1..3] 1/10 round_half_away">,
                                        id<"[-1..1] 1/5 round_half_away">>();
}

TEST(MathTest, integer_algebraic_fast_path_matches_rationals) {
    expect_algebraic_matches_rational<id<"[-8..8] 1/4 round_half_away">>();
    expect_algebraic_matches_rational<id<"[-3..5] 1/10 round_half_away">>();
    expect_algebraic_matches_rational<id<"[0..6] 3/4 round_half_away">>();
}

TEST(MathTest, sign_grid_follows_the_input_signs) {
    using S = id<"[-50..50]">;
    static_assert(grid_of<decltype(math::sign(S{0}))> == grid{-1, 1});
    EXPECT_EQ(math::sign(S{-7}), -1);
    EXPECT_EQ(math::sign(S{0}), 0);
    EXPECT_EQ(math::sign(S{7}), 1);

    using U = id<"[0..100]">;
    static_assert(grid_of<decltype(math::sign(U{0}))> == grid{0, 1});
    using P = id<"[1..4] 1/4">;
    static_assert(grid_of<decltype(math::sign(P{2}))> == grid{1, 1});
    using N = id<"[-3..-0.5] 1/2">;
    EXPECT_EQ(math::sign(N{-0.5}), -1);
}

TEST(MathTest, copysign_takes_the_magnitude_and_the_sign) {
    using M = id<"[-4..2] 1/2">;
    using S = id<"[-1..1]">;
    using R = decltype(math::copysign(M{0}, S{0}));
    static_assert(grid_of<R> == grid{{-4, 4}, per<2>});
    EXPECT_EQ((rational{math::copysign(M{-1.5}, S{1})}), (rational{3, 2}));
    EXPECT_EQ((rational{math::copysign(M{1.5}, S{-1})}), (rational{-3, 2}));
    EXPECT_EQ((rational{math::copysign(M{-1.5}, S{0})}), (rational{3, 2})); // 0 counts as +

    using Pos = id<"[2..5]">; // |mag| ∈ [2, 5]
    using Neg = id<"[-3..-1]">;
    static_assert(grid_of<decltype(math::copysign(Pos{2}, Neg{-1}))> == grid{-5, -2});
}

} // namespace pinned_tests

// Arms no other test reaches, found by the reachability audit (gcov and an
// `if constexpr` probe over the suite).
namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// A bounded continuous Out takes the fraction nearest the result on its bound.
TEST(MathArmTest, into_a_continuous_output) {
    using Oc = id<"[0..2] <1000> round_half_away">;
    EXPECT_EQ(rational{math::sqrt<Oc>(id<"[0..4] 1/16">{2})}, (rational{1393, 985}));
}

// pow over a base grid that stays above 0; pow_base into an unanchored Out
// (2^5 = 32 is a tie between 31.5 and 32.5: away from zero); sqrt of a
// rational raw.
TEST(MathArmTest, pow_on_a_positive_base_and_pow_base_unanchored) {
    using B = id<"[1..4] 1/4">;
    EXPECT_TRUE(math::pow(B{2}, id<"[0..3]">{3}) == 8);
    using Ou = id<"[0.5..100.5] 1 round_half_away">;
    EXPECT_EQ((rational{math::pow_base<2, Ou>(id<"[0..6]">{5})}), (rational{65, 2}));
    using R = id<"[1..4] <7>">;
    using O = id<"[0..2] 1/1024 round_half_away">;
    EXPECT_EQ(rational{math::sqrt<O>(R{rational{16, 7}})}, (rational{1548, 1024})); // √(16/7) ≈ 1.51186
}

// fmod<Out>: a zero divisor, and a quotient past int64 taken exactly.
TEST(MathArmTest, fmod_past_the_64_bit_quotient) {
    using X  = id<"[0..4611686018427387904] <2>">; // [0, 2^62]
    using Y  = id<"[0..1] <3>">;
    using Of = id<"[0..1] <6>">;
    const X x{rational{(std::uint64_t{1} << 63) - 1, 2}}; // 2^62 − 1/2
    EXPECT_EQ(math::fmod<Of>(x, test::store<Y>(test::at_run_time(0))).error(), error::division_by_zero);
    EXPECT_EQ(rational{*math::fmod<Of>(x, Y{rational{1, 2}})}, 0);
    EXPECT_EQ(rational{*math::fmod<Of>(x, Y{rational{1, 3}})}, (rational{1, 6}));
}

// pown has no result for a negative exponent.
TEST(MathArmTest, pown_of_a_negative_exponent_is_undefined) {
    static_assert(!math::detail::pown_defined<-1, id<"[0..4]">>);
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// Counts in [2^63, 2^64) read past int64; gcd and lcm on fractional lattices
// (3/2 and 5/6 on 1/6: gcd 1/6, lcm 15/2) and past 64 bits.
TEST(MathArmTest, integer_functions_past_int64_and_on_fractions) {
    using N = id<"[0..18446744073709551615]">;
    EXPECT_TRUE(math::binomial(N{18446744073709551615_q}, id<"[0..1]">{1}) == 18446744073709551615_q);
    using A = id<"[0..10] 1/4">;
    using B = id<"[0..10] 1/6">;
    EXPECT_EQ(rational{math::gcd(A{rational{3, 2}}, B{rational{5, 6}})}, (rational{1, 6}));
    EXPECT_EQ(rational{math::lcm(A{rational{3, 2}}, B{rational{5, 6}})}, (rational{15, 2}));
    using W = id<"[0..1180591620717411303424]">; // 2^70
    EXPECT_TRUE(math::gcd(W{1180591620717411303424_q}, W{12}) == 4);
    EXPECT_TRUE(math::lcm(W{36893488147419103232_q}, W{6}) == 110680464442257309696_q); // 3·2^65
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;

// A fallible function (pow with 0 to a negative power possible) into an
// unanchored Out passes its error on, through the integer bracket and, for
// an Out past 64 bits, the exact midpoint. (2^2 = 4 is a tie: 4.5.)
TEST(MathArmTest, fallible_function_into_an_unanchored_output) {
    using B = id<"[0..4]">;
    using X = id<"[-2..2]">;
    // (clamp: pow over a base grid reaching 0 has no bounded range to check a
    // named output against; the results here are in range)
    using Ou = id<"[0.5..100.5] 1 round_half_away|clamp">;
    using Ow = id<key{grid{{0.5_r, 2361183241434822606849_g / 2}, 1}, round_half_away | clamp}>; // to 2^70 + 1/2
    EXPECT_EQ(detail::rational{*math::pow<Ou>(B{2}, X{2})}, (detail::rational{9, 2}));
    EXPECT_EQ(math::pow<Ou>(B{0}, X{-1}).error(), error::division_by_zero);
    EXPECT_TRUE((*math::pow<Ow>(B{2}, X{2}) == 4.5_q));
    EXPECT_EQ(math::pow<Ow>(B{0}, X{-1}).error(), error::division_by_zero);
}
} // namespace reached_arms_tests

namespace reached_arms_tests {
using namespace q;
using namespace q::formats;
using detail::rational;

// A wrap output of pow over a base grid above 0 (3^2 = 9 folds to 1); a
// function into a wide unanchored Out and into a wide-index Out.
TEST(MathArmTest, wrap_and_wide_outputs) {
    EXPECT_TRUE((math::pow<id<"[0..7] wrap|round_half_away">>(id<"[1..4]">{3}, id<"[0..3]">{2}) == 1));
    using Ow = id<key{grid{{0.5_r, 2361183241434822606849_g / 2}, 1}, round_half_away}>; // to 2^70 + 1/2
    EXPECT_TRUE((math::sqrt<Ow>(id<"[0..100]">{50}) == 7.5_q));                          // √50 ≈ 7.07
    using Wn = id<key{grid{{0, 2}, 1_g / 1180591620717411303424_g}, round_half_away}>;   // notch 2^-70
    static_assert(detail::wide_index_storage<Wn>);
    EXPECT_TRUE((math::sqrt<Wn>(id<"[0..4]">{4}) == 2));
}

// pown is undefined past the fraction cap: from x^64 on a continuous base,
// so x^128 and x^129 through their halves.
TEST(MathArmTest, pown_past_the_fraction_cap) {
    using C = id<"[0..1] <1000>">;
    static_assert(math::detail::pown_defined<32, C> && !math::detail::pown_defined<64, C>);
    static_assert(!math::detail::pown_defined<128, C> && !math::detail::pown_defined<129, C>);
}

// The integer functions past 64 bits: gcd on a wide even lattice, a
// multinomial past 2^64, gcd and lcm on a wide fractional lattice.
TEST(MathArmTest, integer_functions_past_64_bits) {
    using E = id<"[0..2361183241434822606848] 2">;
    EXPECT_TRUE((math::gcd(E{1180591620717411303424_q}, E{12}) == 4));
    EXPECT_TRUE((math::multinomial(id<"[0..40]">{40}, id<"[0..40]">{40}) == 107507208733336176461620_q));
    using A = id<"[0..1180591620717411303424] 1/2">;
    const A a{590295810358705651712.5_q}, b{rational{3, 2}}; // (2^70 + 1)/2, 3/2
    EXPECT_TRUE((math::gcd(a, b) == 0.5_q));
    EXPECT_TRUE((math::lcm(a, b) == 1770887431076116955137.5_q));
}

// ⌊x⌋ on [3.25, 3.75] and ⌈x⌉ on [0.25, 0.75] have one value each: the
// value-index path stores a point.
TEST(MathArmTest, floor_and_ceil_onto_a_point) {
    const auto f = math::floor(id<"[13/4..15/4] 1/4">{rational{7, 2}});
    static_assert(detail::point_storage<std::remove_cvref_t<decltype(f)>>);
    EXPECT_TRUE(f == 3);
    EXPECT_TRUE(math::ceil(id<"[1/4..3/4] 1/4">{rational{1, 2}}) == 1);
}

// A continuous input with a rational raw, into an output finer than a
// double: the dd tier reads the fraction as a dd quotient.
TEST(MathArmTest, dd_tier_reads_a_rational_input) {
    using In  = id<"[0..1] <1000>">;
    using Out = id<key{grid{{0, 3}, per<(std::int64_t{1} << 40)>}, round_half_away}>;
    static_assert(!math::detail::engine::fp_tier_available || math::detail::engine::dd_tier<Out, In>);
    EXPECT_EQ((math::exp<Out>(In{rational{1, 3}}).to<double>()), std::round(std::exp(1.0 / 3) * 0x1p40) / 0x1p40);
}
} // namespace reached_arms_tests

// Counts of any size: n past 2^64 with a small k, and a count range past
// 2^64 whose results stay small.
namespace big_count_tests {
using namespace q;
using namespace q::formats;

template <class N>
constexpr bool binomial_defined = requires(N a) { math::binomial(a, a); };

TEST(MathIntegerTest, counts_past_64_bits) {
    using N  = id<"[0..1180591620717411303424]">; // [0, 2^70]
    using K2 = id<"[0..2]">;
    constexpr N   n0{1180591620717411303424_g};
    volatile bool yes = true; // n at run time
    const N       n   = yes ? n0 : N{};
    EXPECT_TRUE(math::binomial(n, K2{2}) == 696898287454081973172400900209902591410176_q);
    EXPECT_TRUE(math::binomial(n, K2{1}) == n);
    EXPECT_TRUE(math::binomial(n, K2{0}) == 1);
    EXPECT_TRUE(math::falling_factorial(n, K2{2}) == 1393796574908163946344801800419805182820352_q);
    EXPECT_TRUE(math::rising_factorial(n, K2{2}) == 1393796574908163946347162983661240005427200_q);
    EXPECT_TRUE(math::multinomial(N{1180591620717411303423_g}, id<"[0..1]">{1}) == n);
    // k past n: 0, and k = 0 of a huge n: 1.
    EXPECT_TRUE(math::falling_factorial(id<"[0..3]">{2}, N{1180591620717411303424_g}) == 0);
    static_assert(upper_of<decltype(math::falling_factorial(id<"[0..3]">{}, N{}))> == 6);
    // A result past the cap has no type, even from a huge range.
    static_assert(!binomial_defined<N>);
}
} // namespace big_count_tests

// pow_base with a base past 64 bits: the integer engine (the double and dd
// tiers hold ln Base in 64 bits), exact where the power is.
namespace big_base_tests {
using namespace q;
using namespace q::formats;

TEST(MathTest, pow_base_past_64_bits) {
    using X           = id<"[0..1] 1/70">;
    using Out         = id<"[0..4] 1/1024 round_half_away">;
    volatile bool yes = true; // the inputs at run time
    const X       x1  = yes ? X{1} : X{};
    const X       x70 = yes ? X{detail::rational{1, 70}} : X{};
    EXPECT_TRUE((math::pow_base<1180591620717411303424_g, Out>(x70) == 2)); // (2^70)^(1/70)
    EXPECT_TRUE((math::pow_base<1180591620717411303424_g>(x1) == 1180591620717411303424_q));
    EXPECT_TRUE((math::pow_base<2_g, Out>(x1) == 2)); // within int64: the int64 path
}
} // namespace big_base_tests

// Mathematical constants, computed at the precision each use needs: stored
// correctly rounded onto a 2^-200 grid (references: Python's decimal at 140
// digits, Chudnovsky's π, Brent–McMillan's γ); in arithmetic the simplest
// point x's resolution needs; compared exactly.
namespace constant_tests {
using namespace q;
using namespace q::formats;
using detail::rational;
constexpr grid_number two_200 = 1606938044258990275541962092341162602522202993782792835301376_g;

TEST(MathConstantsTest, stored_correctly_rounded_at_any_precision) {
    using F = id<key{grid{{0, 8}, per<two_200>}, round_half_away}>;
    static_assert(F{math::pi} == std::cw<5048344754617993871973410141242436836214643421488662971535368_g / two_200>);
    static_assert(F{math::two_pi} == std::cw<10096689509235987743946820282484873672429286842977325943070736_g / two_200>);
    static_assert(F{math::half_pi} == std::cw<2524172377308996935986705070621218418107321710744331485767684_g / two_200>);
    static_assert(F{math::inv_pi} == std::cw<511504265972482371356817160047419747232591328621101924753663_g / two_200>);
    static_assert(F{math::inv_sqrtpi} ==
                  std::cw<906617705977525684037987767013953819926238329207982090688314_g / two_200>);
    static_assert(F{math::e} == std::cw<4368110485168730244370696643561179479687259917244808728041128_g / two_200>);
    static_assert(F{math::log2e} == std::cw<2318321547468254865173387471183990171487108758923299108729110_g / two_200>);
    static_assert(F{math::log10e} == std::cw<697884325382082936699607079697809990657056068469105515102493_g / two_200>);
    static_assert(F{math::ln2} == std::cw<1113844574712631719546256151097547306333272293549090750737802_g / two_200>);
    static_assert(F{math::ln10} == std::cw<3700111586075757022815855548858213034251116522195805159045647_g / two_200>);
    static_assert(F{math::sqrt2} == std::cw<2272553576084360916141657902949647315979581976043234410928602_g / two_200>);
    static_assert(F{math::sqrt3} == std::cw<2783298337271936389241949975737560737185386000295576744728775_g / two_200>);
    static_assert(F{math::inv_sqrt2} ==
                  std::cw<1136276788042180458070828951474823657989790988021617205464301_g / two_200>);
    static_assert(F{math::inv_sqrt3} ==
                  std::cw<927766112423978796413983325245853579061795333431858914909592_g / two_200>);
    static_assert(F{math::phi} == std::cw<2600080373426329101162150938423269861479326810487021552947704_g / two_200>);
    static_assert(F{math::egamma} == std::cw<927549811672521911724738044671514915956439037055195146098956_g / two_200>);
    static_assert(F{math::catalan} == std::cw<1471899960515664295034366106857992861643864167491633818861717_g / two_200>);
    static_assert(F{math::zeta3} == std::cw<1931630969051296909380253966584984193389744056520922139483601_g / two_200>);
    // Every rounding mode, on a coarse grid: π·2^20 = 3294198.99…
    static_assert(id<"[0..4] 1/1048576 round_floor">{math::pi} == rational{3294198, 1 << 20});
    static_assert(id<"[0..4] 1/1048576 round_ceil">{math::pi} == rational{3294199, 1 << 20});
    const id<"[0..4] 1/1024 round_half_away"> p = math::pi;
    EXPECT_EQ(rational{p}, (rational{3217, 1024}));
}

TEST(MathConstantsTest, arithmetic_takes_the_point_its_operand_needs) {
    static_assert(lower_of<decltype(math::pi.within<1e-6_g>)> == grid_number{rational{355, 113}});
    static_assert(lower_of<decltype(math::pi.within<1e-2_g>)> == grid_number{rational{22, 7}});
    using X      = id<"[0..10]">;
    const auto y = test::at_run_time(2) == 2 ? X{2} * math::pi : X{} * math::pi;
    static_assert(!detail::wide_grid_numbers<std::remove_cvref_t<decltype(y)>>); // a coarse x: 64 bits
    EXPECT_LT(std::abs(y.to<double>() - 6.283185307179586), 1e-9);
    using Fine = id<key{grid{{0, 1}, 1_g / 1267650600228229401496703205376_g}}>; // 2^-100
    static_assert(detail::wide_grid_numbers<decltype(Fine{1} * math::pi)>);      // a fine x: a precise point
    EXPECT_LT(std::abs((X{1} + math::e).to<double>() - 3.718281828459045), 1e-9);
    EXPECT_LT(std::abs((math::e - X{1}).to<double>() - 1.718281828459045), 1e-9);
    EXPECT_LT(std::abs((X{6} / math::pi).to<double>() - 1.909859317102744), 1e-9);
    EXPECT_LT(std::abs((math::pi / id<"[1..10]">{2}).to<double>() - 1.570796326794897), 1e-9);
}

TEST(MathConstantsTest, compared_exactly) {
    using X = id<"[0..10]">;
    EXPECT_TRUE(test::store<X>(test::at_run_time(3)) < math::pi);
    EXPECT_TRUE(test::store<X>(test::at_run_time(4)) > math::pi);
    EXPECT_FALSE(test::store<X>(test::at_run_time(3)) == math::pi);
    EXPECT_TRUE(math::pi < X{4} && math::pi > X{3});
    using C = id<"[0..4] <1000>">; // 355/113 and 22/7 lie above π, 311/99 below
    EXPECT_TRUE(
        (C{rational{355, 113}} > math::pi && C{rational{22, 7}} > math::pi && C{rational{311, 99}} < math::pi));
    using Q = id<"[0..4] 1/1024">; // π·1024 = 3216.99…
    EXPECT_TRUE((Q{rational{3217, 1024}} > math::pi && Q{rational{3216, 1024}} < math::pi));
    EXPECT_TRUE((3_q < math::pi && "22/7"_q > math::pi));
    EXPECT_TRUE((id<"[0..2]">{1} > math::egamma));
}
} // namespace constant_tests

//---------------------------------------------------------------------------
// The call forms (math/detail/functions.hpp): f<C>(x) and f<C, D>(x) agree;
// f<per<K>>(x) is the deduced output computed on notch K, the type that call
// names; specs combine in any order; f<T>(x) always names the output.
//---------------------------------------------------------------------------
namespace call_form_tests {
using namespace q;
using namespace q::formats;

using x_t = id<"[1/4..3/4] 1/64 round_half_away">;                                // every unary domain but acosh's
using y_t = id<"[1..2] 1/64 round_half_away">;                                    // acosh's
using o_t = id<"[-8..8] 1/1048576 round_floor">;
template <class X>
using fine_t = id<key{grid{interval_of<X>, per<1 << 20>}, policy_of<X>}>; // X's interval on the spec's notch

// The range on notch K: a rounding function's computed there, an exact
// function's exact range rounded outward.
template <bool Rounds, class S, class D, class Fine>
inline constexpr bool range_on_notch = [] {
    if constexpr (Rounds)
        return grid_of<S> == grid_of<Fine>;
    else
        return grid_of<S> == grid_of<math::detail::on_notch_t<D, grid_number{per<1 << 20>}>>;
}();

#define LIBQ_CALL_FORMS(fn, X, v, rounds)                                                                       \
    {                                                                                                           \
        const X x{v};                                                                                           \
        EXPECT_EQ((math::fn<o_t>(x)), (math::fn<o_t, X>(x))) << #fn;                                            \
        using S = decltype(math::fn<per<1 << 20>>(x));                                                          \
        static_assert(range_on_notch<rounds, S, decltype(math::fn(x)), decltype(math::fn(fine_t<X>{v}))>, #fn); \
        EXPECT_EQ(math::fn<per<1 << 20>>(x), math::fn<S>(x)) << #fn;                                            \
        static_assert(std::same_as<decltype(math::fn<per<1 << 20>>(x, round_floor | clamp)),                    \
                                   decltype(math::fn<per<1 << 20>>(x, make_policy<clamp | round_floor>()))>);   \
        static_assert(detail::rounding_of(policy_of<decltype(math::fn<per<1 << 20>>(x, round_floor))>) ==       \
                      detail::round_mode::floor);                                                               \
        static_assert(std::same_as<decltype(math::fn(x)), decltype(math::fn<>(x))>);                            \
    }

TEST(MathCallFormTest, named_spec_and_deduced_forms_agree){
    LIBQ_CALL_FORMS(exp, x_t, 0.5, true) LIBQ_CALL_FORMS(exp2, x_t, 0.5, true)
        LIBQ_CALL_FORMS(log, x_t, 0.5, true) LIBQ_CALL_FORMS(log2, x_t, 0.5, true)
            LIBQ_CALL_FORMS(log10, x_t, 0.5, true) LIBQ_CALL_FORMS(sqrt, x_t, 0.5, true)
                LIBQ_CALL_FORMS(cbrt, x_t, 0.5, true) LIBQ_CALL_FORMS(sin, x_t, 0.5, true)
                    LIBQ_CALL_FORMS(cos, x_t, 0.5, true) LIBQ_CALL_FORMS(tan, x_t, 0.5, true)
                        LIBQ_CALL_FORMS(asin, x_t, 0.5, true) LIBQ_CALL_FORMS(acos, x_t, 0.5, true)
                            LIBQ_CALL_FORMS(atan, x_t, 0.5, true) LIBQ_CALL_FORMS(sinh, x_t, 0.5, true)
                                LIBQ_CALL_FORMS(cosh, x_t, 0.5, true) LIBQ_CALL_FORMS(tanh, x_t, 0.5, true)
                                    LIBQ_CALL_FORMS(asinh, x_t, 0.5, true) LIBQ_CALL_FORMS(acosh, y_t, 1.5, true)
                                        LIBQ_CALL_FORMS(atanh, x_t, 0.5, true)
                                            LIBQ_CALL_FORMS(abs, x_t, 0.5, false)
                                                LIBQ_CALL_FORMS(floor, x_t, 0.5, false)
                                                    LIBQ_CALL_FORMS(round, x_t, 0.5, false)}
#undef LIBQ_CALL_FORMS

// A flag after a named output goes over its policy for the call, as in mul<Out>(a, b, round_floor),
// and Out needs none of its own.
TEST(MathCallFormTest, flags_over_a_named_output) {
    using up   = id<"[0..9] 1/16 round_ceil">;
    using bare = id<"[0..9] 1/16">;
    using in_t = id<"[0..2] 1/64">;
    const in_t x{1.5}; // e^1.5 = 4.4816..., 71.7 sixteenths
    static_assert(std::same_as<decltype(math::exp<up>(x, round_floor)), decltype(math::exp<up>(x))>);
    static_assert(std::same_as<decltype(math::exp<up>(x, clamp)), up>); // cannot miss
    const auto value = [](const auto& v) {
        if constexpr (requires { v.has_value(); })
            return *v;
        else
            return v;
    };
    EXPECT_TRUE(value(math::exp<up>(x)) == 4.5_q);
    EXPECT_TRUE(value(math::exp<up>(x, round_floor)) == 4.4375_q);
    EXPECT_TRUE(value(math::exp<bare>(x, round_half_away)) == 4.5_q);
    EXPECT_TRUE(value(math::exp<bare, in_t>(x, round_floor)) == 4.4375_q);
    EXPECT_TRUE((math::pow_base<10, id<"[0..9]">>(x, clamp | round_floor) == 9));
    EXPECT_TRUE((math::hypot<id<"[0..9]">>(in_t{1}, in_t{1}, clamp | round_ceil) == 2));
}

TEST(MathCallFormTest, two_argument_and_leading_argument_forms) {
    const x_t a{0.5}, b{0.25};
    EXPECT_EQ((math::atan2<o_t>(a, b)), (math::atan2<o_t, x_t, x_t>(a, b)));
    EXPECT_EQ((math::hypot<o_t>(a, b)), (math::hypot<o_t, x_t>(a, b))); // D named for the first only
    EXPECT_EQ((math::pow<o_t>(a, b)), (math::pow<o_t, x_t, x_t>(a, b)));
    EXPECT_EQ((math::pow_base<10, o_t>(a)), (math::pow_base<10, o_t, x_t>(a)));
    EXPECT_EQ((math::pow_base<10, per<1 << 20>>(a, round_floor)), (math::pow_base<10, o_t>(a)));
    EXPECT_EQ((math::atan2<per<1 << 20>>(a, b, round_floor)), (math::atan2<o_t>(a, b)));
    static_assert(grid_of<decltype(math::pown<3>(id<"[-2..2]">{1}))> ==
                  grid_of<decltype(math::pown<3, per<1>>(id<"[-2..2]">{1}))>);
    EXPECT_EQ((math::pown<3, id<"[-100..100]">>(id<"[-2..2]">{-2})), -8);
    EXPECT_EQ((math::factorial<id<"[0..1000]">>(id<"[0..5]">{5})), 120);
    EXPECT_EQ((math::multinomial<id<"[0..1000]">>(id<"[0..3]">{1}, id<"[0..3]">{2})), 3);
    // An exact function on a coarser notch rounds, by the input's mode, else to nearest.
    using q_t = id<"[-4..4] 1/4">; // no rounding policy
    static_assert(std::same_as<decltype(math::abs<per<2>>(q_t{1})), id<"[0..4] 1/2 round_half_away">>);
    EXPECT_EQ(math::abs<per<2>>(q_t{-1.25}), 1.5_q);
    EXPECT_EQ((math::abs<per<2>>(q_t{-1.25}, round_floor)), 1);
    // A notch named, a continuous input deduces too.
    using c_t = id<"[0..1] <1000> round_half_away">;
    EXPECT_EQ(math::sqrt<per<1024>>(c_t{rational{1, 4}}), 0.5_q);
}

// f<T>(x) names the output for any type T: tan<T> is no rounding mode.
TEST(MathCallFormTest, a_type_argument_is_the_output) {
    using t_t = id<"[-2..2] 1/1000 round_ceil">;
    static_assert(std::same_as<decltype(math::tan<t_t>(x_t{0.5})), t_t>);
    EXPECT_EQ(math::tan<t_t>(x_t{0.5}), (t_t{rational{547, 1000}})); // tan 0.5 = 0.5463…, up
}
} // namespace call_form_tests
