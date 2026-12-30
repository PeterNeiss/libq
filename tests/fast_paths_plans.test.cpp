// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
// The plans of the stores (id/detail/store_plan.hpp): what the plain functions decide about a grid,
// and the kernels they pick at the far ends, against the exact store: every integer type at its limits,
// doubles of every exponent, and what an on_clamp and an on_wrap hear.
#include "fast_paths.hpp"

#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <limits>
#include <optional>
#include <random>
#include <tuple>

namespace fast_path_tests {

// The plan of a double, and what it says.
template <class L, policy_flag F, bool Hooked = false>
inline constexpr const bd::double_plan& of_double = bd::double_plan_of<grid_of<L>, F, Hooked>;
template <class L, policy_flag F, class R, bool Hooked = false>
inline constexpr const auto& of_integer = bd::integer_plan_of<grid_of<L>, F, Hooked, R>;

using kernel  = bd::double_kernel;
using eighths = id<"[0..1000] 1/8">;
using cents   = id<"[-20..1000] 1/100">;
using tens    = id<"[5..105] 10">;
using fine    = id<"[-50..50] 1e-17">;
using whole64 = id<"[0..18446744073709551615]">;

static_assert(of_double<eighths, clamp>.Kernel == kernel::binary && of_double<cents, clamp>.Kernel == kernel::lattice);
static_assert(of_double<tens, wrap>.Kernel == kernel::lattice);
static_assert(of_double<id<"[0..1] <100>">, checked>.Kernel == kernel::none);  // continuous
static_assert(of_double<id<"[7]">, checked>.Kernel == kernel::none);           // a point
static_assert(of_double<id<"[0..1e30]">, checked>.Kernel == kernel::none);     // wide raws
#if LIBQ_HAS_INT128
static_assert(of_double<fine, checked>.Kernel == kernel::fine);
// Whether every source is decided: a clamp always, a hook that wants a far carry never.
static_assert(of_double<cents, checked>.Every && of_double<cents, wrap>.Every && of_double<cents, clamp, true>.Every);
static_assert(!of_double<cents, wrap, true>.Every && !of_double<fine, checked>.Every);
#endif
static_assert(of_double<fine, clamp>.Every);
// Past a notch beyond the limits no rounding comes back in.
static_assert(of_double<tens, round_half_even>.Below == -5 && of_double<tens, round_half_even>.Above == 115);
static_assert(of_double<cents, checked>.Above > 1000.0099 && of_double<cents, checked>.Above <= 1000.01);

// value = (raw·S + M)/K: a raw that counts from 0 has M = 0, an index its Lower.
static_assert([] {
    constexpr auto& c = of_double<cents, round_half_even>;
    constexpr auto& t = of_double<tens, round_half_even>;
    return c.K == 100 && c.S == 1 && c.M == 0 && c.First == -2000 && c.Last == 100000 && !c.Odd     //
        && t.K == 1 && t.S == 10 && t.M == 5 && t.First == 0 && t.Last == 10 && !t.Odd              //
        && c.Lowest == -20 && c.Highest == 1000 && c.Rounds && c.Checked && !c.Clamps && !c.Wraps;
}());

// The integers within the limits, the widest type that a loop needs, and whether a test is left at all.
static_assert(of_integer<cents, checked, int>.Least == -20 && of_integer<cents, checked, int>.Most == 1000);
static_assert(of_integer<cents, checked, unsigned>.Least == -20);
static_assert(of_integer<cents, checked, std::uint64_t>.Least == 0);
using halves = id<"[1/2..13/2] 1">;
static_assert(of_integer<halves, clamp, int>.Least == 1 && of_integer<halves, clamp, int>.Most == 6);
static_assert(of_integer<id<"[-200..300]">, checked, signed char>.Always && !of_integer<cents, checked, int>.Always);
static_assert(std::same_as<decltype(of_integer<cents, checked, short>.Least), std::int32_t>
              && std::same_as<decltype(of_integer<cents, checked, int>.Least), std::int32_t>);
// An int stays in 32 bits where its raws fit them, every integer is a value, and none needs a division.
static_assert(std::same_as<decltype(of_integer<tens, round_half_even, int>.Least), std::int64_t>
              && std::same_as<decltype(of_integer<id<"[0..359]">, wrap, int>.Least), std::int64_t>
              && std::same_as<decltype(of_integer<id<"[0..255]">, wrap, int>.Least), std::int32_t>
              && std::same_as<decltype(of_integer<id<"[0..5e9]">, checked, int>.Least), std::int64_t>);
static_assert(of_integer<whole64, checked, std::uint64_t>.Always && of_integer<whole64, checked, int>.Most > 0);
static_assert(of_integer<id<"[0..1] <100>">, checked, int>.S == 0);

// The policies whose paths differ. (Every mode under each: fast_paths.test.cpp.)
template <class F>
void under_each_path(F f) {
    f.template operator()<checked>();
    f.template operator()<round_half_even>();
    f.template operator()<clamp | round_half_away>();
    f.template operator()<wrap>();
    f.template operator()<wrap | round_half_even>();
    f.template operator()<wrap | round_toward_zero>();
}

// The integers around both ends of R and of L, and at random.
template <class L, class R>
std::vector<R> integers() {
    std::vector<R> v;
    v.reserve(128); // (GCC 16 warns of an overflow in a growing vector of bytes)
    std::mt19937_64 gen{11};
    const auto      add = [&](auto n) {
        for (int d = -3; d <= 3; ++d)
            v.push_back(static_cast<R>(static_cast<std::uint64_t>(n) + static_cast<std::uint64_t>(d)));
    };
    add(std::numeric_limits<R>::min());
    add(std::numeric_limits<R>::max());
    add(0);
    add(bd::point_v<lower_of<L>>.template to<double>());
    if constexpr (upper_of<L> < 9e18)
        add(static_cast<std::int64_t>(bd::point_v<upper_of<L>>.template to<double>()));
    for (int i = 0; i < 40; ++i)
        v.push_back(static_cast<R>(gen() >> (gen() % 64)));
    return v;
}

template <class L, policy_flag F>
void integers_onto(const char* what) {
    [&]<class... R>(std::type_identity<std::tuple<R...>>) {
        ([&] {
            for (const R n : integers<L, R>())
                expect_same<L, F>(n, what);
        }(), ...);
    }(std::type_identity<std::tuple<signed char, unsigned char, short, unsigned short, int, unsigned, std::int64_t,
                                    std::uint64_t>>{});
}

TEST(StorePlanTest, integers_of_every_type_match_the_exact_store) {
    under_each_path([]<policy_flag F>() {
        integers_onto<id<"[0..255]">, F>("byte");
        integers_onto<id<"[1..12]">, F>("month");
        integers_onto<id<"[-20..1000] 1/100">, F>("cents");
        integers_onto<id<"[5..105] 10">, F>("tens");
        integers_onto<id<"[-7/2..9/2] 1">, F>("halves");
        integers_onto<id<"[-5..5] 5/3">, F>("thirds");
        integers_onto<whole64, F>("whole64");
        integers_onto<id<"[-9223372036854775808..9223372036854775807]">, F>("int64");
        integers_onto<id<"[-4e18..4e18]">, F>("near int64");
        integers_onto<id<"[0..9e18] 3">, F>("threes");
        integers_onto<id<"[-8..8] 0x1p-60">, F>("fine");
    });
}

#if LIBQ_HAS_INT128
TEST(StorePlanTest, integers_of_128_bits_match_the_exact_store) {
    __extension__ using wide = __int128;
    under_each_path([]<policy_flag F>() {
        for (const wide n : {wide{0}, wide{7}, wide{-7}, wide{1} << 63, -(wide{1} << 63), (wide{1} << 63) - 1,
                             -(wide{1} << 63) - 1, wide{1} << 100, -(wide{1} << 100) + 5}) {
            const auto same = [&]<class L>(std::type_identity<L>) {
                same_result<L, F>(L::try_make(n, make_policy<F>()), exact_value_store<L, F>(bd::exact_of(n)),
                                  whole64{0});
            };
            same(std::type_identity<id<"[1..12]">>{});
            same(std::type_identity<id<"[-20..1000] 1/100">>{});
            same(std::type_identity<whole64>{});
        }
    });
}
#endif

// Doubles of every exponent, whole multiples of large powers of two among them.
std::vector<double> doubles(double low, double high) {
    std::mt19937_64     gen{13};
    std::vector<double> v{0.0, -0.0, 5e-324, 0x1p-1022, std::numeric_limits<double>::max()};
    for (int e = -1074; e < 1024; e += 23)
        for (const double m : {1.0, 1.5, 1 + static_cast<double>(gen() >> 11) * 0x1p-53}) {
            v.push_back(std::ldexp(m, e));
            v.push_back(-std::ldexp(m, e));
        }
    for (int i = 0; i < 400; ++i) // around the reach of the kernels, where a product loses its fraction
        v.push_back(std::ldexp(static_cast<double>(static_cast<std::int64_t>(gen())), -63 + 36 + i % 28));
    for (int e = 1; e < 14; ++e) // odd/2^e, where the ties of a decimal notch lie
        for (const double odd : {1.0, 3.0, 5.0, 2047.0}) {
            v.push_back(std::ldexp(odd, -e));
            v.push_back(-std::ldexp(odd, -e));
        }
    for (const double at : {low, high})
        for (int i = 0; i < 8; ++i)
            for (const double step : {0.0, 0.004, 0.005, 0.006, 0.5, 1.0, 5.0}) {
                v.push_back(at + step * i);
                v.push_back(at - step * i);
                v.push_back(std::nextafter(at + step * i, 1e300));
                v.push_back(std::nextafter(at + step * i, -1e300));
            }
    return v;
}
// The predicates say what a checked store does, rounded as L rounds, and whether v is one of L's values.
template <class L, class V>
void predicates_tell(const V& v) {
    constexpr policy_flag own = bd::store_flags_of<L, checked> & (bd::mode_bits | bd::snap);
    using bare = bd::with_flags_t<L, checked>; // (a call without a mode would keep L's)
    const auto rounded = exact_store<bare, own>(v), exact = exact_store<bare, checked>(v);
    EXPECT_EQ(conversion_overflows<L>(v), !rounded && rounded.error() == error::overflow) << text_of(v);
    EXPECT_EQ(conversion_rounds<L>(v), !exact && (rounded || rounded.error() == error::rounding_error)) << text_of(v);
}

template <class L, policy_flag F>
void doubles_onto(const char* what) {
    for (const double v : doubles(bd::point_v<lower_of<L>>.template to<double>(),
                                  bd::point_v<upper_of<L>>.template to<double>())) {
        expect_same<L, F>(v, what);
        if (const float f = static_cast<float>(v); std::isfinite(f))
            expect_same<L, F>(f, what);
    }
    constexpr double inf = std::numeric_limits<double>::infinity();
    if constexpr (has_flag(F, clamp)) {
        EXPECT_TRUE((*fast_store<L, F>(inf) == L{std::cw<upper_of<L>>}));
        EXPECT_TRUE((*fast_store<L, F>(-inf) == L{std::cw<lower_of<L>>}));
    } else {
        EXPECT_EQ((fast_store<L, F>(inf).error()), error::not_finite);
        EXPECT_EQ((fast_store<L, F>(-inf).error()), error::not_finite);
    }
    EXPECT_EQ((fast_store<L, F>(std::numeric_limits<double>::quiet_NaN()).error()), error::not_finite);
}

TEST(StorePlanTest, doubles_of_every_size_match_the_exact_store) {
    under_each_path([]<policy_flag F>() {
        doubles_onto<id<"[0..1000] 1/8">, F>("eighths");
        doubles_onto<id<"[-20..1000] 1/100">, F>("cents");
        doubles_onto<id<"[5..105] 10">, F>("tens");
        doubles_onto<id<"[-180..180) 1/1000">, F>("degrees"); // limits that no double holds
        doubles_onto<id<"[-1/3..10/3] 1/3">, F>("a third");
        doubles_onto<id<"[1/3..10/3] 1/3">, F>("above a third"); // the nearest double lies outside
        doubles_onto<id<"[-10/3..-1/3] 1/3">, F>("below a third");
        doubles_onto<id<"[-1..1] 1e-9">, F>("nano");
        doubles_onto<id<"[-7/2..9/2] 1">, F>("halves");
        doubles_onto<id<"[-5..5] 5/3">, F>("thirds");
        doubles_onto<id<"[-50..50] 1e-17">, F>("fine");
        doubles_onto<id<"[-0x1p60..0x1p60] 0x1p40">, F>("coarse");
        doubles_onto<id<"[0..11258999068426] 1/100">, F>("up to 2^50/100"); // past what a product with an error takes
    });
}

TEST(StorePlanTest, predicates_tell_what_a_store_does) {
    const auto all = []<class... L>(std::type_identity<L>...) {
        ([] {
            for (const double v : doubles(bd::point_v<lower_of<L>>.template to<double>(),
                                          bd::point_v<upper_of<L>>.template to<double>()))
                predicates_tell<L>(v);
            for (const int n : integers<L, int>())
                predicates_tell<L>(n);
            for (const std::uint64_t n : integers<L, std::uint64_t>())
                predicates_tell<L>(n);
        }(), ...);
    };
    all(std::type_identity<id<"[0..1000] 1/8">>{}, std::type_identity<id<"[-20..1000] 1/100">>{},
        std::type_identity<id<"[-20..1000] 1/100 round_half_even">>{},
        std::type_identity<id<"[5..105] 10 clamp|round_floor">>{},
        std::type_identity<id<"[-7/2..9/2] 1 wrap">>{}, std::type_identity<id<"[1/3..10/3] 1/3 round_half_away">>{},
        std::type_identity<id<"[-50..50] 1e-17 round_ceil">>{}, std::type_identity<id<"[0..255] unsafe">>{},
        std::type_identity<id<"[7]">>{}, std::type_identity<id<"[1/2..10] <100>">>{});
}

// What a hook hears, and the value it leaves, against the exact store with the same hook.
struct heard {
    std::optional<std::string> What;
    std::string                Value;
    int                        Code = 0;
    bool operator==(const heard&) const = default;
};
template <class L, policy_flag F, bool Clamp, class V>
void expect_hooked(const V& v) {
    const auto run = [&](auto store) {
        L     l{};
        heard h;
        error code{};
        auto  f = [&](auto&, const auto& x) { h.What = bd::exact_to_string(bd::exact_of(x)); };
        auto  policy{make_policy<F>(code)};
        if constexpr (Clamp) {
            auto a{bd::on_clamp(f)};
            store(l, policy, a);
        } else {
            auto a{bd::on_wrap(f)};
            store(l, policy, a);
        }
        h.Value = bd::exact_to_string(bd::exact_of(l));
        h.Code  = static_cast<int>(code);
        return h;
    };
    const heard got  = run([&](L& l, auto& p, auto& a) { bd::assignment<L, V>::assign(l, v, p, a); });
    const heard want = run([&](L& l, auto& p, auto& a) {
        if constexpr (std::floating_point<V>)
            bd::assign_exact<V>(l, bd::exact_of_double<L>(v), p, a);
        else
            bd::assign_exact<V>(l, bd::exact_of(v), p, a);
    });
    EXPECT_TRUE(got == want) << text_of(v) << ": " << got.What.value_or("nothing") << " and " << got.Value << ", not "
                             << want.What.value_or("nothing") << " and " << want.Value << ", codes " << got.Code << ' '
                             << want.Code;
}
template <class L, policy_flag M>
void hooks_hear() {
    const auto both = [](const auto& v) {
        expect_hooked<L, M | clamp, true>(v);
        expect_hooked<L, M | wrap, false>(v);
    };
    for (int n = -260; n <= 260; ++n) {
        both(n);
        both(static_cast<std::int64_t>(n) * 1'000'000'007);
        both(n * 0.5);
        both(n * 0.77);
        both(n * 1e13);
    }
    for (const auto x : values<id<"[-130..130] 1/2">>)
        both(x);
    for (const auto x : values<id<"[0..300] 25">>)
        both(x);
}
TEST(StorePlanTest, hooks_hear_what_the_exact_store_tells) {
    hooks_hear<id<"[0..59]">, round_half_even>();
    hooks_hear<id<"[0..59]">, checked>();
    hooks_hear<id<"[1..12] 1/4">, round_floor>();
    hooks_hear<id<"[-100..100] 10">, round_half_away>();
    hooks_hear<id<"[1/2..21/2] 1">, round_half_even>();
}
} // namespace fast_path_tests
