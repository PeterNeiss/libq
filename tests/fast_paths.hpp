// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A store by the library's public operation and by the exact path, for fast_paths.test.cpp,
// fast_paths_wide.test.cpp and fast_paths_quotients.test.cpp (one file took 8 GB to compile with the sanitizers).
#pragma once

#include <q/id.hpp>
#include <q/id/io.hpp>

#include <gtest/gtest.h>

#include <concepts>
#include <cstdio>
#include <expected>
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
} // namespace fast_path_tests
