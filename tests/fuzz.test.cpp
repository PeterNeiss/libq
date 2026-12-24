// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// libq.fuzz: deterministic property-based fuzz harness.
//
//   ./libq.fuzz             # random seed (printed at startup)
//   ./libq.fuzz <seed>      # reproduce a previous run
//   ./libq.fuzz <seed> N    # N iterations per property (default 10000)
//
// On any failure, prints the seed and the failing property + iteration.
// Run with the same seed to reproduce.
//---------------------------------------------------------------------------

#include <q/id.hpp>
#include <q/id/casts.hpp>
#include <q/math.hpp>
#include <q/id/predicates.hpp>
#include <q/id/range.hpp>

#include "exact.hpp"
#include "support.hpp"

using q::test::exact;

#include <algorithm>
#include <cmath>
#include <compare>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numbers>
#include <random>
#include <cstdlib>
#include <string>
#include <string_view>

using namespace q;
using namespace q::detail;

//---------------------------------------------------------------------------
// State
//---------------------------------------------------------------------------
struct fuzz_state {
    std::mt19937_64 rng;
    std::uint64_t   seed         = 0;
    long            passed       = 0;
    long            failed       = 0;
    const char*     current_prop = "";
    const char*     current_grid = "";
    long            iter         = 0;
};

#define FUZZ_REQUIRE(s, ...)                                                                              \
    do {                                                                                                  \
        if (__VA_ARGS__) {                                                                                \
            ++(s).passed;                                                                                 \
        } else {                                                                                          \
            ++(s).failed;                                                                                 \
            std::cerr << "FAIL [" << (s).current_grid << "/" << (s).current_prop << "] iter=" << (s).iter \
                      << " expr=" #__VA_ARGS__ " seed=" << (s).seed << "\n";                              \
        }                                                                                                 \
    } while (0)

template <typename Fn>
void guarded(fuzz_state& s, Fn&& fn) {
    try {
        fn();
    } catch (std::exception& e) {
        ++s.failed;
        std::cerr << "THROW [" << s.current_grid << "/" << s.current_prop << "] iter=" << s.iter
                  << " what=" << e.what() << " seed=" << s.seed << "\n";
    }
}

//---------------------------------------------------------------------------
// Helpers
//---------------------------------------------------------------------------
// Random in-range raw value. Direct storage uses [Lower, Upper];
// notch storage uses [0, max_index_of].
template <num_like B>
typename B::raw_type random_in_range_raw(std::mt19937_64& rng) {
    using raw = typename B::raw_type;
    if constexpr (value_storage<B>) {
        auto                                        lo = trunc(detail::lower64<B>);
        auto                                        hi = trunc(detail::upper64<B>);
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        return static_cast<raw>(dist(rng));
    } else {
        std::uniform_int_distribution<std::uint64_t> dist(0, max_index_of<B>);
        return raw_from_offset<B>(dist(rng));
    }
}

inline std::int64_t random_wide_int(std::mt19937_64& rng, std::int64_t span) {
    std::uniform_int_distribution<std::int64_t> dist(-span, span);
    return dist(rng);
}

template <num_like B>
rational to_rational(B b) {
    return b;
}

// |a - b| <= tol. The math operand is a dyadic num: its value is a grid
// point (snapped, low-denominator) and converts to an exact double, while the std:: oracle is a full-precision double.
// We compare in double — subtracting two rationals whose denominators are 1/notch and ~2^52 would overflow int64. The
// args stay `rational` so every call site is unchanged.
inline bool approx_le(rational a, rational b, rational tol) {
    return std::fabs(static_cast<double>(a) - static_cast<double>(b)) <= static_cast<double>(tol);
}

// Relative tolerance for wide-range transcendentals (exp, pow): the allowed
// error grows with the oracle's magnitude. allowed = abstol + rel*|oracle|.
inline bool approx_rel(rational got, double oracle, double rel, rational abstol) {
    return std::fabs(static_cast<double>(got) - oracle) <= static_cast<double>(abstol) + std::fabs(oracle) * rel;
}

//---------------------------------------------------------------------------
// Properties
//---------------------------------------------------------------------------

template <num_like B>
void prop_storage_size(fuzz_state& s) {
    s.current_prop = "storage_size";
    s.iter         = 0;
    FUZZ_REQUIRE(s, sizeof(B) == sizeof(typename B::raw_type));
}

template <num_like B>
void prop_round_trip(fuzz_state& s, long iters) {
    if constexpr (rational_storage<B>)
        return;
    else {
        s.current_prop = "round_trip";
        for (long i = 0; i < iters; ++i) {
            s.iter       = i;
            auto     raw = random_in_range_raw<B>(s.rng);
            B        b   = B::from_raw(raw, unsafe);
            rational v   = to_rational(b);
            FUZZ_REQUIRE(s, v >= detail::lower64<B>);
            FUZZ_REQUIRE(s, v <= detail::upper64<B>);
        }
    }
}

template <num_like B>
void prop_native_compare(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop                                 = "native_compare";
        auto                                        lo = trunc(detail::lower64<B>);
        auto                                        hi = trunc(detail::upper64<B>);
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            std::int64_t v = dist(s.rng);
            B            b = test::store<B>(v);
            FUZZ_REQUIRE(s, b == v);
            FUZZ_REQUIRE(s, !(b != v));
            if (v < hi)
                FUZZ_REQUIRE(s, b < v + 1);
            if (v > lo)
                FUZZ_REQUIRE(s, b > v - 1);
        }
    }
}

template <num_like B>
void prop_clamp(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop    = "clamp";
        using BC          = id<key{grid_of<B>, clamp}>;
        auto         lo   = trunc(detail::lower64<B>);
        auto         hi   = trunc(detail::upper64<B>);
        std::int64_t span = (hi - lo) * 3 + 100;
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            std::int64_t v = lo + random_wide_int(s.rng, span);
            BC           c{v};
            std::int64_t expected = std::clamp<std::int64_t>(v, lo, hi);
            FUZZ_REQUIRE(s, c == expected);
        }
    }
}

template <num_like B>
void prop_wrap(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop     = "wrap";
        using BW           = id<key{grid_of<B>, wrap}>;
        auto         lo    = trunc(detail::lower64<B>);
        auto         hi    = trunc(detail::upper64<B>);
        std::int64_t range = hi - lo + 1;
        std::int64_t span  = range * 3 + 100;
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            std::int64_t v = lo + random_wide_int(s.rng, span);
            BW           w{v};
            std::int64_t expected = ((v - lo) % range + range) % range + lo;
            FUZZ_REQUIRE(s, w == expected);
        }
    }
}

template <num_like B>
void prop_try_make(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop    = "try_make";
        auto         lo   = trunc(detail::lower64<B>);
        auto         hi   = trunc(detail::upper64<B>);
        std::int64_t span = (hi - lo) * 3 + 100;
        for (long i = 0; i < iters; ++i) {
            s.iter                = i;
            std::int64_t v        = lo + random_wide_int(s.rng, span);
            auto         opt      = B::try_make(v);
            bool         in_range = (v >= lo && v <= hi);
            FUZZ_REQUIRE(s, opt.has_value() == in_range);
            if (in_range)
                FUZZ_REQUIRE(s, *opt == v);
        }
    }
}

template <num_like B>
void prop_on_clamp(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop    = "on_clamp";
        using BC          = id<key{grid_of<B>, clamp}>;
        auto         lo   = trunc(detail::lower64<B>);
        auto         hi   = trunc(detail::upper64<B>);
        std::int64_t span = (hi - lo) * 2 + 50;
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            std::int64_t v = lo + random_wide_int(s.rng, span);
            BC           c{lo};
            bool         fired          = false;
            std::int64_t overshoot_seen = 0;
            c.on_clamp([&](auto&, auto over) {
                fired          = true;
                overshoot_seen = test::unwrap(to<std::int64_t>(over));
            })                          = v;

            // Library convention (assignment.hpp apply_clamp): overshoot = rhs - clamped.
            // Signed: positive when above upper, negative when below lower.
            if (v < lo) {
                FUZZ_REQUIRE(s, fired);
                FUZZ_REQUIRE(s, c == lo);
                FUZZ_REQUIRE(s, overshoot_seen == v - lo);
            } else if (v > hi) {
                FUZZ_REQUIRE(s, fired);
                FUZZ_REQUIRE(s, c == hi);
                FUZZ_REQUIRE(s, overshoot_seen == v - hi);
            } else {
                FUZZ_REQUIRE(s, !fired);
                FUZZ_REQUIRE(s, c == v);
            }
        }
    }
}

template <num_like B>
void prop_arith_vs_rational(fuzz_state& s, long iters) {
    if constexpr (rational_storage<B>)
        return;
    else {
        s.current_prop = "arith_vs_rational";
        for (long i = 0; i < iters; ++i) {
            s.iter      = i;
            B        a  = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            B        b  = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            rational ar = to_rational(a);
            rational br = to_rational(b);

            rational    sum_actual  = to_rational(a + b);
            rational    diff_actual = to_rational(a - b);
            const exact sum_expect  = exact{ar} + exact{br};
            const exact diff_expect = exact{ar} - exact{br};
            FUZZ_REQUIRE(s, exact{sum_actual} == sum_expect);
            FUZZ_REQUIRE(s, exact{diff_actual} == diff_expect);
        }
    }
}

template <num_like B>
void prop_mul_vs_rational(fuzz_state& s, long iters) {
    if constexpr (!rational_storage<B>) {
        s.current_prop = "mul_vs_rational";
        for (long i = 0; i < iters; ++i) {
            s.iter                = i;
            B        a            = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            B        b            = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            rational ar           = to_rational(a);
            rational br           = to_rational(b);
            auto     mul_actual_b = a * b;
            rational mul_actual   = to_rational(mul_actual_b);
            FUZZ_REQUIRE(s, exact{mul_actual} == exact{ar} * exact{br});
        }
    }
}

template <num_like A, num_like B>
void prop_cross_add(fuzz_state& s, long iters, const char* pair_name) {
    s.current_prop = "cross_add";
    s.current_grid = pair_name;
    for (long i = 0; i < iters; ++i) {
        s.iter                = i;
        A        a            = A::from_raw(random_in_range_raw<A>(s.rng), unsafe);
        B        b            = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
        rational ar           = to_rational(a);
        rational br           = to_rational(b);
        auto     sum_actual_b = a + b;
        rational sum_actual   = to_rational(sum_actual_b);
        FUZZ_REQUIRE(s, exact{sum_actual} == exact{ar} + exact{br});

        auto     diff_actual_b = a - b;
        rational diff_actual   = to_rational(diff_actual_b);
        FUZZ_REQUIRE(s, exact{diff_actual} == exact{ar} - exact{br});
    }
}

template <num_like B>
void prop_round_trip_construct(fuzz_state& s, long iters) {
    // Pick an in-range raw, decode via value(), re-construct via B{value}, and
    // verify the new num's value matches the original.
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop                                 = "round_trip_construct";
        auto                                        lo = trunc(detail::lower64<B>);
        auto                                        hi = trunc(detail::upper64<B>);
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            std::int64_t v = dist(s.rng);
            B            b = test::store<B>(v);
            FUZZ_REQUIRE(s, b == v);
            // Construct another from the same value via try_make:
            auto opt = B::try_make(v);
            FUZZ_REQUIRE(s, opt.has_value());
            FUZZ_REQUIRE(s, *opt == v);
        }
    }
}

template <num_like B>
void prop_negation(fuzz_state& s, long iters) {
    if constexpr (rational_storage<B>)
        return;
    else {
        s.current_prop = "negation";
        for (long i = 0; i < iters; ++i) {
            s.iter       = i;
            B        a   = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            auto     neg = -a;
            rational ar  = to_rational(a);
            rational nr  = to_rational(neg);
            FUZZ_REQUIRE(s, nr == -ar);
            // double negation is identity on value
            auto     neg2 = -neg;
            rational nr2  = to_rational(neg2);
            FUZZ_REQUIRE(s, nr2 == ar);
        }
    }
}

template <num_like B>
void prop_compound_add_num(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop = "compound_add_num";
        // The delta is itself a num (raw int RHS is now ill-formed). A signed grid
        // spanning ±(Upper−Lower) covers every in-range delta.
        using Delta = id<key{grid{detail::lower64<B> - detail::upper64<B>, detail::upper64<B> - detail::lower64<B>}}>;
        auto lo     = trunc(detail::lower64<B>);
        auto hi     = trunc(detail::upper64<B>);
        // Pick integer initial value and delta such that the result stays in range
        // (the type is `checked` by default; we don't want to throw).
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        for (long i = 0; i < iters; ++i) {
            s.iter                = i;
            std::int64_t start    = dist(s.rng);
            std::int64_t slack_lo = start - lo;
            std::int64_t slack_hi = hi - start;
            // delta in [-slack_lo, +slack_hi]
            std::uniform_int_distribution<std::int64_t> delta_dist(-slack_lo, slack_hi);
            std::int64_t                                delta = delta_dist(s.rng);
            B                                           b     = test::store<B>(start);
            error ec{}; // (the sum stays in range by construction; its type cannot show it)
            b.on_error(ec) += test::store<Delta>(delta);
            FUZZ_REQUIRE(s, b == start + delta && ec == error{});
        }
    }
}

template <num_like B>
void prop_modulo(fuzz_state& s, long iters) {
    // Only applies to integer-aligned grids; result is expected<num, error>.
    // mod requires a rounding mode, so derive a typed alias.
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop = "modulo";
        using BI       = id<key{grid_of<B>, round_toward_zero}>;
        auto lo        = trunc(detail::lower64<B>);
        auto hi        = trunc(detail::upper64<B>);
        if (lo > 0 || hi <= 0) {
            // Trivially: no zero-divisor risk if zero isn't representable; just
            // sample two random values.
            for (long i = 0; i < iters; ++i) {
                s.iter = i;
                BI a   = BI::from_raw(random_in_range_raw<BI>(s.rng), unsafe);
                BI b   = BI::from_raw(random_in_range_raw<BI>(s.rng), unsafe);
                if (b == 0)
                    continue; // possible if hi <= 0 and zero is in range
                auto         r        = mod(a, b, round_toward_zero);
                std::int64_t expected = to<std::int64_t>(a) % to<std::int64_t>(b);
                // mod returns a plain num when B's grid excludes zero, else expected.
                if constexpr (is_expected_v<decltype(r)>) {
                    FUZZ_REQUIRE(s, r.has_value());
                    FUZZ_REQUIRE(s, *r == expected);
                } else
                    FUZZ_REQUIRE(s, r == expected);
            }
        } else {
            // Zero is in range: sample b until non-zero.
            for (long i = 0; i < iters; ++i) {
                s.iter = i;
                BI a   = BI::from_raw(random_in_range_raw<BI>(s.rng), unsafe);
                BI b   = test::store<BI>(0);
                do {
                    b = BI::from_raw(random_in_range_raw<BI>(s.rng), unsafe);
                } while (b == 0);
                auto         r        = mod(a, b, round_toward_zero);
                std::int64_t expected = to<std::int64_t>(a) % to<std::int64_t>(b);
                // mod returns a plain num when B's grid excludes zero, else expected.
                if constexpr (is_expected_v<decltype(r)>) {
                    FUZZ_REQUIRE(s, r.has_value());
                    FUZZ_REQUIRE(s, *r == expected);
                } else
                    FUZZ_REQUIRE(s, r == expected);
            }
        }
    }
}

template <num_like B>
void prop_increment_wrap(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop                                    = "increment_wrap";
        using BW                                          = id<key{grid_of<B>, wrap}>;
        auto                                        lo    = trunc(detail::lower64<B>);
        auto                                        hi    = trunc(detail::upper64<B>);
        std::int64_t                                range = hi - lo + 1;
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        for (long i = 0; i < iters; ++i) {
            s.iter             = i;
            std::int64_t start = dist(s.rng);
            BW           b{start};
            ++b;
            std::int64_t expected = (start + 1 - lo) % range + lo;
            if (expected < lo)
                expected += range;
            FUZZ_REQUIRE(s, b == expected);

            BW b2{start};
            --b2;
            std::int64_t expected2 = ((start - 1 - lo) % range + range) % range + lo;
            FUZZ_REQUIRE(s, b2 == expected2);
        }
    }
}

template <num_like B>
void prop_div_by_zero(fuzz_state& s, long iters) {
    if constexpr (integer_lattice<B> && !rational_storage<B> && detail::lower64<B> <= 0 && detail::upper64<B> >= 0) {
        s.current_prop = "div_by_zero";
        B zero{0};
        for (long i = 0; i < iters; ++i) {
            s.iter = i;
            auto a = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            auto q = a / zero;
            FUZZ_REQUIRE(s, !q.has_value());
        }
    }
}

template <num_like B>
void prop_spaceship_symmetry(fuzz_state& s, long iters) {
    if constexpr (rational_storage<B>)
        return;
    else {
        s.current_prop = "spaceship_symmetry";
        for (long i = 0; i < iters; ++i) {
            s.iter      = i;
            B    a      = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            B    b      = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            auto cmp_ab = (a <=> b);
            auto cmp_ba = (b <=> a);
            if (cmp_ab == std::strong_ordering::equal)
                FUZZ_REQUIRE(s, cmp_ba == std::strong_ordering::equal);
            else if (cmp_ab == std::strong_ordering::less)
                FUZZ_REQUIRE(s, cmp_ba == std::strong_ordering::greater);
            else
                FUZZ_REQUIRE(s, cmp_ba == std::strong_ordering::less);

            bool eq = (a == b);
            FUZZ_REQUIRE(s, eq == (cmp_ab == std::strong_ordering::equal));
        }
    }
}

// Helper: run `fn`, which stores through a reporting channel and returns the
// error it reported, and verify it is the expected one.
template <typename Fn>
bool reports_with(error expected, Fn&& fn) {
    return fn() == expected;
}

// As above, but accepts any of the listed errors (the int64-probe stage and
// the post-probe narrowing stage may legitimately fire different codes).
template <typename Fn>
bool reports_with_any(std::initializer_list<error> codes, Fn&& fn) {
    const error got = fn();
    for (auto c : codes)
        if (got == c)
            return true;
    return false;
}

// The error of a fallible result (error{} for a value).
template <typename R>
error error_of(const R& r) {
    return r ? error{} : r.error();
}

// (Removed: prop_compound_int64_overflow — it forced add/sub/mul_overflow by
// hitting a checked num with a raw int64 extreme RHS. Raw compound assigns are
// gone, and a range-bounded operand can't overflow int64, so the path is moot.)

template <num_like B>
void prop_compound_div_mod_zero(fuzz_state& s, long iters) {
    // `b /= zero` (a num holding 0) takes the compound op's zero guard →
    // report → throws division_by_zero. (Raw `b /= 0` is ill-formed; the
    // num_like `%= zero-num` path needs a rounding integer divisor and is
    // covered for rounding bounds in test_compound_assign.)
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop = "compound_div_zero";
        // The divisor is always 0, so any in-range dividend throws; pick
        // `start` from the grid's actual [lo, hi] (a fully-negative grid has hi < 1,
        // so the old std::max(1, lo) built an inverted, UB distribution range).
        const std::int64_t                          lo = trunc(detail::lower64<B>);
        const std::int64_t                          hi = trunc(detail::upper64<B>);
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        for (long i = 0; i < iters; ++i) {
            s.iter             = i;
            std::int64_t start = dist(s.rng);
            FUZZ_REQUIRE(s, reports_with(error::division_by_zero, [&] {
                             B                    b = test::store<B>(start);
                             const id<"[0..1]"> zero{0};
                             error                ec{};
                             b.on_error(ec) /= zero;
                             return ec;
                         }));
        }
    }
}

template <num_like B>
void prop_compound_num_overshoot(fuzz_state& s, long iters) {
    // Targets id::operator+= (id/detail/core.hpp): the fast path's branch where the result
    // overshoots and the policy lacks clamp/wrap. The catalogue's
    // grids already use the default `checked` policy, so the report path throws
    // overflow. Pick start values where adding `delta` lands outside the
    // grid; skip those that would still fit.
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop = "compound_num_overshoot";
        auto lo        = trunc(detail::lower64<B>);
        auto hi        = trunc(detail::upper64<B>);
        auto range     = hi - lo;
        if (range < 2)
            return;
        std::uniform_int_distribution<std::int64_t> dist(lo, hi);
        for (long i = 0; i < iters; ++i) {
            s.iter             = i;
            std::int64_t start = dist(s.rng);
            // Use delta = hi so the sum is start + hi.
            std::int64_t sum        = start + hi;
            bool         overshoots = (sum < lo || sum > hi);
            if (!overshoots)
                continue;
            FUZZ_REQUIRE(s, reports_with(error::overflow, [&] {
                             B     b     = test::store<B>(start);
                             B     delta = test::store<B>(hi);
                             error ec{};
                             b.on_error(ec) += delta;
                             return ec;
                         }));
        }
    }
}

template <num_like B>
void prop_non_notch_assign(fuzz_state& s, long iters) {
    // Targets the off-notch store in assignment.hpp: round_half_away, round_toward_zero's
    // silent floor, the checked rounding_error report (throws), and the silent
    // floor under unsafe. Only meaningful for fixed-point grids (notch != 1).
    if constexpr (!integer_lattice<B> && !rational_storage<B>) {
        s.current_prop = "non_notch_assign";
        // The catalogue's B already uses the default `checked` policy, so a non-
        // notch-aligned assignment to B must throw rounding_error.
        using BIR                = id<key{grid_of<B>, round_toward_zero}>; // silent floor
        using BRN                = id<key{grid_of<B>, round_half_away}>;   // nearest
        using BNONE              = id<key{grid_of<B>, unsafe}>;            // unchecked (unsafe carries the rounding)
        constexpr rational notch = detail::notch64<B>;
        constexpr rational lo    = detail::lower64<B>;
        constexpr rational hi    = detail::upper64<B>;
        constexpr rational half  = (notch / 2_r);

        for (long i = 0; i < iters; ++i) {
            s.iter = i;
            // pick a notch-aligned in-range value, then add half-notch to land
            // strictly between two notches.
            std::uniform_int_distribution<std::uint64_t> dist(0, max_index_of<B> - 1);
            std::uint64_t                                k = dist(s.rng);
            const auto on_notch   = static_cast<rational>(exact{lo} + exact{k} * exact{notch});
            const auto mid        = static_cast<rational>(exact{on_notch} + exact{half});
            const auto next_notch = static_cast<rational>(exact{on_notch} + exact{notch});
            // Stay in range:
            if (mid > hi)
                continue;

            // `mid` is an exact half between on_notch (lower) and next_notch (higher).
            // The library rounds in VALUE space (storage.hpp round_quotient): round_toward_zero
            // and `none` truncate TOWARD ZERO (not floor — that's round_floor), and
            // round_half_away rounds HALF AWAY FROM ZERO. So the expected notch is the
            // smaller-|·| candidate for round_toward_zero and the larger-|·| candidate for
            // round_half_away. For mid >= 0 these are on_notch / next_notch; for mid < 0
            // they swap — which is what the negative-Lower grids exercise.
            const bool on_smaller  = q::detail::abs(on_notch) <= q::detail::abs(next_notch);
            rational   toward_zero = on_smaller ? on_notch : next_notch; // round_toward_zero, or none
            rational   away_zero   = on_smaller ? next_notch : on_notch; // round_half_away
            const bool tz_in       = toward_zero >= lo && toward_zero <= hi;
            const bool az_in       = away_zero >= lo && away_zero <= hi;

            // Default-policy (checked) B: must throw rounding_error (sign-independent).
            FUZZ_REQUIRE(s, reports_with(error::rounding_error, [&] {
                             B     b;
                             error ec{};
                             b.on_error(ec) = mid;
                             return ec;
                         }));

            // round_toward_zero: silent truncate toward zero.
            if (tz_in)
                FUZZ_REQUIRE(s, !reports_with(error::rounding_error, [&] {
                                 BIR   b;
                                 error ec{};
                                 b.on_error(ec) = mid;
                                 rational got   = b;
                                 FUZZ_REQUIRE(s, got == toward_zero);
                                 return ec;
                             }));

            // round_half_away: silent round half away from zero.
            if (az_in)
                FUZZ_REQUIRE(s, !reports_with(error::rounding_error, [&] {
                                 BRN   b;
                                 error ec{};
                                 b.on_error(ec) = mid;
                                 rational got   = b;
                                 FUZZ_REQUIRE(s, got == away_zero);
                                 return ec;
                             }));

            // Unchecked policy (unsafe): silent truncate toward zero (assignment.hpp).
            // (`none` is checked like every policy without `unsafe`.)
            if (tz_in)
                FUZZ_REQUIRE(s, !reports_with(error::rounding_error, [&] {
                                 BNONE b;
                                 error ec{};
                                 b.on_error(ec) = mid;
                                 rational got   = b;
                                 FUZZ_REQUIRE(s, got == toward_zero);
                                 return ec;
                             }));
        }
    }
}

template <num_like B>
void prop_subnormal_construct(fuzz_state& s, long iters) {
    // Targets float_bits.hpp — abs_fraction shift cap for very small doubles.
    // The path is taken when the input double has a negative exponent so large
    // that bits-exponent > 62. Any double in (0, 2^-62) qualifies.
    if constexpr (!integer_lattice<B> && !rational_storage<B>) {
        s.current_prop                   = "subnormal_construct";
        using BIR                        = id<key{grid_of<B>, round_toward_zero}>;
        constexpr rational lo            = detail::lower64<B>;
        constexpr rational hi            = detail::upper64<B>;
        constexpr bool     zero_in_range = (lo <= 0) && (hi >= 0);
        if (!zero_in_range)
            return;
        // The floor of a tiny positive value: 0, or on a lattice that misses 0
        // the point just below it.
        constexpr rational                     n     = detail::notch64<B>;
        constexpr rational                     below = lo + rational{floor(-lo / n)} * n;
        std::uniform_real_distribution<double> mantissa(1.0, 2.0);
        std::uniform_int_distribution<int>     exp_dist(-300, -70);
        for (long i = 0; i < iters; ++i) {
            s.iter   = i;
            double v = mantissa(s.rng) * std::pow(2.0, exp_dist(s.rng));
            // round_toward_zero → silent floor; should not throw and should land on 0.
            FUZZ_REQUIRE(s, !reports_with(error::rounding_error, [&] {
                             BIR   b;
                             error ec{};
                             b.on_error(ec) = v;
                             rational got   = b;
                             // Floored toward lo, but for tiny v near zero the floor is 0 (or lo).
                             FUZZ_REQUIRE(s, got == 0 || got == lo || (!anchored<B> && got == below));
                             return ec;
                         }));
        }
    }
}

void prop_interval_eq(fuzz_state& s) {
    // Targets interval's operator<=> (interval.hpp): the equivalent return.
    s.current_prop = "interval_eq";
    s.iter         = 0;
    std::uniform_int_distribution<std::int64_t> dist(-1000, 1000);
    for (int i = 0; i < 50; ++i) {
        std::int64_t a = dist(s.rng);
        std::int64_t b = a + std::abs(dist(s.rng)); // ensure b >= a
        interval     x{rational{a}, rational{b}};
        interval     y{rational{a}, rational{b}};
        FUZZ_REQUIRE(s, (x <=> y) == std::partial_ordering::equivalent);
        interval z{rational{a - 1}, rational{b}};
        FUZZ_REQUIRE(s, (x <=> z) == std::partial_ordering::unordered);
    }
}

void prop_expected_throws(fuzz_state& s) {
    // A fallible result holding an error throws std::bad_expected_access from
    // .value() (std::expected's own); a num does not store it.
    s.current_prop        = "expected_throws";
    s.iter                = 0;
    using B               = id<"[0..100]">;
    bool        got_throw = false;
    std::string what;
    try {
        (void)(B{7} / B{0}).value();
    } catch (const std::bad_expected_access<error>& e) {
        got_throw = true;
        what      = e.what();
        FUZZ_REQUIRE(s, e.error() == error::division_by_zero);
    } catch (...) {
    } // NOLINT(bugprone-empty-catch): deliberate — the assert below verifies the expected throw fired
    FUZZ_REQUIRE(s, got_throw);
    FUZZ_REQUIRE(s, !what.empty());

    // No num stores an expected; try_make passes its error on.
    using Q = std::remove_cvref_t<decltype(*(B{7} / B{1}))>;
    static_assert(!std::is_constructible_v<Q, decltype(B{7} / B{0})>);
    FUZZ_REQUIRE(s, Q::try_make(B{7} / B{0}).error() == error::division_by_zero);
}

template <num_like B>
void prop_compound_add_same_num(fuzz_state& s, long iters) {
    // Targets the fallback path of id::operator+=(num_like R) (id/detail/core.hpp)
    // when the fast path's encoding constraints don't hold (typically fractional
    // grids whose Lower != 0 on at least one side, or notches that mismatch).
    // For grids whose value ranges allow it, b += b should still produce 2*b
    // (or saturate/throw on overshoot). We restrict to picks that stay in range.
    // (On an unanchored lattice b + b lies on another lattice: not assignable
    // back without rounding.)
    if constexpr (!rational_storage<B> && anchored<B>) {
        s.current_prop = "compound_add_same_num";
        for (long i = 0; i < iters; ++i) {
            s.iter             = i;
            B           a      = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            B           delta  = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            rational    ar     = to_rational(a);
            rational    dr     = to_rational(delta);
            const exact expect = exact{ar} + exact{dr};
            // Skip if result lands outside the grid (avoids checked-policy throw).
            if (expect < exact{detail::lower64<B>} || expect > exact{detail::upper64<B>})
                continue;
            error ec{}; // (in range by the check above; the type cannot show it)
            a.on_error(ec) += delta;
            FUZZ_REQUIRE(s, exact{to_rational(a)} == expect);
        }
    }
}

template <num_like B>
void prop_raw_rational_arith(fuzz_state& s, long iters) {
    // Targets the rational_storage<result> branches of addition<L, R>::add
    // (addition.hpp) and multiplication<L, R>::mul (multiplication.hpp). For raw-rational grids (notch=0)
    // arithmetic goes through the rational-add/mul paths directly. Most random
    // small-integer values won't overflow the rational machinery, so we mostly
    // exercise the success branches; occasional out-of-range results land in
    // the error path.
    if constexpr (rational_storage<B>) {
        s.current_prop                                 = "raw_rational_arith";
        rational                                    lo = detail::lower64<B>;
        rational                                    hi = detail::upper64<B>;
        std::uniform_int_distribution<std::int64_t> num_dist(trunc(lo) + 1, trunc(hi) - 1);
        std::uniform_int_distribution<std::int64_t> den_dist(1, 7);
        for (long i = 0; i < iters; ++i) {
            s.iter = i;
            // Mix integer and small-fraction inputs so rational add/mul exercises
            // both the ad==1 fast path and the general denominator path.
            std::int64_t av_num = num_dist(s.rng), bv_num = num_dist(s.rng);
            std::int64_t av_den = den_dist(s.rng), bv_den = den_dist(s.rng);
            rational     ar{av_num, av_den};
            rational     br{bv_num, bv_den};
            // Skip if assignment would push outside the grid.
            if (ar < lo || ar > hi || br < lo || br > hi)
                continue;
            B           a           = B::from_raw(ar, unsafe);
            B           b           = B::from_raw(br, unsafe);
            auto        sum         = a + b;
            auto        prod        = a * b;
            const exact expect_sum  = exact{ar} + exact{br};
            const exact expect_prod = exact{ar} * exact{br};
            // sum/prod is either id<key{...}> or std::expected<id<key{...}>, error> depending
            // on whether the operation needs an overflow check (driven by policy).
            auto check = [&](auto v, const exact& expected) {
                if constexpr (requires { v.has_value(); }) {
                    FUZZ_REQUIRE(s, v.has_value());
                    if (v.has_value())
                        FUZZ_REQUIRE(s, exact{rational{*v}} == expected);
                } else {
                    FUZZ_REQUIRE(s, exact{rational{v}} == expected);
                }
            };
            check(sum, expect_sum);
            check(prod, expect_prod);
        }
    }
}

// True for fixed-point grids whose notch is 1/2^K — the only ones whose grid
// points (and half-notch midpoints) are exactly representable as doubles, so
// the arithmetic-only cast/predicate APIs can be driven without rounding the
// oracle. (money's 1/100 notch is deliberately excluded.)
template <num_like B>
inline constexpr bool DyadicNotch = [] {
    if constexpr (rational_storage<B> || integer_lattice<B>)
        return false;
    else {
        std::int64_t d = abs_den(detail::notch64<B>.Den);
        return detail::notch64<B>.Num == 1 && (d & (d - 1)) == 0;
    }
}();

template <num_like B>
void prop_casts(fuzz_state& s, long iters) {
    // Free-function cast API on integer grids: exact integer oracles.
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop     = "casts";
        auto         lo    = trunc(detail::lower64<B>);
        auto         hi    = trunc(detail::upper64<B>);
        std::int64_t range = hi - lo + 1;
        std::int64_t span  = range * 3 + 100;
        for (long i = 0; i < iters; ++i) {
            s.iter          = i;
            std::int64_t v  = lo + random_wide_int(s.rng, span);
            std::int64_t cl = std::clamp<std::int64_t>(v, lo, hi);
            FUZZ_REQUIRE(s, B{v, clamp} == cl);
            std::int64_t wexpect = ((v - lo) % range + range) % range + lo;
            FUZZ_REQUIRE(s, B{v, wrap} == wexpect);
            // notch == 1, so floor/ceil/round are no-ops after the clamp.
            FUZZ_REQUIRE(s, B{v, clamp | round_floor} == cl);
            FUZZ_REQUIRE(s, B{v, clamp | round_ceil} == cl);
            FUZZ_REQUIRE(s, B{v, clamp | round_half_away} == cl);
            if (v >= lo && v <= hi) {
                FUZZ_REQUIRE(s, exact_cast<B>(v) == v);
                FUZZ_REQUIRE(s, B{v, unsafe} == v);
            } else
                FUZZ_REQUIRE(s, error_of(exact_cast<B>(v)) == error::overflow);
        }
    }
}

template <num_like B>
void prop_casts_fixed(fuzz_state& s, long iters) {
    // the clamp constructor<B, round_floor / round_ceil> on dyadic fixed-point grids: a half-notch
    // midpoint floors to the notch below and ceils to the notch above.
    if constexpr (DyadicNotch<B>) {
        s.current_prop           = "casts_fixed";
        constexpr rational notch = detail::notch64<B>;
        constexpr rational lo    = detail::lower64<B>;
        constexpr rational half  = (notch / 2_r);
        for (long i = 0; i < iters; ++i) {
            s.iter = i;
            std::uniform_int_distribution<std::uint64_t> dist(0, max_index_of<B> - 1);
            std::uint64_t                                k = dist(s.rng);
            const auto on_notch = static_cast<rational>(exact{lo} + exact{k} * exact{notch});
            const auto next     = static_cast<rational>(exact{on_notch} + exact{notch});
            const auto mid      = static_cast<double>(exact{on_notch} + exact{half});
            FUZZ_REQUIRE(s, to_rational(test::store<B, clamp | round_floor>(mid)) == on_notch);
            FUZZ_REQUIRE(s, to_rational(test::store<B, clamp | round_ceil>(mid)) == next);
        }
    }
}

template <num_like B>
void prop_predicates(fuzz_state& s, long iters) {
    // conversion_overflows / conversion_rounds / conversion_loses must agree with the actual
    // checked conversion outcome.
    if constexpr (integer_lattice<B> && !rational_storage<B>) {
        s.current_prop    = "predicates";
        auto         lo   = trunc(detail::lower64<B>);
        auto         hi   = trunc(detail::upper64<B>);
        std::int64_t span = (hi - lo) * 3 + 100;
        for (long i = 0; i < iters; ++i) {
            s.iter                = i;
            std::int64_t v        = lo + random_wide_int(s.rng, span);
            bool         in_range = (v >= lo && v <= hi);
            FUZZ_REQUIRE(s, conversion_overflows<B>(v) == !in_range);
            FUZZ_REQUIRE(s, !conversion_rounds<B>(v)); // integer grid never truncates
            bool lossy = conversion_loses<B>(v);
            bool threw =
                reports_with_any({error::overflow, error::rounding_error}, [&] { return error_of(exact_cast<B>(v)); });
            FUZZ_REQUIRE(s, lossy == threw);
        }
    } else if constexpr (DyadicNotch<B>) {
        s.current_prop           = "predicates";
        constexpr rational notch = detail::notch64<B>;
        constexpr rational lo    = detail::lower64<B>;
        constexpr rational hi    = detail::upper64<B>;
        constexpr rational half  = (notch / 2_r);
        for (long i = 0; i < iters; ++i) {
            s.iter = i;
            std::uniform_int_distribution<std::uint64_t> dist(0, max_index_of<B>);
            std::uint64_t                                k = dist(s.rng);
            const auto on_notch                            = static_cast<double>(exact{lo} + exact{k} * exact{notch});
            // On-notch, in range: nothing lost.
            FUZZ_REQUIRE(s, !conversion_overflows<B>(on_notch));
            FUZZ_REQUIRE(s, !conversion_rounds<B>(on_notch));
            FUZZ_REQUIRE(s, !conversion_loses<B>(on_notch));
            // Half-notch midpoint, in range: truncates (lossy) but does not overflow.
            if (k < max_index_of<B>) {
                double mid = on_notch + static_cast<double>(half);
                FUZZ_REQUIRE(s, !conversion_overflows<B>(mid));
                FUZZ_REQUIRE(s, conversion_rounds<B>(mid));
                FUZZ_REQUIRE(s, conversion_loses<B>(mid));
                FUZZ_REQUIRE(s, error_of(exact_cast<B>(mid)) == error::rounding_error);
            }
            // Above the top notch: overflow (lossy).
            constexpr double over = static_cast<double>((hi + notch));
            FUZZ_REQUIRE(s, conversion_overflows<B>(over));
            FUZZ_REQUIRE(s, conversion_loses<B>(over));
        }
    }
}

template <num_like B>
void prop_range(fuzz_state& s, long iters) {
    // num_range walks every notch slot exactly once; a mid-range start rotates
    // the sequence. The first start walks the whole range; every other one checks
    // its ends, the wrap past the top (stepping across it) and random positions,
    // which is where a rotation can go wrong, so a 65536-slot grid costs one walk.
    // Capped so the billion-wide catalogue grids stay fast.
    if constexpr (!rational_storage<B>) {
        constexpr std::uint64_t N = max_index_of<B> + 1;
        if constexpr (N <= 100000) {
            s.current_prop                                  = "range";
            using R                                         = num_range<B>;
            long                                         it = std::min<long>(iters, 200);
            std::uniform_int_distribution<std::uint64_t> kdist(0, N - 1);
            for (long i = 0; i < it; ++i) {
                s.iter          = i;
                std::uint64_t k = kdist(s.rng);
                const auto    start =
                    static_cast<rational>(exact{detail::lower64<B>} + exact{k} * exact{detail::notch64<B>});
                R r{test::store<typename R::value_type>(start)};
                FUZZ_REQUIRE(s, r.size() == N);
                // The value at position idx: slot (k + idx) mod N.
                const auto expect = [&](std::uint64_t idx) {
                    return exact{detail::lower64<B>} + exact{(k + idx) % N} * exact{detail::notch64<B>};
                };
                // Random access agrees with the walk.
                const auto at = [&](std::uint64_t idx) {
                    FUZZ_REQUIRE(s,
                                 exact{to_rational(r.begin()[static_cast<std::int64_t>(idx)])} == expect(idx));
                };
                if (i == 0) {
                    std::uint64_t idx = 0;
                    for (auto b : r) {
                        FUZZ_REQUIRE(s, exact{to_rational(b)} == expect(idx));
                        at(idx);
                        ++idx;
                    }
                    FUZZ_REQUIRE(s, idx == N);
                } else {
                    const std::uint64_t wrap{(N - k) % N}; // the position of slot 0
                    auto                pos{r.begin() + static_cast<std::int64_t>(wrap >= 2 ? wrap - 2 : 0)};
                    for (std::uint64_t idx = wrap >= 2 ? wrap - 2 : 0; idx < std::min(wrap + 2, N); ++idx, ++pos)
                        FUZZ_REQUIRE(s, exact{to_rational(*pos)} == expect(idx));
                    std::uniform_int_distribution<std::uint64_t> pdist(0, N - 1);
                    for (const std::uint64_t idx : {std::uint64_t{0}, N - 1, pdist(s.rng), pdist(s.rng), pdist(s.rng)})
                        at(idx);
                }
                FUZZ_REQUIRE(s, r.begin() + static_cast<std::int64_t>(N) == r.end());
            }
        }
    }
}

//---------------------------------------------------------------------------
// Standalone cmath properties — dedicated grids satisfying each function's
// domain/notch static_asserts. Oracles use <cmath> (test-only floating point).
//---------------------------------------------------------------------------
void prop_cmath_exact(fuzz_state& s, long iters) {
    // abs/floor/ceil/round/trunc/fmod against exact rational oracles.
    using M        = id<"[-8..8] 1/16384 round_half_away">;
    s.current_grid = "cmath";
    s.current_prop = "cmath_exact";
    for (long i = 0; i < iters; ++i) {
        s.iter      = i;
        M        x  = M::from_raw(random_in_range_raw<M>(s.rng), unsafe);
        M        y  = M::from_raw(random_in_range_raw<M>(s.rng), unsafe);
        rational xr = x, yr = y;
        FUZZ_REQUIRE(s, rational{math::abs(x)} == q::detail::abs(xr));
        FUZZ_REQUIRE(s, rational{math::floor(x)} == rational{floor(xr)});
        FUZZ_REQUIRE(s, rational{math::trunc(x)} == rational{trunc(xr)});
        FUZZ_REQUIRE(s, rational{math::round(x)} == rational{round(xr)});
        FUZZ_REQUIRE(s, rational{math::ceil(x)} == -rational{floor((-xr))});
        if (yr != 0) {
            // Truncated-division remainder: x - trunc(x/y)*y (matches std::fmod).
            const exact rem = exact{xr} - trunc(exact{xr} / exact{yr}) * exact{yr};
            const auto  r   = math::fmod(x, y); // y's grid spans 0: expected
            FUZZ_REQUIRE(s, r.has_value() && exact{to_rational(*r)} == rem);
        } else
            FUZZ_REQUIRE(s, math::fmod(x, y).error() == error::division_by_zero);
    }
}

void prop_sqrt(fuzz_state& s, long iters) {
    using In       = id<"[0..4] 1/65536 round_half_away">;
    using Out      = id<"[0..2] 1/16384 round_half_away">;
    s.current_grid = "cmath";
    s.current_prop = "sqrt";
    const rational tol{4, 16384}; // ~2 output notches (double-rounding)
    for (long i = 0; i < iters; ++i) {
        s.iter          = i;
        In       x      = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
        rational xr     = x;
        rational rr     = Out{math::sqrt(x)};
        double   oracle = std::sqrt(static_cast<double>(xr));
        FUZZ_REQUIRE(s, approx_le(rr, rational{oracle}, tol));
    }

    // A second grid, [0, 1] (one reaching below 0 is a compile error:
    // fail/sqrt_domain).
    s.current_prop = "sqrt_unit";
    using SIn      = id<"[0..1] 1/65536 round_half_away">;
    for (long i = 0; i < iters; ++i) {
        s.iter        = i;
        SIn        x  = SIn::from_raw(random_in_range_raw<SIn>(s.rng), unsafe);
        rational   xr = x;
        const auto r  = math::sqrt(x);
        FUZZ_REQUIRE(s, approx_le(rational{r}, rational{std::sqrt(static_cast<double>(xr))}, tol));
    }
}

void prop_sin_cos(fuzz_state& s, long iters) {
    using A        = id<"[-8..8] 1/16384 round_half_away">;
    s.current_grid = "cmath";
    s.current_prop = "sin_cos";
    const rational tol{8, 16384};
    const rational id_tol{64, 16384};
    for (long i = 0; i < iters; ++i) {
        s.iter      = i;
        A        a  = A::from_raw(random_in_range_raw<A>(s.rng), unsafe);
        double   ad = to<double>(a);
        rational sn = math::sin(a);
        rational cs = math::cos(a);
        FUZZ_REQUIRE(s, approx_le(sn, rational{std::sin(ad)}, tol));
        FUZZ_REQUIRE(s, approx_le(cs, rational{std::cos(ad)}, tol));
        const auto sum = static_cast<rational>(exact{sn} * exact{sn} + exact{cs} * exact{cs});
        FUZZ_REQUIRE(s, approx_le(sum, 1_r, id_tol));
    }
}

void prop_tan(fuzz_state& s, long iters) {
    using A        = id<"[-3/2..3/2] 1/16384 round_half_away">; // one branch
    s.current_grid = "cmath";
    s.current_prop = "tan";
    const rational tol{16, 1024};
    for (long i = 0; i < iters; ++i) {
        s.iter        = i;
        A          a  = A::from_raw(random_in_range_raw<A>(s.rng), unsafe);
        double     ad = to<double>(a);
        const auto t  = math::tan(a); // plain: the branch holds no pole
        double     o  = std::tan(ad);
        // Skip the steep region where the double oracle diverges faster than
        // the tolerance; the result there is still valid.
        if (std::abs(o) <= 8.0)
            FUZZ_REQUIRE(s, approx_le(rational{t}, rational{o}, tol));
    }
}

void prop_exp_log(fuzz_state& s, long iters) {
    s.current_grid = "cmath";

    {
        using In       = id<"[-4..4] 1/16384 round_half_away">;
        s.current_prop = "exp2";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            FUZZ_REQUIRE(s, approx_rel(rational{math::exp2(x)}, std::exp2(xd), 0.01, rational{8, 16384}));
        }
    }
    {
        using In       = id<"[0x1p-8..256] 1/16384 round_half_away">;
        s.current_prop = "log2";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            FUZZ_REQUIRE(s, approx_le(rational{math::log2(x)}, rational{std::log2(xd)}, rational{16, 16384}));
        }
    }
    {
        using In       = id<"[-10..10] 1/16384 round_half_away">;
        s.current_prop = "exp";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            FUZZ_REQUIRE(s, approx_rel(rational{math::exp(x)}, std::exp(xd), 0.01, rational{4, 256}));
        }
    }
    {
        using In       = id<"[0x1p-8..256] 1/256 round_half_away">;
        s.current_prop = "log";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            // log's auto output is Q.8 (notch 1/256), so accuracy is a few Q.8 ULP.
            FUZZ_REQUIRE(s, approx_le(rational{math::log(x)}, rational{std::log(xd)}, rational{8, 256}));
        }
    }
    {
        using In       = id<"[-9..9] 1/16384 round_half_away">;
        s.current_prop = "pow_base";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            double o  = std::pow(10.0, xd);
            if (o > 60000.0)
                continue; // stay inside the output grid range
            FUZZ_REQUIRE(s, approx_rel(rational{math::pow_base<10>(x)}, o, 0.01, rational{4, 256}));
        }
    }
}

void prop_atan2(fuzz_state& s, long iters) {
    using In       = id<"[-1..1] 1/16384 round_half_away">;
    s.current_grid = "cmath";
    s.current_prop = "atan2";
    const rational tol{16, 16384}; // radians: a few output notches
    const double   pi = std::numbers::pi_v<double>;
    for (long i = 0; i < iters; ++i) {
        s.iter      = i;
        In       y  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
        In       x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
        rational yr = y, xr = x;
        if (yr == 0 && xr == 0)
            continue; // degenerate
        double rad = std::atan2(static_cast<double>(yr), static_cast<double>(xr));
        if (std::abs(rad) > 0.98 * pi)
            continue; // ±π wraparound boundary
        FUZZ_REQUIRE(s, approx_le(rational{math::atan2(y, x)}, rational{rad}, tol));
    }
}

// Extended transcendentals (#3): inverse trig (radians), hyperbolic, log10,
// cbrt, hypot, pow. Each is checked against the std::<cmath> oracle in double.
void prop_extended_math(fuzz_state& s, long iters) {
    s.current_grid = "cmath";
    const rational tol{16, 16384};

    // Inverse trig — input [-1, 1], output radians.
    {
        using In = id<"[-1..1] 1/65536 round_half_away">;
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            In     x       = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd      = to<double>(x);
            s.current_prop = "atan";
            FUZZ_REQUIRE(s, approx_le(rational{math::atan(x)}, rational{std::atan(xd)}, tol));
            s.current_prop = "asin";
            FUZZ_REQUIRE(s, approx_le(rational{math::asin(x)}, rational{std::asin(xd)}, tol));
            s.current_prop = "acos";
            FUZZ_REQUIRE(s, approx_le(rational{math::acos(x)}, rational{std::acos(xd)}, tol));
        }
    }

    // Hyperbolic — input [-10, 10].
    {
        using In = id<"[-10..10] 1/65536 round_half_away">;
        for (long i = 0; i < iters; ++i) {
            s.iter         = i;
            In     x       = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd      = to<double>(x);
            s.current_prop = "sinh";
            FUZZ_REQUIRE(s, approx_rel(rational{math::sinh(x)}, std::sinh(xd), 0.01, tol));
            s.current_prop = "cosh";
            FUZZ_REQUIRE(s, approx_rel(rational{math::cosh(x)}, std::cosh(xd), 0.01, tol));
            s.current_prop = "tanh";
            FUZZ_REQUIRE(s, approx_le(rational{math::tanh(x)}, rational{std::tanh(xd)}, tol));
        }
    }

    // log10 — input (0, 1024].
    {
        using In       = id<"[1..1024] 1/65536 round_half_away">;
        s.current_prop = "log10";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            FUZZ_REQUIRE(s, approx_le(rational{math::log10(x)}, rational{std::log10(xd)}, tol));
        }
    }

    // cbrt — signed input.
    {
        using In       = id<"[-16..16] 1/65536 round_half_away">;
        s.current_prop = "cbrt";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            FUZZ_REQUIRE(s, approx_rel(rational{math::cbrt(x)}, std::cbrt(xd), 0.01, tol));
        }
    }

    // hypot — two signed inputs.
    {
        using In       = id<"[-16..16] 1/65536 round_half_away">;
        s.current_prop = "hypot";
        for (long i = 0; i < iters; ++i) {
            s.iter    = i;
            In     x  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            In     y  = In::from_raw(random_in_range_raw<In>(s.rng), unsafe);
            double xd = to<double>(x);
            double yd = to<double>(y);
            FUZZ_REQUIRE(s, approx_rel(rational{math::hypot(x, y)}, std::hypot(xd, yd), 0.01, tol));
        }
    }

    // pow — positive base, returns expected.
    {
        using B        = id<"[1..16] 1/65536 round_half_away">;
        using E        = id<"[-4..8] 1/65536 round_half_away">;
        s.current_prop = "pow";
        for (long i = 0; i < iters; ++i) {
            s.iter        = i;
            B          b  = B::from_raw(random_in_range_raw<B>(s.rng), unsafe);
            E          e  = E::from_raw(random_in_range_raw<E>(s.rng), unsafe);
            double     bd = to<double>(b);
            double     ed = to<double>(e);
            double     o  = std::pow(bd, ed);
            const auto r  = math::pow(b, e); // plain: a positive base, the deduced range
            if (o < 1e6)
                FUZZ_REQUIRE(s, approx_rel(rational{r}, o, 0.02, rational{8, 256}));
        }
    }
}

// Wrap on fractional / notch grids with a num_like rhs (#6). The integer
// fast path only fires on unit-integer grids; these destinations route through
// the rational modular wrap. Oracle: the wrapped value must land in range and
// within one notch of v reduced modulo the period (Upper - Lower + Notch).
void prop_wrap_fractional(fuzz_state& s, long iters) {
    s.current_grid = "wrap_frac";

    auto check =
        [&](auto dst_tag, auto src_tag, const char* name, rational period, rational lo, rational hi, rational notch) {
            using Dst      = typename decltype(dst_tag)::type;
            using Src      = typename decltype(src_tag)::type;
            s.current_prop = name;
            for (long i = 0; i < iters; ++i) {
                s.iter       = i;
                Src      src = Src::from_raw(random_in_range_raw<Src>(s.rng), unsafe);
                rational v   = src;
                Dst      d{src};
                rational out = d;
                // In range.
                FUZZ_REQUIRE(s, out >= lo && out <= hi);
                // out ≡ v (mod period): (v - out)/period is (near) an integer.
                const exact q       = floor((exact{v} - exact{lo}) / exact{period});
                const exact reduced = exact{v} - q * exact{period};
                const exact off     = exact{out} - reduced;
                FUZZ_REQUIRE(s, (off < exact{0} ? -off : off) <= exact{notch});
            }
        };

    struct A {
        using type = id<"[0..1] 1/4 wrap|round_half_away">;
    };
    struct B1 {
        using type = id<"[-2..2] 1/4 round_half_away">;
    };
    check(A{}, B1{}, "wf_0_1_q4", rational{5, 4}, rational{0}, rational{1}, rational{1, 4});

    struct C {
        using type = id<"[1/2..5/2] 1/2 wrap|round_half_away">;
    };
    struct D {
        using type = id<"[-4..4] 1/2 round_half_away">;
    };
    check(C{}, D{}, "wf_half_q2", rational{5, 2}, rational{1, 2}, rational{5, 2}, rational{1, 2});
}

//---------------------------------------------------------------------------
// Per-grid runner
//---------------------------------------------------------------------------
template <num_like B>
void run_props(fuzz_state& s, long iters, const char* name) {
    s.current_grid = name;
    guarded(s, [&] { prop_storage_size<B>(s); });
    guarded(s, [&] { prop_round_trip<B>(s, iters); });
    guarded(s, [&] { prop_round_trip_construct<B>(s, iters); });
    guarded(s, [&] { prop_native_compare<B>(s, iters); });
    guarded(s, [&] { prop_clamp<B>(s, iters); });
    guarded(s, [&] { prop_wrap<B>(s, iters); });
    guarded(s, [&] { prop_try_make<B>(s, iters); });
    guarded(s, [&] { prop_on_clamp<B>(s, iters); });
    guarded(s, [&] { prop_arith_vs_rational<B>(s, iters); });
    guarded(s, [&] { prop_mul_vs_rational<B>(s, iters); });
    guarded(s, [&] { prop_negation<B>(s, iters); });
    guarded(s, [&] { prop_compound_add_num<B>(s, iters); });
    guarded(s, [&] { prop_modulo<B>(s, iters); });
    guarded(s, [&] { prop_increment_wrap<B>(s, iters); });
    guarded(s, [&] { prop_div_by_zero<B>(s, iters); });
    guarded(s, [&] { prop_spaceship_symmetry<B>(s, iters); });
    guarded(s, [&] { prop_compound_div_mod_zero<B>(s, iters); });
    guarded(s, [&] { prop_compound_num_overshoot<B>(s, iters); });
    guarded(s, [&] { prop_compound_add_same_num<B>(s, iters); });
    guarded(s, [&] { prop_non_notch_assign<B>(s, iters); });
    guarded(s, [&] { prop_subnormal_construct<B>(s, iters); });
    guarded(s, [&] { prop_raw_rational_arith<B>(s, iters); });
    guarded(s, [&] { prop_casts<B>(s, iters); });
    guarded(s, [&] { prop_casts_fixed<B>(s, iters); });
    guarded(s, [&] { prop_predicates<B>(s, iters); });
    guarded(s, [&] { prop_range<B>(s, iters); });
}

//---------------------------------------------------------------------------
// Tier agreement. The math engine gives the same correctly rounded slot
// whichever path computes it — the double kernels, a table, or the integer
// path. The property: on random inputs, the public function and the integer
// cores run through the driver agree raw for raw.
//---------------------------------------------------------------------------
void prop_math_tiers(fuzz_state& s, long iters) {
    namespace engine              = q::math::detail::engine;
    using A                       = id<"[-8..8] 1/16384 round_half_away">;          // angle / general
    using P                       = id<"[0..4] 1/16384 round_half_away">;           // sqrt domain
    using O                       = id<"[-8..8] 1/1048576 round_half_away">;
    s.current_grid                = "cmath";
    s.current_prop                = "math_tiers";
    constexpr std::size_t E       = engine::input_limbs<A>;
    constexpr int         Mag     = engine::in_mag<A>;
    auto                  integer = [](auto core) { return engine::evaluate<O, engine::start_bits<O>>(core).raw(); };

    for (long i = 0; i < iters; ++i) {
        s.iter       = i;
        const A    a = A::from_raw(random_in_range_raw<A>(s.rng), unsafe);
        const auto x = engine::exact_input(a);
        FUZZ_REQUIRE(s, math::sin<O>(a).raw() == integer(engine::trig_core<E, Mag, engine::trig::sin, 1>{x}));
        FUZZ_REQUIRE(s, math::cos<O>(a).raw() == integer(engine::trig_core<E, Mag, engine::trig::cos, 1>{x}));
        FUZZ_REQUIRE(s, math::tanh<O>(a).raw() == integer(engine::hyp_core<E, Mag, engine::hyp::tanh, 1>{x}));
        FUZZ_REQUIRE(s, math::atan<O>(a).raw() == integer(engine::atan_core<E>{x}));

        const P p = P::from_raw(random_in_range_raw<P>(s.rng), unsafe);
        FUZZ_REQUIRE(
            s, math::sqrt<O>(p).raw() == integer(engine::sqrt_core<engine::input_limbs<P>>{engine::exact_input(p)}));
    }
}

//---------------------------------------------------------------------------
// main
//---------------------------------------------------------------------------
int main(int argc, char** argv) {
    fuzz_state s;
    long       iters = 10000;
    if (argc > 1)
        s.seed = std::stoull(argv[1]);
    else
        s.seed = std::random_device{}();
    if (argc > 2)
        iters = std::stol(argv[2]);
    // A scheduled CI run explores: a random seed (printed below) and more
    // iterations than the fixed-seed test of a PR.
    if (const char* event = std::getenv("GITHUB_EVENT_NAME"); event && std::string_view{event} == "schedule") {
        s.seed = std::random_device{}();
        iters  = std::max(iters, 20000L);
    }
    s.rng.seed(s.seed);

    std::cout << "libq.fuzz: seed=" << s.seed << " iters=" << iters << "\n";

    run_props<id<"[0..100]">>(s, iters, "u100");
    run_props<id<"[-100..100]">>(s, iters, "s100");
    run_props<id<"[0..254]">>(s, iters, "u254");
    run_props<id<"[0..255]">>(s, iters, "u255");
    run_props<id<"[0..65535]">>(s, iters, "u16k");
    run_props<id<"[-32768..32767]">>(s, iters, "s16");
    run_props<id<"[0..1'000'000]">>(s, iters, "u1M");
    run_props<id<"[1..100]">>(s, iters, "u100off");
    run_props<id<"[-3..7]">>(s, iters, "small_signed");
    run_props<id<"[0..50] 0.5">>(s, iters, "u50half");
    run_props<id<"[-50..50] 0.5">>(s, iters, "s50half");
    run_props<id<key{grid{{0, 255}, 1.0 / 256}}>>(s, iters, "Q8.8");
    run_props<id<"[-1..1] 1/16384">>(s, iters, "Q1.14");
    run_props<id<"[0..65535] 1/65536">>(s, iters, "Q16.16");
    run_props<id<"[0..1'000'000] 1/100">>(s, iters, "money");
    // Extended catalogue: extreme/asymmetric/tiny shapes through every property.
    run_props<id<"[0..1'000'000'000]">>(s, iters, "u1G");
    run_props<id<"[-1'000'000'000..1'000'000'000]">>(s, iters, "s1G");
    run_props<id<"[-7..11] 0.25">>(s, iters, "asym_q");
    // Fully-negative ranges: every notch is exercised with both round candidates
    // < 0, the strongest test of toward-zero / half-away-from-zero rounding.
    run_props<id<"[-100..-10]">>(s, iters, "neg_int");
    run_props<id<"[-20..-5] 0.25">>(s, iters, "neg_q");
    run_props<id<"[-13..5] 1/8">>(s, iters, "asym_q8");
    run_props<id<"[-50..-10] 0.5">>(s, iters, "neg_half");
    run_props<id<"[0..3]">>(s, iters, "tiny");
    run_props<id<"[-1..1]">>(s, iters, "unit_signed");
    run_props<id<"[0..4] 1/65536">>(s, iters, "Q_sqrt");
    // Raw-rational grid (notch=0): exercises the rational-storage branches in
    // addition / multiplication / assignment. Default `checked` policy goes
    // through the overflow-checked rational arithmetic; the `none` variant
    // exercises rational::add_unchecked / mul_unchecked.
    run_props<id<"[-1000..1000] <1000>">>(s, iters, "raw_rat");
    run_props<id<"[-1000..1000] <1000>">>(s, iters, "raw_rat_unck");
    // Unanchored lattices (Lower off the notch's multiples): offset storage
    // whose values are not whole notches.
    run_props<id<"[0.5..100.5] 1">>(s, iters, "half_off");
    run_props<id<"[-20.25..20.25] 0.5">>(s, iters, "quarter_off");
    run_props<id<"[-7.1..2.9] 0.2">>(s, iters, "tenth_off");
    run_props<id<"[-50.5..-10.5] 1">>(s, iters, "neg_off");
    run_props<id<"[0.5..255.5] 1">>(s, iters, "byte_off");

    // Standalone (non-grid) properties.
    guarded(s, [&] { prop_interval_eq(s); });
    guarded(s, [&] { prop_expected_throws(s); });

    // Standalone cmath properties (dedicated domain grids).
    guarded(s, [&] { prop_cmath_exact(s, iters); });
    guarded(s, [&] { prop_sqrt(s, iters); });
    guarded(s, [&] { prop_sin_cos(s, iters); });
    guarded(s, [&] { prop_tan(s, iters); });
    guarded(s, [&] { prop_exp_log(s, iters); });
    guarded(s, [&] { prop_atan2(s, iters); });
    guarded(s, [&] { prop_extended_math(s, iters); });
    guarded(s, [&] { prop_wrap_fractional(s, iters); });
    guarded(s, [&] { prop_math_tiers(s, iters); });

    // Cross-grid arithmetic: mix grids of different lower/upper but same notch.
    guarded(s, [&] { prop_cross_add<id<"[0..100]">, id<"[-100..100]">>(s, iters, "u100+s100"); });
    guarded(s, [&] { prop_cross_add<id<"[0..100]">, id<"[0..1000]">>(s, iters, "u100+u1k"); });
    guarded(s, [&] { prop_cross_add<id<"[-50..50]">, id<"[0..100]">>(s, iters, "s50+u100"); });
    guarded(s, [&] { prop_cross_add<id<"[0..50] 0.5">, id<"[-50..50] 0.5">>(s, iters, "u50half+s50half"); });
    guarded(s, [&] { prop_cross_add<id<"[0.5..100.5] 1">, id<"[-100..100]">>(s, iters, "half_off+s100"); });
    guarded(s, [&] {
        prop_cross_add<id<"[0.5..100.5] 1">, id<"[-20.25..20.25] 0.5">>(
            s, iters, "half_off+quarter_off");
    });

    std::cout << "passed=" << s.passed << " failed=" << s.failed << "\n";
    return (s.failed > 0) ? 1 : 0;
}
