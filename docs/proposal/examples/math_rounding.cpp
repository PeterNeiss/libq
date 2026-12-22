// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: the output's rounding mode picks the point; exact values are exact;
// compile time and run time agree.
#include <q/math.hpp>

using namespace q;

int main() {
    // [listing]
    using x_t  = id<"[1..16] 1/64 round_half_away">;
    using down = id<"[0..16] 1/1024 round_floor">;
    using up   = id<"[0..16] 1/1024 round_ceil">;

    auto lo = math::sqrt<down>(x_t{2});         // 1.4140625    = 1448/1024 ≤ √2
    auto hi = math::sqrt<up>(x_t{2});           // 1.4150390625 = 1449/1024 ≥ √2
    static_assert(math::sqrt<down>(x_t{2.25}) == math::sqrt<up>(x_t{2.25})); // 1.5 exactly
    static_assert(math::log2<down>(x_t{8}) == 3 && math::log2<up>(x_t{8}) == 3);

    using plain = id<"[1..16] 1/64">;                   // no rounding in the type
    auto e = math::exp(plain{1.5}, round_floor);        // the mode named on the call
    constexpr auto at_compile_time = math::exp(x_t{1.5});
    auto           at_run_time     = math::exp(x_t{1.5});
    // at_compile_time == at_run_time, on every platform, with or without an FPU
    // [/listing]
    if (lo != 1.4140625_q || hi != 1.4150390625_q || at_compile_time != at_run_time || e > at_run_time)
        return 1;
    return 0;
}
