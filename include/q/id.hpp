// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The number: include this for the full `q::id` API.
// The core type comes first, then what needs it complete: comparisons, casts, arithmetic, num_range, cursor,
// std::numeric_limits and std::hash.
#ifndef LIBQ_ID_HPP
#define LIBQ_ID_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/core.hpp>
#include <q/id/compare.hpp>
#include <q/id/casts.hpp>
#include <q/id/arithmetic.hpp>
#include <q/id/range.hpp>
#include <q/id/cursor.hpp>
#include <q/id/numeric_limits.hpp>

#undef LIBQ_WHY_rational

#endif // LIBQ_ID_HPP
