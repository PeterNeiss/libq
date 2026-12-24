// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_CONFIG_HPP
#define LIBQ_ID_DETAIL_CONFIG_HPP

// The build options and platform macros in one place; the other headers test these, never a platform macro themselves.
//   build options  LIBQ_MATH_NO_FP, LIBQ_MATH_INSTRUMENT
//   features       LIBQ_HAS_EXCEPTIONS, LIBQ_HAS_INT128, LIBQ_HAS_FMA
// The library is C++26 with static reflection (-freflection), in the GNU dialect: GCC 16, or the Clang of
// https://github.com/PeterNeiss/clang-p2996 with its libc++.

#include <version>

#if !defined(__cpp_impl_reflection) || !__has_include(<meta>)
  #error \
    "libq needs C++26 static reflection: compile with g++-16 -std=c++26 -freflection (or see docs/advanced/clang.md)"
#endif

// LIBQ_MATH_NO_FP: no floating point in the math engine. Its integer path computes every result,
// and results do not change. On by itself on freestanding targets.
#if !defined(LIBQ_MATH_NO_FP)
  #if defined(__STDC_HOSTED__) && __STDC_HOSTED__ == 0
    #define LIBQ_MATH_NO_FP
  #endif
#endif

// LIBQ_MATH_INSTRUMENT: 1 adds math::driver (math/detail/adaptive.hpp), which counts the integer path's calls, its deep
// steps and its guesses, and can send every call to the integer path. The certify tool (tests/certify) uses it.
#if !defined(LIBQ_MATH_INSTRUMENT)
  #define LIBQ_MATH_INSTRUMENT 0
#endif

// No -ffast-math: exact and correctly rounded results rest on IEEE arithmetic as written.
// Fast-math assumes no NaN or infinity and reassociates, which can change results silently.
#if defined(__FAST_MATH__) || defined(__ASSOCIATIVE_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
  #error \
    "libq does not support -ffast-math, -fassociative-math or -ffinite-math-only: its results rely on IEEE floating point as written"
#endif

// No excess precision: the x87 unit computes in 80 bits and rounds when it spills,
// so the same source rounds differently by register pressure.
#if defined(__FLT_EVAL_METHOD__) && __FLT_EVAL_METHOD__ != 0
  #error \
    "libq needs floating point evaluated in its own type (FLT_EVAL_METHOD 0): on 32-bit x86 compile for SSE2 (-msse2 -mfpmath=sse)"
#endif

#if defined(__cpp_exceptions)
  #define LIBQ_HAS_EXCEPTIONS 1
#else
  #define LIBQ_HAS_EXCEPTIONS 0
#endif

// unsigned __int128 gives 64×64 → 128 products and divisions in one step;
// else (32-bit targets) a portable 32-bit split.
#if defined(__SIZEOF_INT128__)
  #define LIBQ_HAS_INT128 1
#else
  #define LIBQ_HAS_INT128 0
#endif

// A hardware fused multiply-add the compiler targets (math/detail/fp.hpp).
#if defined(__FMA__) || defined(__ARM_FEATURE_FMA)
  #define LIBQ_HAS_FMA 1
#else
  #define LIBQ_HAS_FMA 0
#endif

// A double that the optimizer neither reassociates nor contracts into another operation (math/detail/fp.hpp).
#if defined(__clang__)
  #define LIBQ_FP_BARRIER(x) __arithmetic_fence(x)
#else
  #define LIBQ_FP_BARRIER(x) __builtin_assoc_barrier(x)
#endif

#endif // LIBQ_ID_DETAIL_CONFIG_HPP
