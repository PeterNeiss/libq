# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

cmake_minimum_required(VERSION 3.30...4.4)

project(
    libq
    DESCRIPTION
        "Numbers that cannot go out of range: the range and step size live in the type"
    LANGUAGES CXX
    VERSION 0.12.0
)

# The library requires C++26 with static reflection (GCC 16, -freflection):
# grid numbers of any size are interned with std::define_static_array.

option(
    LIBQ_WARNINGS_AS_ERRORS
    "Make warnings errors in the tests and examples (-Werror)."
    OFF
)
option(
    LIBQ_BUILD_TESTS
    "Enable building tests and test infrastructure. Default: ${PROJECT_IS_TOP_LEVEL}. Values: { ON, OFF }."
    ${PROJECT_IS_TOP_LEVEL}
)

option(
    LIBQ_BUILD_EXAMPLES
    "Enable building examples. Default: ${PROJECT_IS_TOP_LEVEL}. Values: { ON, OFF }."
    ${PROJECT_IS_TOP_LEVEL}
)

# Benchmarks, the docs reports (performance.md, accuracy.md) and the
# cachegrind perf workload: slow to compile and validating nothing an end user
# compiles, so they are opt-in. (The accuracy sweep always runs as a test, the
# fuzzer with LIBQ_FUZZ.)
option(
    LIBQ_BUILD_TOOLS
    "Enable building benchmarks, the docs reports and the perf workload. Default: OFF. Values: { ON, OFF }."
    OFF
)

# The certify test checks the pairs of docs/certified.md up to 2^20 inputs
# (seconds); LIBQ_CERTIFY_FULL=ON checks every pair up to 2^32 (the
# weekly CI run, minutes).
option(
    LIBQ_CERTIFY_FULL
    "Check every certified math pair, not only those up to 2^20 inputs. Default: OFF. Values: { ON, OFF }."
    OFF
)

# Tests too slow for every run, and unable to run in an optimized build:
# find_grids reads the math instantiations of the unoptimized examples. The
# weekly CI run turns them on. (The exhaustive sweeps that can run optimized
# do so in every release build instead, see tests/support.hpp.)
option(
    LIBQ_SLOW_TESTS
    "Run the slow debug-only tests (find_grids). Default: OFF. Values: { ON, OFF }."
    OFF
)

# The property fuzzer (tests/fuzz.test.cpp): a minute to compile in each
# build, so the weekly CI run builds it (and runs it, in an optimized build,
# with a random seed); every other build leaves it out.
option(
    LIBQ_FUZZ
    "Build and run the property fuzzer. Default: OFF. Values: { ON, OFF }."
    OFF
)

# The Lean proofs of the math engine (proofs/): they need elan and a download
# of 1.4 GB, so they are opt-in.
option(
    LIBQ_PROOFS
    "Check the Lean proofs (proofs/check.sh) as a test. Default: OFF. Values: { ON, OFF }."
    OFF
)

# LIBQ_MATH_NO_FP=ON builds with no hardware floating point: the math
# engine's double and dd tiers compile out (its integer path computes every
# result; results do not change).
# Auto-enabled on freestanding targets.
option(
    LIBQ_MATH_NO_FP
    "Build without hardware floating point. Default: OFF. Values: { ON, OFF }."
    OFF
)

# The double/float math engines evaluate their polynomials with std::fma, which
# is what makes them bit-reproducible across platforms. Baseline x86-64 has no
# FMA instruction, so without -mfma every std::fma is a software-emulated libm
# call (math::sin ~4x slower; the results are identical either way). ON adds
# -mfma to everything that links libq::libq on x86-64. The binary
# then needs AVX+FMA (-mfma implies AVX; Intel Haswell / AMD Piledriver, 2013+) and
# dies with SIGILL on older ones — turn this OFF to target those. AArch64 and
# other ISAs with FMA in their baseline need nothing.
option(
    LIBQ_FMA
    "Add -mfma on x86-64 so std::fma is one instruction, not a libm call. Default: ON. Values: { ON, OFF }."
    ON
)

option(
    LIBQ_INSTALL
    "Install the headers and the files find_package(libq) needs. Default: ${PROJECT_IS_TOP_LEVEL}. Values: { ON, OFF }."
    ${PROJECT_IS_TOP_LEVEL}
)

include(GNUInstallDirs)

add_library(libq INTERFACE)
add_library(libq::libq ALIAS libq)

target_sources(
    libq
    PUBLIC FILE_SET HEADERS BASE_DIRS "${CMAKE_CURRENT_SOURCE_DIR}/include"
)
set_target_properties(
    libq
    PROPERTIES VERIFY_INTERFACE_HEADER_SETS ${PROJECT_IS_TOP_LEVEL}
)
target_compile_features(libq INTERFACE cxx_std_26)

if(LIBQ_MATH_NO_FP)
    target_compile_definitions(libq INTERFACE LIBQ_MATH_NO_FP)
endif()
# Static reflection (std::define_static_array) interns grid numbers of any
# size. GCC 16 gates it behind -freflection, which it accepts only in C++26
# mode: probe the two together (a consumer may not set CMAKE_CXX_STANDARD).
include(CheckCXXCompilerFlag)
set(CMAKE_REQUIRED_FLAGS "-std=c++26")
check_cxx_compiler_flag(-freflection LIBQ_HAS_FREFLECTION)
unset(CMAKE_REQUIRED_FLAGS)
if(NOT LIBQ_HAS_FREFLECTION)
    message(
        FATAL_ERROR
        "libq needs C++26 static reflection: build with g++-16 (-freflection)"
    )
endif()
target_compile_options(libq INTERFACE -freflection)
if(LIBQ_FMA AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64|amd64)$")
    target_compile_options(libq INTERFACE -mfma)
endif()

# Error reporting carries no strings and nothing throws: a store the grids cannot
# prove names its channel (an expected, an error&, a hook) or does not compile; a
# precondition funnels through the handler set_error_handler installs (default
# prints and aborts / traps freestanding) with a static const-char* message — the core
# never drags <string>/<system_error> into a translation unit. General-purpose
# stringification (to_string / operator<< / std::formatter) lives in the opt-in
# <q/id/io.hpp>, which a freestanding consumer simply does not include.

add_subdirectory(include/q)

if(LIBQ_INSTALL)
    include(CMakePackageConfigHelpers)
    set(LIBQ_CONFIG_DIR ${CMAKE_INSTALL_LIBDIR}/cmake/libq)
    install(TARGETS libq EXPORT libq-targets FILE_SET HEADERS)
    install(
        EXPORT libq-targets
        NAMESPACE libq::
        DESTINATION ${LIBQ_CONFIG_DIR}
    )
    file(
        WRITE ${CMAKE_CURRENT_BINARY_DIR}/libq-config.cmake
        "include(\"\${CMAKE_CURRENT_LIST_DIR}/libq-targets.cmake\")\n"
    )
    write_basic_package_version_file(
        ${CMAKE_CURRENT_BINARY_DIR}/libq-config-version.cmake
        COMPATIBILITY SameMinorVersion
        ARCH_INDEPENDENT
    )
    install(
        FILES
            ${CMAKE_CURRENT_BINARY_DIR}/libq-config.cmake
            ${CMAKE_CURRENT_BINARY_DIR}/libq-config-version.cmake
        DESTINATION ${LIBQ_CONFIG_DIR}
    )
endif()

if(LIBQ_BUILD_TESTS OR LIBQ_BUILD_EXAMPLES)
    # Warning flags for this project's own tests and examples. Kept off the
    # public libq interface so consumers don't inherit them.
    add_library(libq.warnings INTERFACE)
    target_compile_options(
        libq.warnings
        INTERFACE
            -Wall
            -Wextra
            -Wnon-virtual-dtor
            -Wold-style-cast
            -Woverloaded-virtual
            -Wnull-dereference
            # GCC's -Wmaybe-uninitialized, which this also turns off, flags an
            # out-parameter that a function sets only when it returns true
            # (quick_slot's index in math/detail/adaptive.hpp) at -O2.
            -Wno-uninitialized
            -Wno-missing-field-initializers
            -Wformat=2
            $<$<BOOL:${LIBQ_WARNINGS_AS_ERRORS}>:-Werror>
    )
endif()

if(LIBQ_BUILD_TESTS)
    enable_testing()
    add_subdirectory(tests)
    add_subdirectory(docs/proposal)
    add_subdirectory(docs/int-considered-harmful)
endif()

if(LIBQ_BUILD_EXAMPLES)
    if(NOT LIBQ_BUILD_TESTS)
        enable_testing()
    endif()
    add_subdirectory(examples)
endif()
