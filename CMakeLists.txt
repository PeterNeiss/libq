# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

cmake_minimum_required(VERSION 3.30...4.4)

project(
    libq
    DESCRIPTION
        "Numbers that cannot go out of range: the range and step size live in the type"
    LANGUAGES CXX
    VERSION 0.16.0
)

# The library requires C++26 with static reflection (-freflection): GCC 16, or the
# Clang of https://github.com/PeterNeiss/clang-p2996 with its libc++. Grid numbers
# of any size are interned with std::define_static_array.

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

# Tests too slow for every run, which the weekly CI run turns on: the math
# sweeps over every pair of a function and a grid family (math_instrument,
# geoalg_wide: two minutes to compile), and find_grids, which needs an
# unoptimized build (it reads the examples' math instantiations). (The
# exhaustive sweeps that are slow only unoptimized run in every release build
# instead, see tests/support.hpp.)
option(
    LIBQ_SLOW_TESTS
    "Run the slow tests (the full math sweeps; find_grids in a debug build). Default: OFF. Values: { ON, OFF }."
    OFF
)

# One third of the tests and examples, about equal in compile time, so that CI
# builds them in parallel jobs:
#   math      the math and geometric-algebra tests, accuracy and certify
#   tests     every other test in tests/
#   programs  the examples and the programs of the papers (and, as its own
#             target, all_verify_interface_header_sets)
set(LIBQ_PART
    all
    CACHE STRING
    "The part of the tests and examples to build. Default: all. Values: { all, math, tests, programs }."
)
set_property(CACHE LIBQ_PART PROPERTY STRINGS all math tests programs)
if(NOT LIBQ_PART MATCHES "^(all|math|tests|programs)$")
    message(FATAL_ERROR "LIBQ_PART is all, math, tests or programs, not '${LIBQ_PART}'")
endif()

# The property fuzzer (tests/fuzz.test.cpp), and random inputs against MPFR and
# GMP where they are installed (tests/mpfr.test.cpp): minutes to compile in each
# build, so the weekly CI run builds them (and runs them, in an optimized build,
# with a random seed); every other build leaves them out.
option(
    LIBQ_FUZZ
    "Build and run the property fuzzer and the comparison with MPFR. Default: OFF. Values: { ON, OFF }."
    OFF
)

# The Lean proofs of the math engine (proofs/): they need elan and a download
# of 2.5 GB, so they are opt-in.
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
        "libq needs C++26 static reflection (-freflection): build with g++-16, or with the Clang of https://github.com/PeterNeiss/clang-p2996"
    )
endif()
set(LIBQ_CXX_OPTIONS -freflection)
if(LIBQ_FMA AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|AMD64|amd64)$")
    list(APPEND LIBQ_CXX_OPTIONS -mfma)
endif()
# Clang's limits of constant evaluation are lower than GCC's.
set(LIBQ_CLANG_OPTIONS
    -fconstexpr-steps=2000000000
    -fconstexpr-depth=2000
    -fbracket-depth=2000
)
# For C++ only: a target may have C files too.
target_compile_options(
    libq
    INTERFACE
        "$<$<COMPILE_LANGUAGE:CXX>:${LIBQ_CXX_OPTIONS}>"
        "$<$<AND:$<COMPILE_LANGUAGE:CXX>,$<CXX_COMPILER_ID:Clang>>:${LIBQ_CLANG_OPTIONS}>"
)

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
    # The gdb printers (docs/advanced/diagnostics.md): `source` them in gdb.
    install(
        FILES tools/gdb/libq_printers.py
        DESTINATION ${CMAKE_INSTALL_DATADIR}/libq/gdb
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
            # A unit constant that only the text of an id names ("[0..20] [mA]").
            $<$<CXX_COMPILER_ID:Clang>:-Wno-unused-const-variable>
            $<$<BOOL:${LIBQ_WARNINGS_AS_ERRORS}>:-Werror>
    )
endif()

if(LIBQ_BUILD_TESTS)
    enable_testing()
    if(NOT LIBQ_PART STREQUAL "programs")
        add_subdirectory(tests)
    endif()
    if(LIBQ_PART MATCHES "^(all|programs)$")
        add_subdirectory(docs/proposal)
        add_subdirectory(docs/int-considered-harmful)
    endif()
endif()

if(LIBQ_BUILD_EXAMPLES AND LIBQ_PART MATCHES "^(all|programs)$")
    if(NOT LIBQ_BUILD_TESTS)
        enable_testing()
    endif()
    add_subdirectory(examples)
endif()
