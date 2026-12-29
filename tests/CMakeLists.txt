# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# GoogleTest: an installed one if find_package finds it, else this pinned commit.
include(FetchContent)
set(INSTALL_GTEST OFF)
FetchContent_Declare(
    googletest
    GIT_REPOSITORY https://github.com/google/googletest.git
    GIT_TAG 52eb8108c5bdec04579160ae17225d66034bd723
    SYSTEM
    FIND_PACKAGE_ARGS NAMES GTest
)
FetchContent_MakeAvailable(googletest)
include(GoogleTest)

#---------------------------------------------------------------------------
# Unit tests: one executable per <name>.test.cpp
#---------------------------------------------------------------------------
file(GLOB LIBQ_TEST_SOURCES CONFIGURE_DEPENDS *.test.cpp)
# The tools and smoke builds below are *.test.cpp too,
# but not GTest executables.
list(
    FILTER LIBQ_TEST_SOURCES
    EXCLUDE
    REGEX
        "/(accuracy|bench|certify|fuzz|mpfr|perf_codegen|perf_workload|(freestanding|nofp)_smoke|fwd_only)\\.test\\.cpp$"
)
# LIBQ_PART: these are "math" (with accuracy and certify below), dynid is in "programs" (the shortest part), every
# other test is "tests", so a new test file runs in CI without being named here.
set(LIBQ_MATH_TESTS
    "/(geoalg|geoalg_exp|geoalg_exp_center|geoalg_log_center|geoalg_wide|math|math_engine|math_instrument)\\.test\\.cpp$"
)
if(LIBQ_PART STREQUAL "math")
    list(FILTER LIBQ_TEST_SOURCES INCLUDE REGEX "${LIBQ_MATH_TESTS}")
elseif(LIBQ_PART STREQUAL "tests")
    list(FILTER LIBQ_TEST_SOURCES EXCLUDE REGEX "${LIBQ_MATH_TESTS}")
    list(FILTER LIBQ_TEST_SOURCES EXCLUDE REGEX "/dynid\\.test\\.cpp$")
elseif(LIBQ_PART STREQUAL "programs")
    list(FILTER LIBQ_TEST_SOURCES INCLUDE REGEX "/dynid\\.test\\.cpp$")
endif()

# These take 3 to 4.2 GB each to compile with the sanitizers, units and fast_paths_quotients 4.8. Four at a time pass the
# 16 GB of a CI machine, so Ninja compiles fewer: one per 5 GB of the math tests, one per 8 GB of the others.
set(LIBQ_HEAVY_TESTS "^(fast_paths_quotients|geoalg|geoalg_exp|geoalg_log_center|geoalg_wide|math|math_engine|math_instrument|units)$")
cmake_host_system_information(RESULT host_memory QUERY TOTAL_PHYSICAL_MEMORY)
if(LIBQ_PART STREQUAL "math")
    math(EXPR heavy_jobs "${host_memory} / 5000")
else()
    math(EXPR heavy_jobs "${host_memory} / 8000")
endif()
if(heavy_jobs LESS 1)
    set(heavy_jobs 1)
endif()
set_property(GLOBAL APPEND PROPERTY JOB_POOLS libq_heavy=${heavy_jobs})

foreach(test_src ${LIBQ_TEST_SOURCES})
    get_filename_component(test_name ${test_src} NAME)
    string(REGEX REPLACE "\\.test\\.cpp$" "" test_name "${test_name}")
    set(test_target libq.tests.${test_name})
    add_executable(${test_target})
    target_sources(${test_target} PRIVATE ${test_src})
    target_link_libraries(
        ${test_target}
        PRIVATE libq::libq libq.warnings GTest::gtest_main
    )
    target_compile_definitions(
        ${test_target}
        PRIVATE $<$<BOOL:${LIBQ_SLOW_TESTS}>:LIBQ_SLOW_TESTS>
    )
    if(test_name MATCHES "${LIBQ_HEAVY_TESTS}")
        set_target_properties(
            ${test_target}
            PROPERTIES JOB_POOL_COMPILE libq_heavy
        )
    endif()
    # DISCOVERY_MODE PRE_TEST: enumerate tests at `ctest` time, not at build
    # time, so cross builds (where the host can't run the target binary)
    # discover through the configured emulator.
    gtest_discover_tests(
        ${test_target}
        DISCOVERY_MODE PRE_TEST
        DISCOVERY_TIMEOUT 60
    )
endforeach()

if(TARGET libq.tests.reference)
    target_compile_definitions(
        libq.tests.reference
        PRIVATE LIBQ_REFERENCE_MD="${PROJECT_SOURCE_DIR}/docs/reference.md"
    )
endif()

if(LIBQ_PART MATCHES "^(all|programs)$")
    # dynid against ids of many types. Those are half a minute's compilation in each of nine parts, so their objects serve the
    # test in every LIBQ_DYNID_TYPE_BITS, and are not optimized.
    foreach(part RANGE 8)
        add_library(libq.tests.dynid_reference.${part} OBJECT dynid_reference.cpp)
        target_compile_definitions(
            libq.tests.dynid_reference.${part}
            PRIVATE DYNID_PART=${part}
        )
        target_compile_options(
            libq.tests.dynid_reference.${part}
            PRIVATE -O0
        )
        target_link_libraries(
            libq.tests.dynid_reference.${part}
            PRIVATE libq::libq libq.warnings
        )
    endforeach()
    foreach(bits 4 10 20)
        if(bits EQUAL 10) # the default: the test that the loop above made
            set(test_target libq.tests.dynid)
        else()
            set(test_target libq.tests.dynid_${bits})
            add_executable(${test_target} dynid.test.cpp)
            target_link_libraries(
                ${test_target}
                PRIVATE libq::libq libq.warnings GTest::gtest_main
            )
            target_compile_definitions(
                ${test_target}
                PRIVATE LIBQ_DYNID_TYPE_BITS=${bits}
            )
            gtest_discover_tests(
                ${test_target}
                TEST_PREFIX "${bits}_bits."
                DISCOVERY_MODE PRE_TEST
                DISCOVERY_TIMEOUT 60
            )
        endif()
        target_sources(${test_target} PRIVATE dynid_other_bits.cpp)
        foreach(part RANGE 8)
            target_sources(
                ${test_target}
                PRIVATE $<TARGET_OBJECTS:libq.tests.dynid_reference.${part}>
            )
        endforeach()
    endforeach()
endif()
if(LIBQ_PART STREQUAL "programs")
    return()
endif()

if(NOT LIBQ_PART STREQUAL "tests")
    # The math accuracy sweep: every result within half a notch.
    add_executable(libq.accuracy accuracy.test.cpp)
    target_link_libraries(
        libq.accuracy
        PRIVATE libq::libq libq.warnings GTest::gtest # (support.hpp's checks)
    )
    add_test(NAME libq.tests.accuracy COMMAND libq.accuracy --check)
    set_tests_properties(libq.tests.accuracy PROPERTIES LABELS "accuracy")

    # The math certification by exhaustion (certify/): every input of each pair,
    # a run-time call against the integer path, no guess allowed, and every
    # result hash equal to the committed docs/certified.md. An optimized build
    # runs the pairs up to 2^20 inputs (seconds, under sanitizers too), with
    # LIBQ_CERTIFY_FULL every pair up to 2^32 (minutes); a debug build
    # the small ones.
    add_executable(libq.certify certify.test.cpp)
    target_link_libraries(libq.certify PRIVATE libq::libq libq.warnings)
    # The cap is passed in every build; an unoptimized one lowers it to 4096.
    if(LIBQ_CERTIFY_FULL)
        set(certify_cap --max-slots 4294967296)
    else()
        set(certify_cap --max-slots 1048576)
    endif()
    add_test(
        NAME libq.tests.certify
        COMMAND
            libq.certify --no-progress ${certify_cap} --check
            ${PROJECT_SOURCE_DIR}/docs/certified.md --require-all
    )
    set_tests_properties(
        libq.tests.certify
        PROPERTIES LABELS "certify" TIMEOUT 3600
    )
    add_custom_target(
        libq.certify_report
        COMMAND
            libq.certify --no-progress --markdown
            ${PROJECT_SOURCE_DIR}/docs/certified.md
        COMMENT "Regenerating docs/certified.md"
    )
    add_subdirectory(certify)

    # The Lean proofs (proofs/README.md).
    if(LIBQ_PROOFS)
        add_test(
            NAME libq.tests.proofs
            COMMAND ${PROJECT_SOURCE_DIR}/proofs/check.sh
        )
        set_tests_properties(
            libq.tests.proofs
            PROPERTIES LABELS "proofs" TIMEOUT 3600
        )
    endif()
endif()
if(LIBQ_PART STREQUAL "math")
    return()
endif()

if(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    # `template for` has a flag of its own.
    target_compile_options(libq.tests.units_parity PRIVATE -fexpansion-statements)
endif()

# units_text has a second translation unit that sees fewer units (each call site's set is its own).
target_sources(libq.tests.units_text PRIVATE units_text_other.cpp)

# Compile-fail diagnostics suite — regression-tests that ill-formed uses stay
# ill-formed and keep their intended messages (see fail/CMakeLists.txt).
add_subdirectory(fail)

# The differential oracle against Python Fraction (differential/check.py).
add_subdirectory(differential)

# The gdb printers against to_string (gdb/check.py).
add_subdirectory(gdb)

# The property fuzzer, as a test with LIBQ_FUZZ: a fixed seed and few
# iterations (a scheduled CI run takes a random seed and more, see
# fuzz.test.cpp). It runs in an optimized build only: its exact oracles take
# minutes under a debug build's sanitizers.
if(LIBQ_FUZZ)
    add_executable(libq.fuzz fuzz.test.cpp)
    target_link_libraries(
        libq.fuzz
        PRIVATE libq::libq libq.warnings GTest::gtest # (support.hpp's checks)
    )
    if(CMAKE_BUILD_TYPE MATCHES "^(Release|RelWithDebInfo|MinSizeRel)$")
        add_test(NAME libq.tests.fuzz COMMAND libq.fuzz 1 300)
        set_tests_properties(libq.tests.fuzz PROPERTIES LABELS "fuzz")
    endif()

    # Random inputs against MPFR and GMP, where they are installed: five
    # programs from one file, half a minute each to compile.
    find_path(MPFR_INCLUDE_DIR mpfr.h)
    find_library(MPFR_LIBRARY mpfr)
    find_library(GMP_LIBRARY gmp)
    if(MPFR_INCLUDE_DIR AND MPFR_LIBRARY AND GMP_LIBRARY)
        foreach(part RANGE 1 5)
            add_executable(libq.mpfr.${part} mpfr.test.cpp)
            target_compile_definitions(
                libq.mpfr.${part}
                PRIVATE LIBQ_MPFR_PART=${part}
            )
            # (Each part leaves the others' functions unused.)
            target_compile_options(libq.mpfr.${part} PRIVATE -Wno-unused)
            target_include_directories(
                libq.mpfr.${part}
                SYSTEM
                PRIVATE ${MPFR_INCLUDE_DIR}
            )
            target_link_libraries(
                libq.mpfr.${part}
                PRIVATE
                    libq::libq
                    libq.warnings
                    ${MPFR_LIBRARY}
                    ${GMP_LIBRARY}
            )
            if(CMAKE_BUILD_TYPE MATCHES "^(Release|RelWithDebInfo|MinSizeRel)$")
                add_test(
                    NAME libq.tests.mpfr.${part}
                    COMMAND libq.mpfr.${part} 1 2000
                )
                set_tests_properties(
                    libq.tests.mpfr.${part}
                    PROPERTIES LABELS "fuzz"
                )
            endif()
        endforeach()
    else()
        message(STATUS "MPFR not found: no comparison with it")
    endif()
endif()

#---------------------------------------------------------------------------
# Header smoke tests
#---------------------------------------------------------------------------
# The library is C++26 with reflection only: no pre-C++26 or other-compiler
# code, and no old name, comes back (a merge from an old branch brings it).
add_test(
    NAME libq.tests.no_compat_code
    COMMAND
        ${CMAKE_COMMAND} -D LIBQ_ROOT=${PROJECT_SOURCE_DIR} -P
        ${CMAKE_CURRENT_SOURCE_DIR}/no_compat_code.cmake
)
set_tests_properties(libq.tests.no_compat_code PROPERTIES LABELS "tooling")

# Every header is installed (header_set.cmake).
add_test(
    NAME libq.tests.header_set
    COMMAND
        ${CMAKE_COMMAND} -D LIBQ_ROOT=${PROJECT_SOURCE_DIR} -P
        ${CMAKE_CURRENT_SOURCE_DIR}/header_set.cmake
)
set_tests_properties(libq.tests.header_set PROPERTIES LABELS "tooling")

# No header includes a layer above its own: numbers know nothing of units (layers.cmake).
add_test(
    NAME libq.tests.layers
    COMMAND
        ${CMAKE_COMMAND} -D LIBQ_ROOT=${PROJECT_SOURCE_DIR} -P
        ${CMAKE_CURRENT_SOURCE_DIR}/layers.cmake
)
set_tests_properties(libq.tests.layers PROPERTIES LABELS "tooling")

# Freestanding-leaning smoke: every public header but the text ones, with
# exceptions off, installing an error handler of its own (set_error_handler) in place of the
# default. Proves the library compiles with neither <string> nor the C++
# exception ABI on its own surface.
add_executable(libq.tests.freestanding_smoke freestanding_smoke.test.cpp)
target_link_libraries(
    libq.tests.freestanding_smoke
    PRIVATE libq::libq libq.warnings
)
target_compile_options(libq.tests.freestanding_smoke PRIVATE -fno-exceptions)
add_test(
    NAME libq.tests.freestanding_smoke
    COMMAND libq.tests.freestanding_smoke
)

# FP-free smoke: every public header but the text ones and random.hpp, with
# LIBQ_MATH_NO_FP and a poison <cmath> shim placed FIRST on the include path,
# so the build hard-errors if any <cmath> is pulled in. Proves the headers
# honor the FP-free guard (the math engine runs on its integer path). The proof
# relies on -I ordering for angle-bracket includes. Compile-only (an object
# library).
# (libc++'s <format> includes <cmath> itself.)
if(CMAKE_CXX_COMPILER_ID STREQUAL "GNU")
    add_library(libq.tests.nofp_smoke OBJECT nofp_smoke.test.cpp)
    # The poison dir must precede include/ AND the system dirs. BEFORE keeps it
    # ahead of the library's include directory; angle-bracket search already places
    # -I dirs ahead of the system headers, so <cmath> resolves to the poison shim.
    target_include_directories(
        libq.tests.nofp_smoke
        BEFORE
        PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/nofp_poison"
    )
    target_link_libraries(
        libq.tests.nofp_smoke
        PRIVATE libq::libq libq.warnings
    )
    target_compile_definitions(libq.tests.nofp_smoke PRIVATE LIBQ_MATH_NO_FP)
endif()

# <q/fwd.hpp> alone names the types: compile-only, and an #error if it
# pulled in a definition header.
add_library(libq.tests.fwd_only OBJECT fwd_only.test.cpp)
target_link_libraries(
    libq.tests.fwd_only
    PRIVATE libq::libq libq.warnings
)

#---------------------------------------------------------------------------
# Codegen guard (label "perf") — compiles the arithmetic fast paths at -O2 and
# asserts via objdump that the scalar path stays call-free and the loop
# vectorizes. Pure disassembly inspection (x86-64 mnemonics), so it is x86-64
# only; it compiles independently of the build type, so coverage /
# sanitizer flags don't perturb it.
#---------------------------------------------------------------------------
if(
    UNIX
    AND CMAKE_CXX_COMPILER_ID STREQUAL "GNU"
    AND CMAKE_SYSTEM_PROCESSOR MATCHES "x86_64|amd64|AMD64"
    AND CMAKE_SIZEOF_VOID_P EQUAL 8 # (-m32 code calls a PC thunk)
)
    add_test(
        NAME libq.tests.codegen_guard
        COMMAND
            ${CMAKE_CURRENT_SOURCE_DIR}/check_codegen.sh ${CMAKE_CXX_COMPILER}
            ${CMAKE_CURRENT_SOURCE_DIR}/perf_codegen.test.cpp
            ${PROJECT_SOURCE_DIR}/include 26 "${CMAKE_CXX_FLAGS}"
    )
    set_tests_properties(libq.tests.codegen_guard PROPERTIES LABELS "perf")
endif()

#---------------------------------------------------------------------------
# Tooling (opt-in): benchmarks, the docs reports, the perf workload
#---------------------------------------------------------------------------
if(LIBQ_BUILD_TOOLS)
    add_executable(libq.bench bench.test.cpp)
    target_link_libraries(
        libq.bench
        PRIVATE libq::libq libq.warnings
    )
    # Unaligned, a loop of a few instructions takes up to three times as long, by its place in the program.
    target_compile_options(
        libq.bench
        PRIVATE -falign-functions=64 -falign-loops=64
    )

    # Regenerates the committed performance tables: every group
    # prints native first, so the relative column is the num-vs-native ratio.
    # One run pinned to one core with taskset, as the report's header says.
    set(LIBQ_BENCH_CPU
        3
        CACHE STRING
        "The core the performance report runs on (taskset -c)"
    )
    find_program(LIBQ_TASKSET taskset REQUIRED)
    add_custom_target(
        libq.perf_report
        COMMAND
            ${LIBQ_TASKSET} -c ${LIBQ_BENCH_CPU}
            $<TARGET_FILE:libq.bench>
            ${PROJECT_SOURCE_DIR}/docs/performance.md
        COMMENT "Regenerating docs/performance.md"
    )

    # Accuracy characterization: the sweep (built above) as a markdown table.
    if(TARGET libq.accuracy)
        add_custom_target(
            libq.accuracy_report
            COMMAND libq.accuracy ${PROJECT_SOURCE_DIR}/docs/accuracy.md
            COMMENT "Regenerating docs/accuracy.md"
        )
    endif()

    # Cachegrind instruction-count workload, driven by check_perf.py.
    add_executable(libq.perf_workload perf_workload.test.cpp)
    target_link_libraries(
        libq.perf_workload
        PRIVATE libq::libq libq.warnings
    )

    # The developer tools still work against the headers (tools_check.cmake).
    find_package(Python3 COMPONENTS Interpreter)
    if(Python3_Interpreter_FOUND AND CMAKE_CXX_COMPILER_ID STREQUAL "GNU")
        add_test(
            NAME libq.tests.tools_check
            COMMAND
                ${CMAKE_COMMAND} -D LIBQ_ROOT=${PROJECT_SOURCE_DIR} -D
                CXX=${CMAKE_CXX_COMPILER} -D PYTHON=${Python3_EXECUTABLE} -D
                OUT=${CMAKE_CURRENT_BINARY_DIR}/tools_check -P
                ${CMAKE_CURRENT_SOURCE_DIR}/tools_check.cmake
        )
        set_tests_properties(
            libq.tests.tools_check
            PROPERTIES LABELS "tooling" TIMEOUT 900
        )
    endif()
endif()
