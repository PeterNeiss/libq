# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# The certify tool's own checks: the result hash recomputed with Python's
# hashlib, and find_grids.py run over the examples (whose unoptimized objects
# keep every math instantiation as a symbol). Every pair the examples use
# needs a row in docs/certified.md, and those up to 2^20 inputs are
# recomputed against its hashes.
find_package(Python3 COMPONENTS Interpreter)
if(NOT Python3_Interpreter_FOUND OR CMAKE_CROSSCOMPILING)
    return()
endif()

add_test(
    NAME libq.tests.certify_hash
    COMMAND
        ${Python3_EXECUTABLE} -I ${CMAKE_CURRENT_SOURCE_DIR}/check_hash.py --
        $<TARGET_FILE:libq.certify> --no-progress --pair atanh --dump
)
set_tests_properties(libq.tests.certify_hash PROPERTIES LABELS "certify")

# Only where the examples are built unoptimized, and slow (about 20 s):
# with LIBQ_SLOW_TESTS (the weekly CI run).
string(TOUPPER "${CMAKE_BUILD_TYPE}" build_type)
if(
    LIBQ_SLOW_TESTS
    AND LIBQ_BUILD_EXAMPLES
    AND LIBQ_PART STREQUAL "all"
    AND CMAKE_NM
    AND (build_type STREQUAL "" OR build_type STREQUAL "DEBUG")
)
    add_test(
        NAME libq.tests.find_grids
        COMMAND
            ${Python3_EXECUTABLE} -I ${CMAKE_CURRENT_SOURCE_DIR}/find_grids.py
            ${PROJECT_BINARY_DIR}/examples --nm ${CMAKE_NM} --min-pairs 10
            --emit ${CMAKE_CURRENT_BINARY_DIR}/example_pairs.cpp --run --cxx
            ${CMAKE_CXX_COMPILER} --cxxflags "${CMAKE_CXX_FLAGS}" -I
            ${PROJECT_SOURCE_DIR}/include -- --no-progress --max-slots 1048576
            --check ${PROJECT_SOURCE_DIR}/docs/certified.md --require-all
    )
    set_tests_properties(
        libq.tests.find_grids
        PROPERTIES LABELS "certify" TIMEOUT 600
    )
endif()
