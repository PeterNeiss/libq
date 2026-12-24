# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# The programs of "int considered harmful" (../int-considered-harmful.tex): every
# block the paper quotes comes from one of them, so they are built against the
# headers as they are. The b* and m* programs run as tests (label paper); the
# benchmarks (p*) and the hazards (h*, d*: undefined behaviour, a trap and a
# SIGFPE, on purpose) only compile; x01 and x02 must fail with the diagnostics
# the paper quotes.
file(GLOB paper_programs CONFIGURE_DEPENDS *.cpp)
foreach(src IN LISTS paper_programs)
    get_filename_component(name ${src} NAME_WE)
    set(target libq.paper.${name})
    if(name MATCHES "^x0")
        continue()
    elseif(name MATCHES "^(h|d)[0-9]|_before$")
        add_library(${target} OBJECT ${src}) # a compiler alone
    elseif(name STREQUAL "p01_codegen")
        add_library(${target} OBJECT ${src}) # compiled and disassembled, not run
        target_link_libraries(${target} PRIVATE libq::libq)
    else()
        add_executable(${target} ${src})
        target_link_libraries(${target} PRIVATE libq::libq)
        if(name MATCHES "^(b|m)")
            add_test(NAME ${target} COMMAND ${target})
            set_tests_properties(${target} PROPERTIES LABELS "paper")
        endif()
    endif()
endforeach()

# x01 and x02, compiled as tests/fail compiles its cases: the library's include
# directory, options and definitions, and the build's own flags.
string(TOUPPER "${CMAKE_BUILD_TYPE}" paper_build_type)
separate_arguments(
    paper_build_flags
    UNIX_COMMAND
    "${CMAKE_CXX_FLAGS} ${CMAKE_CXX_FLAGS_${paper_build_type}}"
)
if(CMAKE_CXX_EXTENSIONS)
    set(paper_std ${CMAKE_CXX26_EXTENSION_COMPILE_OPTION})
else()
    set(paper_std ${CMAKE_CXX26_STANDARD_COMPILE_OPTION})
endif()
get_target_property(paper_options libq INTERFACE_COMPILE_OPTIONS)
get_target_property(paper_definitions libq INTERFACE_COMPILE_DEFINITIONS)
if(NOT paper_options)
    set(paper_options "")
endif()
# (A test's command cannot hold the condition on the compiler.)
string(GENEX_STRIP "${paper_options}" paper_options)
if(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    list(APPEND paper_options ${LIBQ_CLANG_OPTIONS})
endif()
if(paper_definitions)
    list(TRANSFORM paper_definitions PREPEND -D)
else()
    set(paper_definitions "")
endif()
set(paper_compile
    ${CMAKE_CXX_COMPILER}
    ${paper_std}
    -I${PROJECT_SOURCE_DIR}/include
    ${paper_options}
    ${paper_definitions}
    ${paper_build_flags}
    -fsyntax-only
)
add_test(
    NAME libq.paper.x01_bare_int_rejected
    COMMAND
        ${paper_compile}
        ${CMAKE_CURRENT_SOURCE_DIR}/x01_bare_int_rejected.cpp
)
add_test(
    NAME libq.paper.x02_range_rejected
    COMMAND ${paper_compile} ${CMAKE_CURRENT_SOURCE_DIR}/x02_range_rejected.cpp
)
set_tests_properties(
    libq.paper.x01_bare_int_rejected
    PROPERTIES
        PASS_REGULAR_EXPRESSION "a num cannot be combined with a raw scalar"
        LABELS "paper"
)
set_tests_properties(
    libq.paper.x02_range_rejected
    PROPERTIES
        PASS_REGULAR_EXPRESSION "outside the grid's interval"
        LABELS "paper"
)
if(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    # Rejected too, but Clang 21 cuts the message short (tests/fail/CMakeLists.txt).
    set_tests_properties(libq.paper.x02_range_rejected PROPERTIES DISABLED TRUE)
endif()
