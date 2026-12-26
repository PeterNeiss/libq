# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# The proposal's listings are regions of these programs: each is built and run
# as a ctest, and listings_match checks that the papers quote them verbatim.
file(GLOB PROPOSAL_EXAMPLES CONFIGURE_DEPENDS examples/*.cpp)

foreach(example_src ${PROPOSAL_EXAMPLES})
    get_filename_component(example ${example_src} NAME_WE)
    set(example_target libq.proposal.${example})
    add_executable(${example_target} ${example_src})
    target_link_libraries(
        ${example_target}
        PRIVATE libq::libq libq.warnings
    )
    add_test(NAME ${example_target} COMMAND ${example_target})
    set_tests_properties(${example_target} PROPERTIES LABELS "proposal")
endforeach()

# The quantity paper's programs run on the fork of mp-units that takes a libq number. They are built when
# LIBQ_MP_UNITS_DIR names a clone of https://github.com/PeterNeiss/mp-units, branch libq.
set(LIBQ_MP_UNITS_DIR "" CACHE PATH "The fork of mp-units, for the quantity paper's programs")
if(LIBQ_MP_UNITS_DIR)
    set(MP_UNITS_API_CONTRACTS NONE CACHE STRING "")
    set(MP_UNITS_BUILD_INSTALL OFF CACHE BOOL "")
    add_subdirectory(${LIBQ_MP_UNITS_DIR}/src mp-units EXCLUDE_FROM_ALL SYSTEM)
    file(GLOB QUANTITY_EXAMPLES CONFIGURE_DEPENDS examples/std_quantity/*.cpp)
    foreach(example_src ${QUANTITY_EXAMPLES})
        get_filename_component(example ${example_src} NAME_WE)
        set(example_target libq.proposal.${example})
        add_executable(${example_target} ${example_src})
        target_link_libraries(
            ${example_target}
            PRIVATE libq::libq mp-units::mp-units mp-units::integrations
        )
        add_test(NAME ${example_target} COMMAND ${example_target})
        set_tests_properties(${example_target} PROPERTIES LABELS "proposal")
    endforeach()
endif()

find_package(Python3 COMPONENTS Interpreter)
if(Python3_FOUND)
    add_test(
        NAME libq.proposal.listings_match
        COMMAND
            Python3::Interpreter ${CMAKE_CURRENT_SOURCE_DIR}/listings.py check
    )
    set_tests_properties(
        libq.proposal.listings_match
        PROPERTIES LABELS "proposal"
    )
endif()
