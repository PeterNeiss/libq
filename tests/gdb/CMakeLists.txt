# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

# The gdb printers (tools/gdb/libq_printers.py) show what q::to_string prints:
# check.py compares the two over the variables of values.cpp. Only where a gdb
# with Python is installed.
find_package(Python3 COMPONENTS Interpreter)
find_program(LIBQ_GDB gdb)
mark_as_advanced(LIBQ_GDB)
if(NOT LIBQ_GDB OR NOT Python3_Interpreter_FOUND OR CMAKE_CROSSCOMPILING)
    return()
endif()
execute_process(
    COMMAND ${LIBQ_GDB} -nx -batch -ex "python print('has python')"
    OUTPUT_VARIABLE gdb_output
    ERROR_QUIET
)
if(NOT gdb_output MATCHES "has python")
    return()
endif()

if(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    return() # the printers read the type names as GCC writes them
endif()

add_executable(libq.gdb_values values.cpp)
target_link_libraries(libq.gdb_values PRIVATE libq::libq libq.warnings)
target_compile_options(libq.gdb_values PRIVATE -g -O0)
add_test(
    NAME libq.tests.gdb
    COMMAND
        ${Python3_EXECUTABLE} -I ${CMAKE_CURRENT_SOURCE_DIR}/check.py
        ${LIBQ_GDB} ${PROJECT_SOURCE_DIR}/tools/gdb/libq_printers.py
        $<TARGET_FILE:libq.gdb_values>
)
set_tests_properties(libq.tests.gdb PROPERTIES LABELS "tooling" TIMEOUT 300)
