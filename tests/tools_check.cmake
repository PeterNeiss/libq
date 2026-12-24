# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The developer tools still work against the headers (they are no test of their own, and CI built none of them
# before they rotted): every Python tool parses, every shell script parses, the C++ the perf gate compiles
# (tools/perf_gate/twins.hpp, inventory.cpp, native.cpp and one kernel of each perfmap family) compiles, and
# units_compile_time.sh and symbol_lengths.sh run. The perfmap kernels need <gmp.h>; without it they are skipped.
#
#   cmake -D LIBQ_ROOT=<source dir> -D CXX=<g++-16> -D PYTHON=<python3> -D OUT=<scratch dir> -P tools_check.cmake
set(failures "")
macro(check what)
    execute_process(${ARGN} RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err)
    if(NOT rc EQUAL 0)
        string(APPEND failures "\n  ${what}:\n${out}${err}")
    endif()
endmacro()

file(MAKE_DIRECTORY "${OUT}")
set(cxx "${CXX}" -std=c++26 -freflection -I "${LIBQ_ROOT}/include")

# Python and shell syntax
file(GLOB_RECURSE py RELATIVE "${LIBQ_ROOT}" "${LIBQ_ROOT}/tools/*.py" "${LIBQ_ROOT}/tests/*.py"
     "${LIBQ_ROOT}/docs/proposal/*.py")
check("python syntax" COMMAND "${PYTHON}" -I -c
      "import ast, sys; [ast.parse(open(f, encoding='utf-8').read(), f) for f in sys.argv[1:]]" ${py}
      WORKING_DIRECTORY "${LIBQ_ROOT}")
file(GLOB_RECURSE sh "${LIBQ_ROOT}/tools/*.sh" "${LIBQ_ROOT}/tests/*.sh")
foreach(script IN LISTS sh)
    check("bash -n ${script}" COMMAND bash -n "${script}")
endforeach()

# The perf gate's C++
file(WRITE "${OUT}/twins.cpp" "#include <q/id.hpp>\n#include <q/math.hpp>\n#include <q/units.hpp>\n"
     "#include \"tools/perf_gate/twins.hpp\"\nint main() {}\n")
check("tools/perf_gate/twins.hpp" COMMAND ${cxx} -I "${LIBQ_ROOT}" -fsyntax-only "${OUT}/twins.cpp")
check("tools/perf_gate/inventory.cpp" COMMAND ${cxx} -fsyntax-only "${LIBQ_ROOT}/tools/perf_gate/inventory.cpp")
check("tools/perf_gate/native.cpp" COMMAND ${cxx} -fsyntax-only "${LIBQ_ROOT}/tools/perf_gate/native.cpp")
file(WRITE "${OUT}/gmp.cpp" "#include <gmp.h>\nint main() {}\n")
execute_process(COMMAND ${CXX} -fsyntax-only "${OUT}/gmp.cpp" RESULT_VARIABLE has_gmp OUTPUT_QUIET ERROR_QUIET)
if(has_gmp EQUAL 0)
    check("perfmap.py emit" COMMAND "${PYTHON}" -I "${LIBQ_ROOT}/tools/perf_gate/perfmap.py" emit
          "${OUT}/kernels.cpp")
    check("perfmap kernels" COMMAND ${cxx} -I "${LIBQ_ROOT}" -I "${LIBQ_ROOT}/tests" -fsyntax-only
          "${OUT}/kernels.cpp")
else()
    message(STATUS "tools_check: no <gmp.h>, the perfmap kernels are not compiled")
endif()

# The compile-time scripts (a failed compile is an error in the first, a ? cell in the second)
check("tools/units_compile_time.sh" COMMAND bash "${LIBQ_ROOT}/tools/units_compile_time.sh" "${CXX}"
      "${LIBQ_ROOT}/include" 26 2)
execute_process(COMMAND bash "${LIBQ_ROOT}/tools/symbol_lengths.sh" "${CXX}" "${LIBQ_ROOT}/include"
                RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err)
if(NOT rc EQUAL 0 OR out MATCHES " \\?( |\n)")
    string(APPEND failures "\n  tools/symbol_lengths.sh:\n${out}${err}")
endif()

if(failures)
    message(FATAL_ERROR "a developer tool does not work against the headers:${failures}")
endif()
