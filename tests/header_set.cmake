# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Every header under include/q is in the file set that include/q/CMakeLists.txt installs: one left out builds here,
# where include/ is on the path, and breaks the installed library (0.12.0 lacked two).
#
#   cmake -D LIBQ_ROOT=<source dir> -P header_set.cmake
set(dir "${LIBQ_ROOT}/include/q")
file(GLOB_RECURSE headers RELATIVE "${dir}" "${dir}/*.hpp")
file(STRINGS "${dir}/CMakeLists.txt" listed REGEX "\\.hpp$")
list(TRANSFORM listed STRIP)

set(missing ${headers})
list(REMOVE_ITEM missing ${listed})
list(REMOVE_ITEM listed ${headers})
if(missing OR listed)
    message(
        FATAL_ERROR
        "include/q/CMakeLists.txt does not list: [${missing}]; lists, but there is no: [${listed}]"
    )
endif()
list(LENGTH headers count)
message(STATUS "${count} headers, all listed")
