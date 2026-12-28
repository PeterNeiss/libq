// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A source file with another LIBQ_DYNID_TYPE_BITS than dynid.test.cpp, in the same program: its dynid is another type,
// with its own types and plans. A function that takes a dynid of one would not link with a call that passes the other.
#undef LIBQ_DYNID_TYPE_BITS
#define LIBQ_DYNID_TYPE_BITS 7
#include <q/dynid.hpp>

#include <string>
#include <typeinfo>

std::string other_dynid_name() {
    return typeid(q::dynid).name();
}
std::string other_dynid_sum() {
    const q::dynid x{*q::dynid::try_make("[0..100] 1/4", 42.5)};
    const auto     sum = x + x;
    return to_string(*sum) + " " + std::string{sum->type_text()};
}
