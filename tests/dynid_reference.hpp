// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// What ids compute, as text: the reference of dynid.test.cpp. It knows nothing of dynid, so one object file serves the
// tests of every LIBQ_DYNID_TYPE_BITS.
#pragma once

#include <string>
#include <vector>

struct operator_case {
    std::string type_a, a, type_b, b;
    char        op;             // + - * / %, and < for a <=> b (value: "-1", "0", "1", or "?" for none)
    std::string type, value;    // the result's; an empty type: no result (the ids do not compile), or a zero divisor
};
struct store_case {
    std::string source_type, source; // an id; or "int" or "double" and the number
    std::string unit;                // of an int or a double: "" or its symbol
    std::string target_type;
    std::string flags;
    std::string value, error;        // the stored value, or the error's message
};

// Each part is a file of its own to compile: dynid_reference.cpp with DYNID_PART.
std::vector<operator_case> operator_cases_0();
std::vector<operator_case> operator_cases_1();
std::vector<store_case>    store_cases_0();
std::vector<store_case>    store_cases_1();
std::vector<store_case>    store_cases_2();
std::vector<store_case>    store_cases_3();
// With units: quantities, points and numbers.
std::vector<operator_case> unit_operator_cases_0();
std::vector<operator_case> unit_operator_cases_1();
std::vector<store_case>    unit_store_cases();
