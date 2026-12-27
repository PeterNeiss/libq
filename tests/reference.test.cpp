// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// docs/reference.md has every public name: the names come from reflection,
// so a new one fails here until the page has it.
// (Reflection leaves out a member function whose return type is a plain auto, such as x.step().)
#include <q/id.hpp>
#include <q/id/formats.hpp>
#include <q/id/io.hpp>
#include <q/id/mdspan.hpp>
#include <q/id/random.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/constants.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/international.hpp>
#include <q/units/io.hpp>
#include <q/units/levels.hpp>
#include <q/units/math.hpp>
#include <q/units/mdspan.hpp>
#include <q/units/polynomial.hpp>
#include <q/units/random.hpp>

#include <algorithm>
#include <cctype>
#include <fstream>
#include <gtest/gtest.h>
#include <meta>
#include <set>
#include <string>
#include <string_view>

namespace {

using names = std::set<std::string, std::less<>>;

// The names declared in a namespace: its own, not those of the namespaces in it.
template <std::meta::info Scope>
void collect(names& out) {
    template for (constexpr auto m :
                  std::define_static_array(std::meta::members_of(Scope, std::meta::access_context::unchecked()))) {
        if constexpr (std::meta::has_identifier(m))
            out.emplace(std::define_static_string(std::meta::identifier_of(m)));
    }
}

// The members of a type that a user calls.
template <std::meta::info Type>
void collect_members(names& out) {
    template for (constexpr auto m :
                  std::define_static_array(std::meta::members_of(Type, std::meta::access_context::current()))) {
        if constexpr ((std::meta::is_function(m) || std::meta::is_function_template(m)) && std::meta::has_identifier(m))
            out.emplace(std::define_static_string(std::meta::identifier_of(m)));
    }
}

bool part_of_name(char c) {
    return std::isalnum(static_cast<unsigned char>(c)) != 0 || c == '_';
}

// Every identifier in the code of the tables' first columns.
names in_reference() {
    names         out;
    std::ifstream file{LIBQ_REFERENCE_MD};
    for (std::string line; std::getline(file, line);) {
        if (!line.starts_with("| `"))
            continue;
        const std::string_view cell = std::string_view{line}.substr(0, line.find(" | "));
        bool                   code = false;
        for (std::size_t i = 0; i < cell.size();) {
            if (cell[i] == '`')
                code = !code;
            std::size_t n = i;
            while (n < cell.size() && part_of_name(cell[n]))
                ++n;
            if (code && n > i)
                out.emplace(cell.substr(i, n - i));
            i = std::max(n, i + 1);
        }
    }
    return out;
}

const names& page() {
    static const names all = in_reference();
    return all;
}

void expect_named(const names& declared, std::string_view scope) {
    EXPECT_FALSE(declared.empty()) << scope;
    for (const auto& n : declared)
        EXPECT_TRUE(page().contains(n)) << scope << "::" << n << " is not in docs/reference.md";
}

} // namespace

TEST(ReferenceTest, names_of_q) {
    names all;
    collect<^^q>(all);
    all.erase("detail");
    all.erase("literals"); // the suffix _q, in the page as 1.25_q
    all.erase("math");     // the sections' titles
    expect_named(all, "q");
}

TEST(ReferenceTest, names_of_math) {
    names all;
    collect<^^q::math>(all);
    all.erase("detail");
    expect_named(all, "q::math");
}

TEST(ReferenceTest, names_of_units) {
    names all;
    collect<^^q::units>(all);
    // A unit's definition object goes with the unit: percent_def, percent.
    std::erase_if(all, [&](const std::string& n) {
        return n == "detail" || (n.ends_with("_def") && all.contains(n.substr(0, n.size() - 4)));
    });
    expect_named(all, "q::units");
}

TEST(ReferenceTest, members) {
    names all;
    collect_members<^^q::id<"[0..100] 1/16">>(all);
    collect_members<^^q::id<"[0..100] [m]">>(all);
    collect_members<^^q::id<"[0..400] [K] @absolute_zero">>(all);
    all.erase("numerical_value"); // deleted, with a message
    expect_named(all, "id");
}
