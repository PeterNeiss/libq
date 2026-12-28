// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The formulas of the grids at run time, as <q/dynid.hpp> uses them, against the same ones at compile time:
// reading an id's text, writing it, and the grids of + - * / and hull, also with numbers past 64 bits.
#include <gtest/gtest.h>
#include <q/id.hpp>

#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

using namespace q;

namespace {

constexpr key keys[] = {
    "[0..100]",
    "[-40..85] 1/2 clamp",
    "[0..1) 1/256 wrap|round_floor",
    "[0.5..10.5] 1 round_half_even",
    "[1..10]",
    "[-3]",
    "[0]",
    "[2/3]",
    "[-10..10] <1000> round_half_away",
    "[1/7..5/3] <21>",
    "[0..0x1p100]",
    "(-1..1) 0x1p-80 unsafe",
    "[-1e30..1e25] 1e-18 round_ceil",
    "[1e-30..1] <0x1p120>",
    "[-9223372036854775808..18446744073709551615]",
    "[0..1] 1/9223372036854775807",
};
constexpr std::size_t count = std::size(keys);

std::string text_of(const grid& g, policy_flag p = 0) {
    char             out[detail::key_capacity];
    detail::text_out t{out, sizeof out};
    detail::write_id_text(t, g, p);
    return {out, t.Size};
}

// The result's text while compiling; empty where the operands have none.
enum class op { add, sub, mul, div, hull };
template <op O, key A, key B>
constexpr auto result_text = [] {
    using detail::key_grid;
    if constexpr (O == op::add)
        return key{key_grid<A> + key_grid<B>};
    else if constexpr (O == op::sub)
        return key{key_grid<A> - key_grid<B>};
    else if constexpr (O == op::mul)
        return key{key_grid<A> * key_grid<B>};
    else if constexpr (O == op::hull)
        return key{hull(key_grid<A>, key_grid<B>)};
    else if constexpr ((key_grid<A> / key_grid<B>).has_value())
        return key{*(key_grid<A> / key_grid<B>)};
    else
        return key{"[0]"};
}();

std::string at_run_time(op o, const grid& a, const grid& b) {
    switch (o) {
    case op::add:
        return text_of(detail::grid_sum(a, b));
    case op::sub:
        return text_of(detail::grid_sum(a, detail::grid_negated(b)));
    case op::mul:
        return text_of(detail::grid_product(a, b));
    case op::hull:
        return text_of(detail::grid_hull(a, b));
    default:
        const auto q = detail::grid_quotient(a, b);
        return q ? text_of(*q) : "[0]";
    }
}

template <key A, key B>
void agree() {
    const detail::run_time_numbers held;
    const std::string              ta{A.text()}, tb{B.text()}; // read again at run time
    const grid                     a{detail::parse_id_text(ta).Grid}, b{detail::parse_id_text(tb).Grid};
    EXPECT_EQ(at_run_time(op::add, a, b), (result_text<op::add, A, B>.text())) << ta << " + " << tb;
    EXPECT_EQ(at_run_time(op::sub, a, b), (result_text<op::sub, A, B>.text())) << ta << " - " << tb;
    EXPECT_EQ(at_run_time(op::mul, a, b), (result_text<op::mul, A, B>.text())) << ta << " * " << tb;
    EXPECT_EQ(at_run_time(op::div, a, b), (result_text<op::div, A, B>.text())) << ta << " / " << tb;
    EXPECT_EQ(at_run_time(op::hull, a, b), (result_text<op::hull, A, B>.text())) << ta << " with " << tb;
}

} // namespace

TEST(RunTimeGridsTest, the_grids_of_the_operators_are_the_compile_time_ones) {
    []<std::size_t... I>(std::index_sequence<I...>) {
        (agree<keys[I / count], keys[I % count]>(), ...);
    }(std::make_index_sequence<count * count>{});
}

TEST(RunTimeGridsTest, a_text_reads_and_writes_as_while_compiling) {
    const detail::run_time_numbers held;
    []<std::size_t... I>(std::index_sequence<I...>) {
        const auto same = [](std::string_view text, const grid& g, policy_flag p) {
            const detail::id_spec s{detail::parse_id_text(text)};
            EXPECT_TRUE(s.Expected.empty()) << text;
            EXPECT_EQ(s.Grid, g) << text;
            EXPECT_EQ(s.Policy, p) << text;
            EXPECT_EQ(text_of(s.Grid, s.Policy), text);
        };
        (same(keys[I].text(), detail::key_grid<keys[I]>, detail::key_policy<keys[I]>), ...);
    }(std::make_index_sequence<count>{});
}

TEST(RunTimeGridsTest, a_wrong_text_stops_where_it_does_while_compiling) {
#define SAME_STOP(text)                                                                                     \
    do {                                                                                                    \
        constexpr auto    at       = detail::parse_id_text(text).Stop;                                      \
        constexpr auto    expected = detail::parse_id_text(text).Expected.size();                           \
        const std::string read{text};                                                                       \
        const auto        s = detail::parse_id_text(read);                                                  \
        EXPECT_NE(s.Expected.size(), 0u) << text;                                                           \
        EXPECT_EQ(s.Stop, at) << text;                                                                      \
        EXPECT_EQ(s.Expected.size(), expected) << text;                                                     \
    } while (false)
    SAME_STOP("");
    SAME_STOP("0..100]");
    SAME_STOP("[0..100");
    SAME_STOP("[100..0]");
    SAME_STOP("[0..1x]");
    SAME_STOP("[0..1/0]");
    SAME_STOP("[0..10] 3");
    SAME_STOP("[0..10] 0");
    SAME_STOP("[0..10] <1/2>");
    SAME_STOP("(0..1)");
    SAME_STOP("[5] 1");
    SAME_STOP("[0..10] clamp|wrap");
    SAME_STOP("[0..10] round_up");
    SAME_STOP("[0..10] 1 1");
    SAME_STOP("[0..10] [km/h");
#undef SAME_STOP
}

TEST(RunTimeGridsTest, a_scope_inside_another_holds_its_own_numbers) {
    const detail::run_time_numbers outer;
    const grid_number              big{detail::parse_id_text(std::string{"[0x1p100]"}).Grid.Lower};
    {
        const detail::run_time_numbers inner;
        EXPECT_EQ(grid_number::sub(grid_number::add(big, big), big), big);
    }
    EXPECT_EQ(big, 0x1p100_g);
    EXPECT_EQ(grid_number::mul(big, big), 0x1p200_g);
}

TEST(RunTimeGridsDeathTest, without_a_scope_a_number_past_64_bits_is_an_error) {
    EXPECT_DEATH(
        {
            const std::string text{"[0..0x1p100]"};
            (void)detail::parse_id_text(text);
        },
        "64 bits");
}
