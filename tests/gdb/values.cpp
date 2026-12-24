// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Values for the gdb printers (tools/gdb/libq_printers.py): one of each form a num is stored in, quantities, points
// and containers. The program prints each with q::to_string as "name = text"; check.py reads the same variables in
// gdb and compares.
#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>

#include <array>
#include <cstdio>
#include <expected>
#include <optional>
#include <string>
#include <variant>
#include <vector>

using namespace q;

// Where check.py stops, main's variables all set; a backtrace names its parameter's type.
[[gnu::noinline]] void stop_here(id<"[0..100] 1/4">) { asm volatile(""); }

namespace
{
  void show(const char* name, const std::string& text) { std::printf("%s = %s\n", name, text.c_str()); }
#define SHOW(x) show(#x, to_string(x))
// A quantity or a point in the spelling of its type, which needs no UTF-8: its number, then the unit's text.
#define SHOW_UNIT(x, number, unit) show(#x, to_string(number) + " " unit)

  template <class T>
  std::string each(const T& range)
  {
    std::string s;
    for (const auto& x : range)
      s += (s.empty() ? "" : ", ") + to_string(x);
    return s;
  }
} // namespace

int main()
{
  // The value itself
  const id<"[0..100]">            whole    {42};
  const id<"[-100..100]">         below    {-42};
  const id<"[5..100]">            above    {7};
  const id<"[-9223372036854775808..9223372036854775807]"> int64{-9'223'372'036'854'775'807_q};
  const id<"[0..18446744073709551615]">                   uint64{18'446'744'073'709'551'615_q};
  // The value in notches, below 0
  const id<"[-1..1) 1/32768">     sample   {-0.75_q};
  const id<"[-40..60] 1/2">       halves   {59.5_q};
  // The step from Lower
  const id<"[-10..100] 1/2">      narrow   {-9.5_q};
  const id<"[200..300]">          stepped  {250};
  const id<"[0..1'000'000] 1/100">price    {19.9_q};
  const id<"[-5..5] 1/4">         quarter  {-1.25_q};
  const id<"[-1..1] 1/3">         third    {"-2/3"_q};
  const id<"[0.5..255.5] 1">      centre   {7.5_q};
  const id<"[0..1) 1/65536">      fine     {"3/65536"_q};
  const id<"(0..1) 1/7">          open     {"2/7"_q};
  const id<"[-600..600] 60">      minutes  {-540};
  // A point, a grid of one value, and fractions
  const id<"[3/8]">               point    {};
  const id<"[2..2] 1/10">         single   {2_q};
  const id<"[0..10] <1000>">      fraction {"22/7"_q};
  const id<"[-10..10] <8>">       eighth   {-2.125_q};
  const id<"[-1e20..1e20] <1'000'000'000'000'000'000'000'000>">   wide_fraction{"-100000000000000000001/3"_q};
  // Past 64 bits
  const id<"[0..1e30]">           big      {123'456'789'012'345'678'901'234'567_q};
  const id<"[-1e30..1e30]">       big_below{-123'456'789'012'345'678'901'234'567_q};
  const id<"[-1..1] 0x1p-80">     tiny     {"-3/0x1p80"_q};
  const id<"[0..1] 1e-24">        decimals {"0.000000000000000000000001"_q};
  // Policies, a cursor
  const id<"[0..359] wrap|round_floor"> heading{370, wrap};
  const auto                      at       {cursor<id<"[0..10] 1/2">>{2.5_q}};
  // Quantities and points
  const id<"[0..500] 1/1000 [km]">      leg   {12.5_q, si::kilo(si::metre)};
  const id<"[0..200] [m^2]{area}">      floor {18_q, si::metre * si::metre};
  const id<"[0..100] [%]">              share {7_q, percent};
  const id<"[-50..50] 1/10 [deg_C] @ice_point"> room{-20.5_q, si::degree_Celsius};
  // Containers
  const std::vector<id<"[0..10] 1/10">>   values{1_q, 2.5_q};
  const std::vector<id<"[0..10] 1/10">>   none;
  const std::array<id<"[0..10]">, 2>      pair{3_q, 4_q};
  const std::optional<id<"[0..10]">>      some{5_q}, nothing;
  const std::expected<id<"[0..10]">, error> good{id<"[0..10]">{6}}, bad{std::unexpected{error::overflow}};
  const std::variant<int, id<"[0..10]">>  second{id<"[0..10]">{7}}, first{8};
  const auto&                             reference{price};

  SHOW(whole);
  SHOW(below);
  SHOW(above);
  SHOW(int64);
  SHOW(uint64);
  SHOW(sample);
  SHOW(halves);
  SHOW(narrow);
  SHOW(stepped);
  SHOW(price);
  SHOW(quarter);
  SHOW(third);
  SHOW(centre);
  SHOW(fine);
  SHOW(open);
  SHOW(minutes);
  SHOW(point);
  SHOW(single);
  SHOW(fraction);
  SHOW(eighth);
  SHOW(wide_fraction);
  SHOW(big);
  SHOW(big_below);
  SHOW(tiny);
  SHOW(decimals);
  SHOW(heading);
  SHOW(at);
  SHOW_UNIT(leg, leg.numerical_value_in(si::kilo(si::metre)), "km");
  SHOW_UNIT(floor, floor.numerical_value_in(si::metre * si::metre), "m^2");
  SHOW_UNIT(share, share.numerical_value_in(percent), "%");
  SHOW_UNIT(room, room.quantity_from_origin().numerical_value_in(si::degree_Celsius), "deg_C @ice_point");
  show("values", "std::vector of length 2, capacity 2 = {" + each(values) + "}");
  show("none", "std::vector of length 0, capacity 0");
  show("pair", "{_M_elems = {" + each(pair) + "}}");
  show("some", "std::optional = {[contained value] = " + to_string(*some) + "}");
  show("nothing", "std::optional [no contained value]");
  show("good", "std::expected = {[contained value] = " + to_string(*good) + "}");
  show("bad", "std::expected = {[error] = q::error::overflow}");
  show("second", "std::variant = {[index 1] = " + to_string(std::get<1>(second)) + "}");
  show("first", "std::variant = {[index 0] = 8}");
  SHOW(reference);
  stop_here(1_q);
}
