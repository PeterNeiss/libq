// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Counting: the numbers outgrow any fixed-width integer, and each result type is the range of its answer,
// worked out at compile time.

#include <format>
#include <iostream>
#include <string>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/math.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>
#include <q/units/math.hpp> // gcd and lcm of quantities

using namespace q;

constexpr auto cm = si::centi(si::metre);

// The first and last 12 of a number's digits.
std::string digits(const std::string& s)
{
  return s.substr(0, 12) + "..." + s.substr(s.size() - 12) + " (" + std::to_string(s.size()) + " digits)";
}

// A count read at run time, as from input, and checked where it comes in.
template <num_like T>
std::expected<T, error> read(int v)
{
  volatile int x{v};
  return T::try_make(x);
}
// The same for a quantity.
template <class Q, class Unit>
std::expected<Q, error> read(int v, Unit u)
{
  volatile int x{v};
  return Q::try_make(x, u);
}

int main()
{
  // 1. Factorials: of [0, 20] the result's grid is [0!, 20!], which fits 8 bytes.
  const auto n{read<id<"[0..20]">>(20)};
  if (!n)
    return 1;
  const auto f{math::factorial(*n)};
  static_assert(upper_of<decltype(f)> == 2'432'902'008'176'640'000);
  static_assert(sizeof(f) == 8);
  std::cout << "20!         " << f << "\n";
  if (to_string(f) != "2432902008176640000")
    return 1;

  const auto n100{read<id<"[0..100]">>(100)}; // of [0, 100] the same call returns a 525-bit integer
  if (!n100)
    return 1;
  const auto f100{math::factorial(*n100)};
  std::cout << "100!        " << digits(to_string(f100)) << "\n";
  if (digits(to_string(f100)) != "933262154439...000000000000 (158 digits)")
    return 1;

  // 2. Binomials: of [0, 60] the deduced type ends at C(60, 30). Pascal's identity holds everywhere.
  using small_count = id<"[0..60]">;
  static_assert(upper_of<decltype(math::binomial(small_count{}, small_count{}))> == 118'264'581'564'861'424);
  for (int a = 1; a <= 60; ++a)
    for (int b = 1; b < a; ++b) // the loop keeps a and b in [0, 60], which unsafe states
      if (math::binomial(small_count{a, unsafe}, small_count{b, unsafe})
          != math::binomial(small_count{a - 1, unsafe}, small_count{b - 1, unsafe})
               + math::binomial(small_count{a - 1, unsafe}, small_count{b, unsafe}))
        return 1;

  const auto n49{read<small_count>(49)}, k6{read<small_count>(6)};
  if (!n49 || !k6)
    return 1;
  const auto tickets{math::binomial(*n49, *k6)};
  std::cout << "C(49, 6)    " << tickets << "\n";

  using large_count = id<"[0..1000]">;
  const auto n1000{read<large_count>(1000)}, k500{read<large_count>(500)};
  if (!n1000 || !k500)
    return 1;
  const auto c1000{math::binomial(*n1000, *k500)};
  std::cout << "C(1000,500) " << digits(to_string(c1000)) << "\n";
  if (tickets != 13'983'816 || digits(to_string(c1000)) != "270288240945...799821216320 (300 digits)")
    return 1;

  // 3. Arrangements: a podium of 3 from 8 runners, P(8, 3);
  // 3 scoops from 5 flavours with repeats, C(7, 3);
  // the letters of MISSISSIPPI, 11! / (1!·4!·4!·2!).
  using runner_count = id<"[0..8]">;
  const auto runners{read<runner_count>(8)}, places{read<runner_count>(3)};
  if (!runners || !places)
    return 1;
  const auto podium   {math::falling_factorial(*runners, *places)};
  const auto scoops   {math::rising_factorial(5_q, 3_q) / math::factorial(3_q)};
  const auto mississip{math::multinomial(1_q, 4_q, 4_q, 2_q)}; // M, I, S, P
  std::cout << "podiums     " << podium << "\nscoops      " << scoops << "\nMISSISSIPPI " << mississip << "\n";
  if (podium != 336 || scoops != 35 || mississip != 34'650)
    return 1;

  // 4. Odds as exact fractions: one ticket's chance is 1/C(49, 6).
  const auto odds{1_q / tickets}; // an expected: C(n, k) can be 0 on [0, 60]
  std::cout << "lottery     " << *odds << " (double " << std::format("{:.17g}", 1.0 / 13'983'816) << ")\n";
  if (to_string(*odds) != "1/13983816")
    return 1;

  // Four of a kind: 13 ranks, any fifth card of 48, over C(52, 5) hands.
  constexpr auto quads{13_q * 48_q / math::binomial(52_q, 5_q)};
  std::cout << "4 of a kind " << quads << "\n";
  static_assert(quads == "1/4165"_q);

  // The birthday problem, 1 − 365·364···(366 − n) / 365^n: more likely than not from 23 people on,
  // decided exactly while compiling.
  constexpr auto shared23{1_q - math::falling_factorial(365_q, 23_q) / math::pown<23>(365_q)};
  constexpr auto shared22{1_q - math::falling_factorial(365_q, 22_q) / math::pown<22>(365_q)};
  static_assert(shared23 > 0.5_q && shared22 < 0.5_q);
  std::cout << "birthday 23 " << std::format("{:.6f}", shared23.to<double>())
            << " (" << to_string(shared23).size() << " characters exactly)\n";

  // De Méré: P(at least one six in four rolls) = 1 − (5/6)^4.
  constexpr auto demer{1_q - math::pown<4>("5/6"_q)};
  std::cout << "de Mere     " << demer << " > 1/2\n";
  static_assert(demer > 0.5_q);
  if (to_string(demer) != "671/1296")
    return 1;

  // 5. Buses every 12 and 18 min meet again after their lcm; a 42 cm × 56 cm board cuts into squares of side gcd.
  using minutes     = id<"[1..60] [min]">;
  using centimetres = id<"[1..100] [cm]">;
  const auto every12{read<minutes>(12, si::minute)}, every18{read<minutes>(18, si::minute)};
  const auto w42    {read<centimetres>(42, cm)},     h56    {read<centimetres>(56, cm)};
  if (!every12 || !every18 || !w42 || !h56)
    return 1;
  const auto        meet{math::lcm(*every12, *every18)};
  const centimetres w   {*w42}, h{*h56};
  const auto        side{math::gcd(w, h)};
  std::cout << "buses meet  every " << meet << "\nsquare tile " << side << ": "
            << div(w, side, round_toward_zero) << " x " << div(h, side, round_toward_zero) << "\n";
  if (meet != 36_q * si::minute || side != 14_q * cm)
    return 1;
  return 0;
}
