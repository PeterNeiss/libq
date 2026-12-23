// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A rifle, its magazine and a reserve, built on policies. The magazine wraps: firing past empty is the reload event.
// The reserve clamps: on_clamp's overshoot says how short a withdrawal was. Rounds, trigger pulls and reloads are
// dimensions of their own, so they never mix.

#include <iostream>
#include <string_view>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/formats.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;
using namespace q::formats;

namespace q::units
{
  inline constexpr auto rd     = base_unit<"rd", "ammunition">;
  inline constexpr auto pull   = base_unit<"pull", "trigger_pulls">;
  inline constexpr auto reload = base_unit<"reload", "reloads">;
} // namespace q::units

namespace
{
  using pulls        = id<quantity_key<pull, clamp_counter<1'000'000>>>;
  using reload_count = id<quantity_key<reload, clamp_counter<1'000'000>>>;
} // namespace

class magazine
{
public:
  static constexpr auto capacity = 30_q * rd;
  using rounds_t = id<"[0..30] [rd] wrap">;

  rounds_t rounds{capacity}; // starts full

  bool empty() const { return rounds == 0_q * rd; }
};

class rifle
{
public:
  using dropped_rounds = id<"[0..1'000'000] [rd] clamp">;

  magazine       mag;
  pulls          pulled_trigger{0, pull};
  pulls          missed_shots  {0, pull};
  reload_count   reloads       {0, reload};
  dropped_rounds rounds_dropped{0, rd};
};

class player
{
public:
  using reserve_t = id<"[0..200] [rd] clamp">;

  reserve_t reserve   {60, rd};  // two spare magazines' worth
  rifle     weapon;
  pulls     dry_clicks{0, pull}; // the magazine and the reserve both empty

  // Pull the trigger once:
  //   magazine and reserve empty  → a dry click;
  //   magazine empty, reserve not → a missed shot, whose wrap reloads from the reserve (partly, if it is short);
  //   magazine not empty          → a hit, one round less.
  void pull_trigger();

  // A combat reload drops the partial magazine (those rounds are gone) and pulls a fresh one from the reserve.
  void combat_reload();
};

void player::pull_trigger()
{
  ++weapon.pulled_trigger;

  if (weapon.mag.empty() && reserve == 0_q * rd)
  {
    ++dry_clicks;
    return;
  }
  if (weapon.mag.empty())
    ++weapon.missed_shots;

  weapon.mag.rounds.on_wrap(
    [&](auto& m, auto)
    {
      // The wrap put m at capacity: withdraw a full magazine, or what is left.
      magazine::rounds_t shortfall{0, rd};
      reserve.on_clamp([&](auto&, auto over) { shortfall = magazine::rounds_t{-over}; }) -= magazine::capacity;
      ++weapon.reloads;
      if (shortfall > 0_q * rd)
        m = magazine::capacity - shortfall;
    }) -= rd;
}

void player::combat_reload()
{
  weapon.rounds_dropped += weapon.mag.rounds;

  magazine::rounds_t shortfall{0, rd};
  reserve.on_clamp([&](auto&, auto over) { shortfall = magazine::rounds_t{-over}; }) -= magazine::capacity;
  ++weapon.reloads;
  weapon.mag.rounds = magazine::capacity - shortfall;
}

int main()
{
  player p;

  auto status = [&](std::string_view tag)
  {
    std::cout << tag << "  mag=" << p.weapon.mag.rounds << "  reserve=" << p.reserve
              << "  triggers=" << p.weapon.pulled_trigger << "  missed=" << p.weapon.missed_shots
              << "  dropped=" << p.weapon.rounds_dropped << "  reloads=" << p.weapon.reloads
              << "  dry=" << p.dry_clicks << "\n";
  };

  status("start:                              ");

  // 1. Burn 2/3 of the magazine, then a combat reload (10 rounds dropped).
  for (int i = 0; i < 20; ++i)
    p.pull_trigger();
  status("after 20 shots:                     ");
  p.combat_reload();
  status("after combat reload (10 dropped):   ");

  // 2. Sustained fire across empty: the 31st shot pulls a fresh magazine from the reserve, via on_wrap.
  for (int i = 0; i < 31; ++i)
    p.pull_trigger();
  status("after 31 more (1 wrap-reload):      ");

  // 3. Fire past the reserve into dry clicks.
  for (int i = 0; i < 40; ++i)
    p.pull_trigger();
  status("after 40 more (reserve dries up):   ");

  if (to_string(p.weapon.rounds_dropped) != "10 rd" || p.weapon.reloads != 2_q * reload
      || p.dry_clicks != 10_q * pull
      || !p.weapon.mag.empty())
    return 1;
  return 0;
}
