// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Sensors that a config file describes: each channel's range, resolution, unit and policy is an id's text,
// read when the program starts. dynid stores the readings as that id would.

#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <string_view>

#include <q/dynid.hpp>
#include <q/units.hpp>

using namespace q;

namespace
{
  // A channel per line: its name, then its type.
  constexpr std::string_view config = "engine.speed  [0..8000] 1/4 [1/min] clamp|round_half_even\n"
                                      "engine.torque [-500..500] 1/2 [N*m]{torque} round_half_away\n"
                                      "coolant       [-40..215] 1/10 [deg_C] @ice_point clamp|round_half_away\n"
                                      "battery       [0..16] 1/1000 [V] round_half_away\n"
                                      "starter       [0..600] 1/10 [A] round_half_away\n"
                                      "oil           [0..1000] 1/8 [kPA]\n"; // no such unit

  // Readings as they come: a channel, a number and its unit.
  constexpr std::string_view readings = "engine.speed 50 Hz\n"      // 3000 1/min
                                        "coolant 363.15 K\n"        // 90 °C
                                        "battery 12642 mV\n"
                                        "starter 0.1834 kA\n"
                                        "coolant 2 kPa\n"           // no temperature
                                        "battery 24.0 V\n"          // out of range
                                        "engine.speed 9000 1/min\n"; // clamped, as its type says

  using channels = std::map<std::string, dynid, std::less<>>;

  // Every line that is no channel is reported, with the place where its type goes wrong.
  channels read_config(std::string_view text)
  {
    channels           all;
    std::istringstream lines{std::string{text}};
    for (std::string name, type; lines >> name && std::getline(lines >> std::ws, type);)
      if (auto channel = dynid::try_make(type))
        all.insert_or_assign(name, std::move(*channel));
      else
        std::cout << name << ": " << id_text_error(type) << '\n';
    return all;
  }
} // namespace

int main()
{
  channels all{read_config(config)};
  for (const auto& [name, x] : all)
    std::cout << name << " is " << x.type_text() << '\n';
  if (all.size() != 5)
    return 1;

  // A reading is converted exactly into its channel's unit, then stored under the channel's policy.
  int                refused{0};
  std::istringstream lines{std::string{readings}};
  for (std::string name, value; lines >> name && std::getline(lines >> std::ws, value);)
  {
    dynid& x{all.at(name)};
    if (const auto v = dynid::parse(x.type_text(), value))
      x = *v;
    else
    {
      ++refused;
      std::cout << name << " refuses " << value << ": " << error_message(v.error()) << '\n';
    }
    std::cout << name << " = " << x << '\n';
  }
  const dynid &battery{all.at("battery")}, &starter{all.at("starter")}, &coolant{all.at("coolant")};
  if (refused != 2 || to_string(battery) != "12.642 V" || to_string(all.at("engine.speed")) != "8000 min⁻¹")
    return 1;

  // Arithmetic gives the units and the range of the result, exactly, and mixes with types known while compiling.
  using power = id<"[0..20] 1/100 [kW] round_half_away">;
  const auto load  = battery * starter;
  const auto known = load.and_then([](const dynid& p) { return p.to<power>(); });
  if (!known)
    return 1;
  std::cout << "starter load " << *load << " " << load->type_text() << ", about " << *known << '\n';
  if (to_string(*load) != "2318.5428 A·V" || to_string(*known) != "2.32 kW")
    return 1;

  using temperature = id<"[-50..150] [deg_C] @ice_point">;
  const temperature hot{85, si::degree_Celsius};
  if (coolant > hot)
    std::cout << "coolant above " << hot << " by " << (coolant - hot).value() << '\n';

  // What does not fit together is an error, not a number.
  const auto nonsense = coolant + battery * starter;
  std::cout << "coolant + load: " << error_message(nonsense.error()) << '\n';
  return coolant > hot && nonsense.error() == error::incompatible_unit ? 0 : 1;
}
