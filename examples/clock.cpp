// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A clock and a calendar as cascades: a field that wraps hands its carry to the next one up (on_wrap).
// Each field is a quantity in its own unit, so a carry of n periods is n of the next unit.

#include <array>
#include <iostream>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;

namespace q::units
{
  // A simplified calendar: every month has 30 days.
  inline constexpr auto month = unit<"mo", 30_q * si::day>;
  inline constexpr auto year  = unit<"yr", 12_q * month>;
  inline constexpr auto week  = unit<"wk", 7_q  * si::day>;
} // namespace q::units

// A 24-hour clock: seconds → minutes → hours, wrapping at 24.
struct clock24
{
  using hours_t   = id<"[0..24) [h] wrap">;
  using minutes_t = id<"[0..60) [min] wrap">;
  using seconds_t = id<"[0..60) [s] wrap">;

  hours_t   hours  {0, si::hour};
  minutes_t minutes{0, si::minute};
  seconds_t seconds{0, si::second};

  clock24() = default;
  clock24(int h, int m, int s) : hours(h, si::hour), minutes(m, si::minute), seconds(s, si::second) {}

  // Each takes a duration in any unit.
  void add_seconds(const auto& d)
  {
    seconds.on_wrap([&](auto&, auto carry) { add_minutes(carry * si::minute); }) += d;
  }
  void add_minutes(const auto& d)
  {
    minutes.on_wrap([&](auto&, auto carry) { add_hours(carry * si::hour); }) += d;
  }
  void add_hours(const auto& d) { hours += d; }

  // The time of day after a duration since midnight: whole days wrap away, then one divmod per field.
  using day_seconds = id<"[0..86400) [s]">;
  static clock24 from(const auto& since_midnight)
  {
    const day_seconds s{since_midnight, wrap};
    const auto [h, rest] = divmod(s, si::hour);
    const auto [m, sec]  = divmod(rest, si::minute);
    clock24 c;
    c.hours   = h * si::hour;
    c.minutes = m * si::minute;
    c.seconds = sec;
    return c;
  }

  // The sum runs in seconds, on [0, 86399] by its type.
  [[nodiscard]] day_seconds seconds_since_midnight() const { return hours + minutes + seconds; }

  friend std::ostream& operator<<(std::ostream& os, const clock24& c)
  {
    auto pad = [&](auto n)
    {
      if (n < 10)
        os << '0';
      os << n;
    };
    pad(c.hours.numerical_value_in(si::hour));
    os << ':';
    pad(c.minutes.numerical_value_in(si::minute));
    os << ':';
    pad(c.seconds.numerical_value_in(si::second));
    return os;
  }
};

// Days 1–30 → months 1–12 → years, which take the final carry.
struct date
{
  using day_of_month  = id<"[1..30] [d] wrap">;
  using month_of_year = id<"[1..12] [mo] wrap">;
  using calendar_year = id<"[1900..2200] [yr]">;

  day_of_month  day   {1   , si::day};
  month_of_year months{1   , month};
  calendar_year years {2000, year};
  error         Error {}; // a year past 2200 lands here

  void add_days(const auto& d)
  {
    day.on_wrap([&](auto&, auto carry) { add_months(carry * month); }) += d;
  }
  void add_months(const auto& d)
  {
    months.on_wrap([&](auto&, auto carry) { years.on_error(Error) += carry * year; }) += d;
  }

  friend std::ostream& operator<<(std::ostream& os, const date& d)
  {
    const auto m {d.months.numerical_value_in(month)};
    const auto dd{d.day.numerical_value_in(si::day)};
    return os << d.years.numerical_value_in(year) << '-' << (m < 10 ? "0" : "") << m
              << '-' << (dd < 10 ? "0" : "") << dd;
  }
};

int main()
{
  // 1. The clock.
  clock24 t(23, 59, 45);
  std::cout << "start:      " << t << "\n";
  t.add_seconds(20_q * si::second);
  std::cout << "+20 s:      " << t << "\n";
  t.add_minutes(90_q * si::minute);
  std::cout << "+90 min:    " << t << "\n";
  t.add_seconds(si::hour + 30_q * si::minute + 30_q * si::second); // 5430 s
  std::cout << "+1 h 30 min 30 s: " << t << "\n";
  if (to_string(t.hours) != "3 h" || to_string(t.minutes) != "0 min" || to_string(t.seconds) != "35 s")
    return 1;

  // The same steps as one duration give the same time.
  {
    const auto end{23_q * si::hour + 59_q * si::minute + 45_q * si::second
                   + 20_q * si::second + 90_q * si::minute + 5430_q * si::second}; // past midnight
    if (t.seconds_since_midnight() != end % si::day)
      return 1;
    const clock24 back{clock24::from(t.seconds_since_midnight())};
    if (back.hours != t.hours || back.minutes != t.minutes || back.seconds != t.seconds)
      return 1;
    std::cout << "from count: " << clock24::from(end) << " (" << end << ", whole days wrap away)\n";
  }

  // 2. The calendar.
  date d;
  d.day    = 15_q * si::day;
  d.months = 3_q * month;
  d.years  = 2026_q * year;
  std::cout << "\nstart:      " << d << "\n";
  d.add_days(20_q * si::day);
  std::cout << "+20 d:      " << d << "\n";
  d.add_months(11_q * month);
  std::cout << "+11 mo:     " << d << "\n";
  d.add_days(400_q * si::day); // cascades through all three fields
  std::cout << "+400 d:     " << d << "\n";
  if (d.years != 2028_q * year || d.months != 4_q * month || d.day != 15_q * si::day)
    return 1;

  // Whole weeks and the days left, from one divmod.
  using day_number = id<"[0..1'000'000] [d] round_toward_zero">;
  const auto [weeks, dow] = divmod(day_number{14003, si::day}, week);
  std::cout << "day 14003 is " << weeks * week << " + " << dow << " (0 d = the reference day's weekday)\n";
  if (weeks * week != 2000_q * week || dow != 3_q * si::day)
    return 1;

  // With 1970-01-01 (a Thursday, 4 days after a Sunday) as day 0: 2008-05-04, a Sunday.
  constexpr std::array<const char*, 7> names{
    "Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"};
  const auto our{(4_q * si::day + dow) % week};
  std::cout << "1970-01-01 + 14003 d is a " << names[our.numerical_value_in(si::day)] << "\n";
  if (our != 0_q * si::day)
    return 1;
  return 0;
}
