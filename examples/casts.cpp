// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// One store under other flags than the type's: B{v, clamp} for a new value, x.with(clamp) = v for an assignment,
// x.on_error(ec, clamp) = v where the store can still fail.

#include <algorithm>
#include <iostream>
#include <ranges>
#include <vector>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units.hpp>
#include <q/units/io.hpp>

using namespace q;

int main()
{
  // A coarse grid, 0..10 in steps of 2, so the three rounding directions differ visibly.
  using coarse = id<"[0..10] 2">;

  std::vector<double> raw = {-1.0, 2.4, 3.5, 7.9, 12.0};
  std::vector<coarse> down(raw.size()), up(raw.size()), nearest(raw.size());

  // A run-time double may be a NaN, which clamp cannot place, so the store also names an error.
  error ec{};
  auto to_coarse = [&ec](auto flags)
  {
    return [&ec, flags](double v)
    {
      coarse c{0};
      c.on_error(ec, flags) = v;
      return c;
    };
  };
  std::ranges::transform(raw, down.begin()   , to_coarse(clamp | round_floor));
  std::ranges::transform(raw, up.begin()     , to_coarse(clamp | round_ceil));
  std::ranges::transform(raw, nearest.begin(), to_coarse(clamp | round_half_away));
  if (ec != error{})
  {
    std::cout << "a raw value is not a number\n";
    return 1;
  }

  std::cout << "clamp | round_* into id<\"[0..10] 2\"> (out-of-range saturates):\n";
  std::cout << "   raw     floor   ceil    round\n";
  for (std::size_t i = 0; i < raw.size(); ++i)
    std::cout << "  " << raw[i] << "\t " << down[i] << "\t " << up[i] << "\t " << nearest[i] << "\n";

  // wrap: a hue angle folded back into [0°, 359°].
  using hue = id<"[0..359] [deg]">;
  std::cout << "\nhue{370°, wrap} = " << hue{370, si::degree, wrap} << "   hue{-30°, wrap} = "
            << hue{-30, si::degree, wrap} << "\n";

  // clamp saturates; unsafe checks nothing, and a value out of range is undefined behaviour.
  using percentage = id<"[0..100] [%]">;
  std::cout << "percentage{150 %, clamp} = "   << percentage{150, percent, clamp}
            << "   percentage{-5 %, clamp} = " << percentage{-5, percent, clamp} << "\n";
  std::cout << "percentage{42 %, unsafe} = " << percentage{42, percent, unsafe}
            << "   (trusted — no runtime check)\n";

  // An assignment under other flags: they hold for this store only.
  std::cout << "\none store each into a checked id<\"[0..100]\">:\n";
  id<"[0..100]"> q{0};
  q.with(round_floor) = 3.7;
  std::cout << "  with(round_floor)       = 3.7  -> " << q << "\n";
  q.with(round_ceil) = 3.2;
  std::cout << "  with(round_ceil)        = 3.2  -> " << q << "\n";
  q.with(round_toward_zero) = 9.9;
  std::cout << "  with(round_toward_zero) = 9.9  -> " << q << "\n";
  q.with(round_half_even) = 2.5;
  std::cout << "  with(round_half_even)   = 2.5  -> " << q << "\n";

  id<"[0..359] [deg]"> angle{0, si::degree};
  angle.with(wrap) = 400_q * si::degree;
  std::cout << "  with(wrap)              = 400° -> " << angle << "\n";
  return 0;
}
