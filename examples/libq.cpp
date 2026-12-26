#include <https://raw.githubusercontent.com/PeterNeiss/libq/compiler-explorer/libq-0.16.0.hpp>
#include <iostream>

using namespace q;

int main()
{
  // A number: its range and its step are part of the type.
  using percent = id<"[0..100]">;                    // one byte
  percent a = 42, b = 78;
  auto    sum = a + b;                               // id<"[0..200]">: cannot overflow
  percent c{sum, clamp};                             // 100: the store says what happens
  std::cout << sum << ", stored " << c << ", in " << sizeof(c) << " byte\n";

  // Decimal steps are exact.
  std::cout << 0.1_q + 0.2_q << " == 0.3: " << (0.1_q + 0.2_q == 0.3_q) << "\n";

  // A quantity: the unit is in the type too, and a conversion is exact.
  id<"[0..500] 1/1000 [km]"> trip{12.5, si::kilo(si::metre)};
  std::cout << trip << " = " << trip.in(si::metre) << "\n";

  // Math functions round once, onto the step you name.
  using out = id<"[-1..1] 1/1'000'000 round_half_away">;
  std::cout << "sin 1 = " << math::sin<out>(1_q) << "\n";

  // percent bad = sum;   // does not compile: 101..200 would not fit
}
