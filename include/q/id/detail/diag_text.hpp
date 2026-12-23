// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_DIAG_TEXT_HPP
#define LIBQ_ID_DETAIL_DIAG_TEXT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/detail/grid_rational.hpp>

#include <cstddef>
#include <string_view>

// A static_assert message with values in it (P2741): text and grid numbers appended with << into a fixed buffer.
//   static_assert(cond, diag_text{} << "grid: the notch must …" << " (notch " << n << ")");
namespace q::detail
{
  struct diag_text
  {
    static constexpr std::size_t capacity = 480;
    char                         Buf[capacity]{};
    std::size_t                  Size{0};

    [[nodiscard]] constexpr std::size_t size() const noexcept { return Size; }
    [[nodiscard]] constexpr const char* data() const noexcept { return Buf; }

    constexpr void push(char c) noexcept
    {
      if (Size + 1 < capacity)
        Buf[Size++] = c;
    }
    constexpr diag_text& operator<<(std::string_view s) noexcept
    {
      for (char c : s)
        push(c);
      return *this;
    }
    // A grid number: an integer, or N/D.
    constexpr diag_text& operator<<(const grid_number& r)
    {
      append(grid_numerator(r));
      if (const grid_int d{grid_denominator(r)}; !(d == grid_int{1}))
      {
        push('/');
        append(d);
      }
      return *this;
    }

  private:
    constexpr void append(grid_int v)
    {
      if (v < grid_int{0})
      {
        push('-');
        v = big_int::neg(v);
      }
      char        digits[160]{};
      std::size_t n{0};
      do
      {
        const auto [q, r] = big_int::divmod(v, grid_int{10});
        digits[n++] = static_cast<char>('0' + static_cast<int>(r));
        v           = q;
      } while (!(v == grid_int{0}) && n < sizeof digits);
      while (n > 0)
        push(digits[--n]);
    }
  };
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_DIAG_TEXT_HPP
