// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_COUNT_SLOT_HPP
#define LIBQ_ID_DETAIL_COUNT_SLOT_HPP

#include <q/id/detail/config.hpp>

#include <q/id/generic.hpp>
#include <q/id/detail/wide_value.hpp>
#include <q/id/grid.hpp>

#include <algorithm> // std::minmax
#include <bit>
#include <cstdint>
#include <type_traits>
#include <utility>

// Counts onto a lattice in integers. A num on a lattice is a count of its unit (unit_of), and so is a product of two.
// This maps such a count straight to the target's slot, in int64 or up to four limbs, with one rounded division
// by a constant: the tier between the int64 formulas of the stores and the exact wide fractions.
namespace q::detail
{
  // (One status byte, not two flags: GCC builds a second flag through the stack.)
  enum class lattice_status : std::uint8_t
  {
    ok,
    unhandled, // the general store decides (off the grid without a mode)
    overflow   // rounded, and past the limits of a checked target
  };
  struct lattice_slot
  {
    std::uint64_t  Slot;
    lattice_status Status;
  };

  // A rounded slot on L, or what P makes of one past the limits: its clamp or wrap, an overflow under a checked P.
  // Fold: P may clamp or wrap here. (A hook has to hear of it, so its store does not fold.)
  template <num_like L, policy_flag P, bool Fold = true, raw_integer W>
  [[gnu::always_inline]] constexpr lattice_slot slot_in_range(const W& slot) noexcept
  {
    const bool inside = [&]
    {
      if constexpr (std::integral<W>)
        return slot >= 0 && std::cmp_less_equal(slot, max_index_of<L>);
      else
        return !slot.negative() && !(W{max_index_of<L>} < slot);
    }();
    if (inside) [[likely]]
      return {static_cast<std::uint64_t>(slot), lattice_status::ok};
    if constexpr (has_flag(P, clamp) || has_flag(P, wrap))
    {
      if constexpr (Fold)
        return {past_range_slot<L, has_flag(P, clamp)>(slot), lattice_status::ok};
      else
        return {0, lattice_status::unhandled};
    }
    else if constexpr (is_checked(P))
      return {0, lattice_status::overflow};
    else
      return {0, lattice_status::unhandled};
  }

  // The value n·U, n an integer in [Lo, Hi], as L's slot (n·U − Lower)/Notch = (n·Mul + Add)/Den.
  // ok when the numerator fits four limbs and Den is a divisor of floor_divmod_constant.
  template <num_like L, grid_number U, grid_int Lo, grid_int Hi>
  struct count_onto
  {
  private:
    static constexpr grid_number scale = U / notch_of<L>;
    static constexpr grid_number shift = -(lower_of<L> / notch_of<L>);
    static constexpr grid_int    den   = grid_denominator(scale) / gcd(grid_denominator(scale), grid_denominator(shift))
                                    * grid_denominator(shift);
    static constexpr grid_int    mul   = grid_numerator(scale) * (den / grid_denominator(scale));
    static constexpr grid_int    add   = grid_numerator(shift) * (den / grid_denominator(shift));
    static constexpr int         bits  = signed_value_bits({Lo, Hi, mul, add, Lo * mul, Hi * mul, Lo * mul + add,
                                                            Hi * mul + add});

  public:
    static constexpr bool ok = bits < 256 && constant_divisor<den>;
    using W                  = work_int_t<ok ? bits : 0>;

    template <policy_flag P, bool Fold>
    [[gnu::always_inline]] static constexpr lattice_slot slot(const W& n) noexcept
    {
      constexpr W m{static_cast<W>(mul)}, a{static_cast<W>(add)};
      auto [q, r] = floor_divmod_constant<den>(n * m + a);
      using R     = decltype(r);
      if constexpr (den != grid_int{1})
      {
        if constexpr (has_flag(P, snap))
        {
          // The value's sign is n's (U > 0), and its parity that of the value index.
          constexpr round_mode mode{rounding_of(P)};
          const bool           odd{((static_cast<std::uint64_t>(q) & 1) != 0) != lower_index_odd<L>};
          if (rounds_up(mode, n < W{0}, classify_remainder(mode, r, static_cast<R>(den)), odd))
            q += W{1};
        }
        else if (r != R{0})
          return {0, lattice_status::unhandled};
      }
      return slot_in_range<L, P, Fold>(q);
    }
  };

  // A target that count_onto serves: a lattice within 64-bit slots, whose period fits int64 where P wraps.
  template <num_like L, policy_flag P>
  inline constexpr bool count_target =
    integer_storage<L> && notched<L> && !point_storage<L> && !wide_index_storage<L>
    && (!has_flag(P, wrap) || max_index_of<L> < (std::uint64_t{1} << 62));

  // The bounds of x·y for x in [Alo, Ahi] and y in [Blo, Bhi].
  consteval std::pair<grid_int, grid_int>
  product_bounds(const grid_int& alo, const grid_int& ahi, const grid_int& blo, const grid_int& bhi)
  {
    return std::minmax({alo * blo, alo * bhi, ahi * blo, ahi * bhi});
  }

  // Values that count in a unit: an integer raw, or a point that is not 0.
  template <num_like B>
  inline constexpr bool counts_in_units = integer_storage<B> && unit_of<B> != 0;

  // A num R onto L.
  template <num_like L, num_like R, policy_flag P>
  struct num_count
  {
    static constexpr auto on = []
    {
      if constexpr (count_target<L, P> && counts_in_units<R>)
      {
        constexpr grid_number U{unit_of<R>};
        return std::type_identity<count_onto<L, U, units_lo<R, U>, units_hi<R, U>>>{};
      }
      else
        return std::type_identity<void>{};
    }();
    using onto = typename decltype(on)::type;
    static constexpr bool ok = []
    {
      if constexpr (std::is_void_v<onto>)
        return false;
      else
        return onto::ok;
    }();

    template <bool Fold>
    [[gnu::always_inline]] static constexpr lattice_slot slot(const R& x) noexcept
      requires ok
    {
      return onto::template slot<P, Fold>(value_in_units<typename onto::W, unit_of<R>>(x));
    }
  };

  // A product A·B onto L.
  template <num_like L, num_like A, num_like B, policy_flag P>
  struct product_count
  {
    static constexpr auto on = []
    {
      if constexpr (count_target<L, P> && counts_in_units<A> && counts_in_units<B>)
      {
        constexpr grid_number Ua{unit_of<A>}, Ub{unit_of<B>};
        constexpr auto        b{product_bounds(units_lo<A, Ua>, units_hi<A, Ua>, units_lo<B, Ub>, units_hi<B, Ub>)};
        return std::type_identity<count_onto<L, Ua * Ub, b.first, b.second>>{};
      }
      else
        return std::type_identity<void>{};
    }();
    using onto = typename decltype(on)::type;
    static constexpr bool ok = []
    {
      if constexpr (std::is_void_v<onto>)
        return false;
      else
        return onto::ok;
    }();

    [[gnu::always_inline]] static constexpr lattice_slot slot(const A& a, const B& b) noexcept
      requires ok
    {
      using W = typename onto::W;
      return onto::template slot<P, true>(value_in_units<W, unit_of<A>>(a) * value_in_units<W, unit_of<B>>(b));
    }
  };

  // A quotient A/B (b ≠ 0) onto an anchored L: the value index (a·Num)/(b·Den) of two counts, one rounded division.
  // ok when the dividend fits four limbs and the divisor one.
  template <num_like L, num_like A, num_like B, policy_flag P>
  struct quotient_count
  {
    static constexpr bool grids = []
    {
      if constexpr (count_target<L, P> && counts_in_units<A> && counts_in_units<B>)
        return anchored<L>;
      else
        return false;
    }();
    // The unit of the quotient's counts, in notches of L.
    static constexpr grid_number scale = []
    {
      if constexpr (grids)
        return unit_of<A> / (unit_of<B> * notch_of<L>);
      else
        return grid_number{1};
    }();
    template <num_like X>
    static consteval grid_int most()
    {
      if constexpr (grids)
        return grid_numerator(abs_bound<X> / unit_of<X>);
      else
        return grid_int{0};
    }
    static constexpr grid_int dividend = most<A>() * grid_numerator(scale);
    static constexpr grid_int divisor  = most<B>() * grid_denominator(scale);
    static constexpr int      bits     = signed_value_bits({-dividend, dividend, -dividend - slot_base<L>,
                                                            dividend - slot_base<L>, grid_numerator(scale)});
    static constexpr bool     ok       = grids && bits < 256 && divisor.bit_width() <= 63;
    using W                            = work_int_t<ok ? bits : 0>;

    [[gnu::always_inline]] static constexpr lattice_slot slot(const A& a, const B& b) noexcept
      requires ok
    {
      const W            n{value_in_units<W, unit_of<A>>(a) * static_cast<W>(grid_numerator(scale))};
      const std::int64_t d{value_in_units<std::int64_t, unit_of<B>>(b)
                           * static_cast<std::int64_t>(grid_denominator(scale))};
      // On the magnitudes, truncated and then rounded away from zero or not.
      const bool          neg{(n < W{0}) != (d < 0)};
      const std::uint64_t ud{d < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(d) : static_cast<std::uint64_t>(d)};
      W                   q;
      std::uint64_t       r;
      if constexpr (std::integral<W>)
      {
        const std::uint64_t un{n < 0 ? std::uint64_t{0} - static_cast<std::uint64_t>(n)
                                     : static_cast<std::uint64_t>(n)};
        q = static_cast<W>(un / ud);
        r = un % ud;
      }
      else
      {
        constexpr std::size_t K{sizeof(W) / sizeof(std::uint64_t)};
        const auto            qr{divmod_small<K>(static_cast<wide_uint<K>>(n.negative() ? -n : n), ud)};
        q = static_cast<W>(qr.Quotient);
        r = qr.Remainder;
      }
      if constexpr (has_flag(P, snap))
      {
        constexpr round_mode mode{rounding_of(P)};
        if (rounds_away(mode, neg, classify_remainder(mode, r, ud), (static_cast<std::uint64_t>(q) & 1) != 0))
          q += W{1};
      }
      else if (r != 0)
        return {0, lattice_status::unhandled};
      return slot_in_range<L, P>((neg ? -q : q) - static_cast<W>(slot_base<L>));
    }
  };
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_COUNT_SLOT_HPP
