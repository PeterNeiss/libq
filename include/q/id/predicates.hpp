// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_PREDICATES_HPP
#define LIBQ_ID_PREDICATES_HPP

#include <q/id/detail/config.hpp>

#include <q/id/generic.hpp>
#include <q/id/grid.hpp>
#include <q/id/detail/call_policy.hpp>
#include <q/id/detail/wide_value.hpp>

// Tests before a construction that might fail; nothing is stored:
//   conversion_overflows<B>(v)   v falls outside B's interval.
//   conversion_rounds<B>(v)      v is in range but off the notch.
//   conversion_loses<B>(v)       either of the two.
namespace q
{
  namespace detail
  {
    // A double the 64-bit paths cannot take exactly: |d| ≥ 2^64, or finer than 2^-62 (as_rational would truncate it).
    constexpr bool past_rational(double d) noexcept { return past_64_bits(d) || !abs_fraction_exact(d); }

    // What converting the exact value x into B does: overflow (out of range, and B's rounding does not bring it in)
    // and rounding (in range off the grid, or brought in by B's rounding). For values past the 64-bit paths.
    struct lossy_result
    {
      bool Overflows;
      bool Rounds;
    };
    template <num_like B, std::size_t K>
    constexpr lossy_result exact_lossy(const wide_rational<K>& x) noexcept
    {
      constexpr std::size_t   KK{std::max(K, exact_limbs<B>)};
      const wide_rational<KK> v{x};
      const bool              in{!(v < exact_of<KK>(lower_of<B>)) && !(exact_of<KK>(upper_of<B>) < v)};
      if constexpr (notched<B>)
      {
        const auto j{exact_index<B, rounding_for<B, call_policy<>>>(v)};
        if (in)
          return {false, !j.Exact};
        if constexpr (!rounds_before_range_check<B, call_policy<>>)
          return {true, false};
        else
        {
          using I = std::remove_cvref_t<decltype(j.Index)>;
          const bool fits{!j.Index.negative() && !(static_cast<I>(grid_of<B>.step_count()) < j.Index)};
          return {!fits, fits};
        }
      }
      else
      {
        constexpr bool bounded{grid_of<B>.MaxDenominator != 0};
        if (in)
        {
          if constexpr (bounded)
            return {false, static_cast<wide_sint<KK>>(grid_numerator(grid_of<B>.MaxDenominator)) < reduced(v).Den};
          else
            return {false, false}; // a point
        }
        if constexpr (!rounds_before_range_check<B, call_policy<>>)
          return {true, false};
        else
        {
          const wide_rational<KK> r{round_to_bound<B, call_policy<>>(v)};
          const bool              fits{!(r < exact_of<KK>(lower_of<B>)) && !(exact_of<KK>(upper_of<B>) < r)};
          return {!fits, fits};
        }
      }
    }

    // B past the 64-bit paths, or a value of A that is: these take the exact path.
    template <num_like B>
    inline constexpr bool exact_grid_only = wide_grid_numbers<B> || fraction_storage<B>;
    template <typename A>
    concept wide_num = num_like<A> && wide_valued<A>;
    template <num_like B, numeric A>
    inline constexpr bool exact_path_only = exact_grid_only<B> || wide_num<A> || wide_builtin<A>;

    // exact_lossy for a value, when the 64-bit paths cannot take it.
    template <num_like B, numeric A>
    constexpr std::optional<lossy_result> exact_lossy_of(A value) noexcept
    {
      if constexpr (wide_float<A>)
      {
        // A long double that is no double has bits the 64-bit paths drop.
        const double d{static_cast<double>(value)};
        if (static_cast<A>(d) != value)
          return exact_lossy<B>(exact_of_long_double<B>(value));
        if (exact_grid_only<B> || past_rational(d))
          return exact_lossy<B>(exact_of_double<B>(d));
      }
      else if constexpr (std::floating_point<A>)
      {
        if (exact_grid_only<B> || past_rational(static_cast<double>(value)))
          return exact_lossy<B>(exact_of_double<B>(static_cast<double>(value)));
      }
      else if constexpr (wide_num<A> || wide_builtin<A>)
        return exact_lossy<B>(exact_of(value));
      else if constexpr (exact_grid_only<B>)
        return exact_lossy<B>(exact_of(as_rational(value)));
      return std::nullopt;
    }

    // An integer source on a grid within int64 whose policy cannot round a value past a limit back in:
    // in range exactly between the limits' integer ceiling and floor, two compares.
    template <num_like B, typename A>
    inline constexpr bool integer_range_test = []
    {
      if constexpr (!std::integral<A> || wide_builtin<A> || exact_grid_only<B> || !values_fit_int64<B>)
        return false;
      else
        return !rounds_before_range_check<B, call_policy<>>
            || (abs_den(lower64<B>.Den) == 1 && abs_den(upper64<B>.Den) == 1);
    }();
    template <num_like B>
    inline constexpr std::int64_t integer_floor_of_upper = floor(upper64<B>);
    template <num_like B>
    inline constexpr std::int64_t integer_ceil_of_lower = ceil(lower64<B>);

    // Whether value overflows B (Rounds false) or rounds into it. The two exclude each other: a non-finite double
    // overflows, and a value out of range rounds only when B's rounding brings it in, since rounding comes first.
    template <bool Rounds, num_like B, numeric A>
    constexpr bool conversion_loss(A value) noexcept
    {
      if constexpr (std::floating_point<A>)
        if (!is_finite(value))
          return !Rounds; // NaN / ±inf fit no grid (and must not raise here)
      if constexpr (integer_range_test<B, A> && (!Rounds || lattice_codec<B>.Ok))
      {
        // Two compares; an integer in range rounds when the slot offset (v·K − M)/S is not whole
        // (on a Q format, S = 1, it is).
        const bool out{std::cmp_less(value, integer_ceil_of_lower<B>)
                       || std::cmp_greater(value, integer_floor_of_upper<B>)};
        if constexpr (!Rounds)
          return out;
        else
        {
          if (out) [[unlikely]]
            return false;
          constexpr auto c{lattice_codec<B>};
          return (static_cast<std::int64_t>(value) * c.K - c.M) % c.S != 0;
        }
      }
      // The 64-bit paths below do not compile for a grid (or value) past them.
      else if constexpr (exact_path_only<B, A>)
      {
        const lossy_result e{*exact_lossy_of<B>(value)};
        return Rounds ? e.Rounds : e.Overflows;
      }
      else
      {
        if (const auto e = exact_lossy_of<B>(value)) [[unlikely]]
          return Rounds ? e->Rounds : e->Overflows;
        const rational r{as_rational(value)};
        if (!includes(interval_of<B>, r))
          return round_into_range<B, call_policy<>>(r).Ok == Rounds;
        if constexpr (!Rounds)
          return false;
        else if constexpr (!notched<B>)
        {
          // A point: nothing to miss. Continuous: a denominator past the bound is off the grid.
          if constexpr (grid_of<B>.MaxDenominator == 0)
            return false;
          else
            return abs_den(r.Den) > to_rational(grid_of<B>.MaxDenominator).Num;
        }
        else
        {
          // In range: it rounds iff (value − Lower)/Notch is no integer.
          if (const auto d = try_sub(r, lower64<B>))
            if (const auto q = try_div(*d, notch64<B>))
              return abs_den(q->Den) != 1;
          return !exact_index<B, round_mode::floor>(exact_of(r)).Exact;
        }
      }
    }
  } // namespace detail

  template <num_like B, detail::numeric A>
  [[nodiscard]] constexpr bool conversion_overflows(A value) noexcept
  {
    return detail::conversion_loss<false, B>(value);
  }

  template <num_like B, detail::numeric A>
  [[nodiscard]] constexpr bool conversion_rounds(A value) noexcept
  {
    return detail::conversion_loss<true, B>(value);
  }

  template <num_like B, detail::numeric A>
  [[nodiscard]] constexpr bool conversion_loses(A value) noexcept
  {
    return conversion_overflows<B>(value) || conversion_rounds<B>(value);
  }
} // namespace q

#endif // LIBQ_ID_PREDICATES_HPP
