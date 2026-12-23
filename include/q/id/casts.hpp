// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_CASTS_HPP
#define LIBQ_ID_CASTS_HPP

#include <q/id/detail/config.hpp>

#include <q/id/compare.hpp> // the num type and its comparisons

// exact_cast<B>(v): v stored into B exactly, or an error, whatever B's policy. (Other one-time stores: B{v, clamp}.)
namespace q
{
  // B itself where the grids prove that every v fits, else a std::expected<B,
  // error> with overflow (out of the interval) or rounding_error (off the notch).
  template <num_like B, detail::numeric A>
    requires detail::may_store<id<key{grid_of<B>}>, A>
  [[nodiscard]] constexpr auto exact_cast(A value)
  {
    if constexpr (detail::values_in_range<B, A, detail::none>() && detail::values_on_lattice<B, A>())
      return detail::stored<B, policy_of<B> | detail::snap>(value);
    else
    {
      using result = std::expected<B, error>;
      // The exact store first; the failure is named afterwards, off the common path.
      using strict = id<key{grid_of<B>}>;
      if constexpr (requires { strict::try_make(value); })
      {
        if (const auto r = strict::try_make(value)) [[likely]]
          return result{B::from_raw(r->raw(), unsafe)};
        if constexpr (std::floating_point<A>)
          if (!detail::is_finite(value))
            return result{std::unexpect, error::not_finite};
        return result{std::unexpect, conversion_overflows<B>(value) ? error::overflow : error::rounding_error};
      }
      if constexpr (std::floating_point<A>)
        if (!detail::is_finite(value))
          return result{std::unexpect, error::not_finite};
      if (conversion_overflows<B>(value))
        return result{std::unexpect, error::overflow};
      if (conversion_rounds<B>(value))
        return result{std::unexpect, error::rounding_error};
      return result{detail::stored<B, policy_of<B> | detail::snap>(value)}; // both checks passed: exact
    }
  }
  template <num_like B, num_like A>
    requires(!detail::may_store<id<key{grid_of<B>}>, A>)
  void exact_cast(const A&) = delete (LIBQ_WHY_never);
} // namespace q

#endif // LIBQ_ID_CASTS_HPP
