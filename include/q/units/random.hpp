// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Opt-in: uniform sampling of quantities and points, as id/random.hpp is for nums.
// `uniform<Q>(rng)` draws Q's number uniformly from its grid's slots, in Q's unit.
// Brings <random> through id/random.hpp; units.hpp alone does not.
#ifndef LIBQ_UNITS_RANDOM_HPP
#define LIBQ_UNITS_RANDOM_HPP

#include <q/id/detail/config.hpp>

#include <q/id/random.hpp>
#include <q/units/core.hpp>

#include <random>

namespace q
{
  template <class Q, std::uniform_random_bit_generator G>
    requires quantity_like<Q>
  [[nodiscard]] Q uniform(G& g)
  {
    return detail::quantity_access::make<Q>(q::uniform<typename Q::rep>(g));
  }
  // A point: its quantity from its origin drawn.
  template <class P, std::uniform_random_bit_generator G>
    requires point_like<P>
  [[nodiscard]] P uniform(G& g)
  {
    return P{q::uniform<typename P::quantity_type>(g)};
  }
} // namespace q

#endif // LIBQ_UNITS_RANDOM_HPP
