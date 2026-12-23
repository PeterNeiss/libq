// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The keys of the units' tag types, and the tag types declared: what <q/fwd.hpp> names of the units.
// A key here is only a type; a unit's or a reference's text is read by the units headers
// (units/detail/unit_key.hpp), so unit_t<"km/h"> needs <q/units/core.hpp>.
#ifndef LIBQ_UNITS_DETAIL_KEYS_HPP
#define LIBQ_UNITS_DETAIL_KEYS_HPP

#include <q/id/detail/config.hpp>

#include <cstddef>
#include <string_view>

namespace q
{
  struct unit_def;
  struct kind_def;
  struct origin_def;

  struct unit_key;
  namespace detail
  {
    struct reference_key;
    // A unit's text as its key, as written: no reading (units/detail/unit_key.hpp writes and reads the text).
    consteval unit_key written_unit_key(std::string_view text);
    // Any spelling of a unit, read and written back as its canonical text.
    consteval unit_key canonical_unit_key(std::string_view text);
    // A reference's text as its key, as written: no reading (units/detail/unit_key.hpp writes and reads it).
    consteval reference_key written_reference_key(std::string_view text);
    // Any spelling of a reference, read and written back as its canonical text.
    consteval reference_key canonical_reference_key(std::string_view text);
  } // namespace detail

  // unit_key: the template argument of a unit's type, the unit's canonical text (units/detail/unit_key.hpp): its
  // symbols with powers, ASCII where a unit has an ASCII symbol, a scale in brackets, 1 for the unit one (km/h,
  // kg*m^2/s^2, [1/381*ft], [-1*e1*e2], 1). So a unit's type reads as it is written,
  // q::unit_t<q::unit_key{"km/h"}>, and every spelling of a unit is one type: unit_t<"km / h"> is unit_t<"km/h">.
  struct unit_key
  {
    char Text[256]{};

    template <std::size_t N>
    consteval unit_key(const char (&text)[N]) : unit_key{detail::canonical_unit_key({text, N - 1})} {}

    [[nodiscard]] constexpr std::string_view view() const { return Text; }
    friend constexpr bool operator==(const unit_key&, const unit_key&) = default;

  private:
    consteval unit_key() = default;
    friend consteval unit_key detail::written_unit_key(std::string_view text);
  };

  namespace detail
  {
    // reference_key: the template argument of a reference tag's type (isq::height[si::metre]), the reference's
    // canonical text as an id's key spells that part: the unit in brackets, then the kind in braces when it is not
    // the unit's own ([m]{height}, [m*s]{any duration*length}, [J]{none}). So the type reads as it is written,
    // q::reference_t<q::detail::reference_key{"[m]{height}"}>, and reference_t<"[m]{height}"> names it.
    struct reference_key
    {
      char Text[512]{};

      template <std::size_t N>
      consteval reference_key(const char (&text)[N]) : reference_key{detail::canonical_reference_key({text, N - 1})} {}

      [[nodiscard]] constexpr std::string_view view() const { return Text; }
      friend constexpr bool operator==(const reference_key&, const reference_key&) = default;

    private:
      consteval reference_key() = default;
      friend consteval reference_key detail::written_reference_key(std::string_view text);
    };
  } // namespace detail

  // The tags (units/detail/algebra.hpp): a unit (si::metre), a reference (isq::height[si::metre]), a quantity
  // kind (isq::length) and a point origin (si::ice_point).
  template <unit_key Key>
  struct unit_t;
  template <detail::reference_key Key>
  struct reference_t;
  template <const kind_def* S>
  struct kind_t;
  template <const origin_def* O>
  struct origin_t;
} // namespace q

#endif // LIBQ_UNITS_DETAIL_KEYS_HPP
