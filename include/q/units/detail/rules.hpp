// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// What units, kinds and origins make of an operation: which conversions, sums and products there are, and in what unit.
// Plain functions on references as values, each rule once: id asks them while compiling (a variable keeps the answer
// for each pair of types), dynid at run time. They know nothing of the numbers.
// Internal: include <q/units.hpp> or <q/units/core.hpp>.
#ifndef LIBQ_UNITS_DETAIL_RULES_HPP
#define LIBQ_UNITS_DETAIL_RULES_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/algebra.hpp>

#include <algorithm>

namespace q::detail
{
  // Why an operation on two units does not exist: other dimensions (blades: that differ in basis vectors only),
  // kinds or absolute origins, or a factor of π, which no grid holds.
  enum class unit_error : unsigned char { none, dimensions, blades, kinds, origins, pi };

  // ---- Units ----

  constexpr bool same_dimension(const unit_value& a, const unit_value& b)
  {
    return exponents_of(a).view() == exponents_of(b).view();
  }

  // A value in one unit times Factor is the value in the other. (With `pi` the factor holds a power of it.)
  struct unit_conversion
  {
    unit_error Why{unit_error::none};
    magnitude  Factor{};
  };
  constexpr unit_conversion conversion_of(const unit_value& from, const unit_value& to)
  {
    if (from == to)
      return {};
    if (!same_dimension(from, to))
      return {unit_error::dimensions, {}};
    const magnitude f{magnitude_of(from) / magnitude_of(to)};
    return {f.Pi == 0 ? unit_error::none : unit_error::pi, f};
  }
  template <unit_value From, unit_value To>
  inline constexpr unit_conversion conversion_v = conversion_of(From, To);

  // A fixed order of units: fewer atoms first, then by symbol and exponent.
  constexpr bool unit_before(const unit_value& a, const unit_value& b)
  {
    if (a.size() != b.size())
      return a.size() < b.size();
    return std::lexicographical_compare(
      a.Atoms, a.Atoms + a.size(), b.Atoms, b.Atoms + b.size(),
      [](const unit_atom& x, const unit_atom& y)
      {
        if (atom_before(x, y) || atom_before(y, x))
          return atom_before(x, y);
        return x.Exp < y.Exp;
      });
  }

  // The common unit of a sum, the same whichever operand comes first: the smaller unit when it divides the other
  // (km + m → m), else the smaller unit scaled to the gcd of the magnitudes (ft + m → [1/381 ft]);
  // of two spellings of one size, the shorter (J + N m → J).
  // A magnitude may carry a sign (e₃₁ := e₃e₁ is -1 of the canonical e₁e₃): sizes compare without it.
  constexpr unit_value common_unit(const unit_value& a, const unit_value& b)
  {
    if (a == b)
      return a;
    const magnitude   ma{magnitude_of(a)}, mb{magnitude_of(b)};
    const grid_number sa{abs(ma.Ratio)}, sb{abs(mb.Ratio)};
    if (ma.Pi == mb.Pi && sa == sb) // one size, two spellings (J, N m): the shorter, then by symbol
      return unit_before(b, a) ? b : a;
    if (ma.Pi != mb.Pi)
      q::detail::constexpr_error<
        "units: no common unit of a pi multiple and a rational one - convert one side with value_cast first">();
    const grid_number g{gcd(sa, sb)};
    if (g == sa)
      return a;
    if (g == sb)
      return b;
    const bool a_smaller{sa < sb};
    unit_value u{a_smaller ? a : b};
    u.Scale = u.Scale * magnitude{grid_number::div(g, a_smaller ? sa : sb)};
    return u;
  }

  // ---- Kinds ----

  // Which kind facts a reference carries.
  constexpr bool is_generic(const reference& r) { return !has(r.kind()) && r.derived().Size == 0; }

  // Whether a reference's quantity may convert implicitly to a named kind `to`.
  constexpr bool derived_converts_to(const reference& from, const kind_def* to)
  {
    if (to->Distinct && !from.kind_of())
      return false;
    // Any quantity of the dimension names a kind root: m/s → speed, N·m → energy.
    if (!has(to->Parent) && !to->Distinct)
      return true;
    if (from.kind_of())
      return derived_converts_to(reference{&kind_def::none, false, from.derived(), from.unit()}, kind_root(to))
             || recipe_matches(from.derived(), recipe_of(kind_root(to)));
    return to->Recipe.Size > 0 && recipe_matches(from.derived(), to->Recipe);
  }

  // Implicit conversion between the kinds of two references of one dimension.
  constexpr bool kind_converts(const reference& from, const reference& to)
  {
    if (is_generic(to)) // a dimension's quantity takes any of its kinds but a Distinct one
      return !has(from.kind()) || !kind_root(from.kind())->Distinct;
    if (is_generic(from))
      return !has(to.kind()) || !kind_root(to.kind())->Distinct;
    if (!has(to.kind())) // a derived target: the source's recipe, by kind
    {
      const recipe have{has(from.kind()) ? recipe_of(from.kind()) : from.derived()};
      return recipe_by_kind(have) == recipe_by_kind(to.derived());
    }
    if (!has(from.kind()))
      return derived_converts_to(from, to.kind_of() ? kind_root(to.kind()) : to.kind());
    if (to.kind_of() || from.kind_of()) // a unit's kind takes and gives any kind of that kind
      return same(kind_root(from.kind()), kind_root(to.kind()));
    return is_within_kind_ancestor(from.kind(), to.kind());
  }

  // ---- References ----

  // Whether a quantity of `from` converts implicitly to `to`: an exact factor, and a kind that converts.
  constexpr bool converts(const reference& from, const reference& to)
  {
    return from == to
        || (conversion_of(from.unit(), to.unit()).Why == unit_error::none && kind_converts(from, to));
  }
  template <reference From, reference To>
  inline constexpr bool implicit_v = converts(From, To);

  // A dimensionless quantity that is a plain number: no distinct kind (an angle), and an exact factor to unit one.
  constexpr bool number_like(const reference& r)
  {
    return conversion_of(r.unit(), unit_value{}).Why == unit_error::none
        && (!has(r.kind()) || !kind_root(r.kind())->Distinct);
  }
  template <reference R>
  inline constexpr bool number_like_v = number_like(R);

  // Explicit conversion (kind_cast): any kind of the same dimension, but not across Distinct kinds.
  constexpr unit_error kind_cast_error(const reference& from, const kind_def* to)
  {
    if (!(to->Dim == exponents_of(from.unit()).view()))
      return unit_error::dimensions;
    if (!has(from.kind()))
      return unit_error::none;
    const kind_def *const a{kind_root(from.kind())}, *const b{kind_root(to)};
    return same(a, b) || !(a->Distinct || b->Distinct) ? unit_error::none : unit_error::kinds;
  }

  // The kind part of a sum's reference; ok = false when the two cannot add.
  struct kind_result
  {
    bool      Ok{false};
    reference R{};
  };

  constexpr kind_result common_kind(const reference& a, const reference& b)
  {
    if (same(a.kind(), b.kind()) && a.kind_of() == b.kind_of() && a.derived() == b.derived())
      return {true, a};
    if (kind_converts(a, b) && !kind_converts(b, a))
      return {true, b};
    if (kind_converts(b, a) && !kind_converts(a, b))
      return {true, a};
    if (has(a.kind()) && has(b.kind()))
    {
      if (a.kind_of() && b.kind_of() && same(kind_root(a.kind()), kind_root(b.kind())))
        return {true, reference{kind_root(a.kind()), true, {}, a.unit()}};
      // A unit's kind and a named kind of it.
      if (a.kind_of() != b.kind_of() && same(kind_root(a.kind()), kind_root(b.kind())))
        return {true, a.kind_of() ? b : a};
      // The nearest common ancestor within one kind.
      for (const kind_def* s = a.kind();; s = s->Parent)
      {
        if (is_within_kind_ancestor(b.kind(), s))
          return {true, reference{s, false, {}, a.unit()}};
        if (s->Distinct || !has(s->Parent))
          break;
      }
      return {};
    }
    if (kind_converts(a, b) && kind_converts(b, a)) // e.g. two recipes of one kind
      return {true, reference::generic(a.unit())};
    return {};
  }

  // What two quantities add, subtract or compare in: their common unit and kind.
  struct unit_sum
  {
    unit_error Why{unit_error::none};
    reference  Ref{};
  };
  constexpr unit_sum sum_of(const reference& a, const reference& b)
  {
    if (a == b)
      return {unit_error::none, a};
    const exponents da = exponents_of(a.unit()), db = exponents_of(b.unit());
    if (!(da.view() == db.view()))
      return {same_outside_blade(da.view(), db.view()) ? unit_error::blades : unit_error::dimensions, {}};
    const kind_result k{common_kind(a, b)};
    if (!k.Ok)
      return {unit_error::kinds, {}};
    if (magnitude_of(a.unit()).Pi != magnitude_of(b.unit()).Pi)
      return {unit_error::pi, {}};
    return {unit_error::none, k.R.with_unit(common_unit(a.unit(), b.unit()))};
  }
  template <reference A, reference B>
  inline constexpr unit_sum sum_v = sum_of(A, B);

  // The kind part of a product: named factors multiply into a recipe.
  constexpr reference kind_product(const reference& a, const reference& b, int sign, const unit_value& u)
  {
    const auto empty = [](const reference& r)
    {
      return !has(r.kind()) && r.kind_of() && r.derived().Size == 0;
    };
    if ((is_generic(a) && !empty(a)) || (is_generic(b) && !empty(b)))
      return reference::generic(u);
    const auto factors = [](const reference& r)
    {
      if (!has(r.kind()))
        return r.derived();
      recipe f{};
      recipe_add(f, r.kind_of() ? kind_root(r.kind()) : r.kind(), 1);
      return f;
    };
    recipe f{factors(a)};
    if (!recipe_merge(f, factors(b), sign) || f.Size == 0) // too many factors, or a pure ratio
      return reference::generic(u);
    const bool kind_of{(a.kind_of() || empty(a)) && (b.kind_of() || empty(b))};
    if (f.Size == 1 && f.F[0].Exp == 1)
      return reference{f.F[0].Kind, kind_of, {}, u};
    return reference{&kind_def::none, kind_of, f, u};
  }
  // The reference of a·b (sign 1) or a/b (sign -1).
  constexpr reference product_of(const reference& a, const reference& b, int sign)
  {
    return kind_product(a, b, sign, unit_mul(a.unit(), b.unit(), sign));
  }
  template <reference A, reference B, int Sign>
  inline constexpr reference product_v = product_of(A, B, Sign);

  // r with the sign of its scale dropped.
  constexpr reference unsigned_reference(const reference& r)
  {
    unit_value u{r.unit()};
    u.Scale.Ratio = abs(u.Scale.Ratio);
    return r.with_unit(u);
  }

  // ---- Origins ----

  // A point's number in unit u, counted from origin `from`, plus By is the number counted from `to`:
  // (offset(from) − offset(to)) / mag(u).
  struct origin_shift
  {
    unit_error  Why{unit_error::none};
    grid_number By{0};
  };
  constexpr origin_shift shift_of(origin_ref from, origin_ref to, const unit_value& u)
  {
    if (!same(absolute_of(from), absolute_of(to)))
      return {unit_error::origins, {}};
    const grid_number apart{grid_number::sub(offset_of(from), offset_of(to))};
    if (apart == grid_number{0}) // (in any unit, one with a factor of π too: headings in degrees subtract)
      return {};
    const magnitude m{magnitude_of(u)};
    if (m.Pi != 0)
      return {unit_error::pi, {}};
    return {unit_error::none, grid_number::div(apart, m.Ratio)};
  }
  template <origin_ref From, origin_ref To, unit_value U>
  inline constexpr origin_shift shift_v = shift_of(From, To, U);
} // namespace q::detail

#endif // LIBQ_UNITS_DETAIL_RULES_HPP
