// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// What a type's numbers mean, as a value: nothing, a unit, or a point's distance from an origin.
// And what an operator or a store makes of two such meanings, by the rules of units/detail/rules.hpp:
// for dynid, whose types are read at run time.
// Internal: include <q/dynid.hpp>.
#ifndef LIBQ_UNITS_DETAIL_MEANING_HPP
#define LIBQ_UNITS_DETAIL_MEANING_HPP

#include <q/id/detail/config.hpp>

#include <q/units/core.hpp>

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <expected>

namespace q::detail
{
  // What a type's numbers count: nothing (a number), a unit, or a point's distance from an origin in a unit.
  struct unit_meaning
  {
    reference  Ref{};
    origin_ref Origin{&origin_def::none};
    bool       Quantity{false};
    bool       Point{false}; // then Quantity too
  };

  // What an operator does with the numbers.
  enum class arith_op : unsigned char { add, sub, mul, div, mod };

  // A quantity that is a plain number: it meets numbers, in unit one.
  constexpr bool number_like_meaning(const unit_meaning& m) { return m.Quantity && !m.Point && number_like(m.Ref); }

  // a·b^sign, where a unit holds it: at most 6 factors, and exponents far below a dimension's ±127.
  constexpr bool unit_product(unit_value& a, const unit_value& b, int sign)
  {
    for (std::int8_t i = 0; i < b.size(); ++i)
    {
      unit_atom t{b.Atoms[i]};
      t.Exp = static_cast<std::int8_t>(t.Exp * sign);
      const auto same_atom = [&](const unit_atom& x) { return same(x.U, t.U) && x.Prefix == t.Prefix; };
      const auto* const at{std::find_if(a.Atoms, a.Atoms + a.size(), same_atom)};
      if (at == a.Atoms + a.size() ? a.size() == static_cast<std::int8_t>(max_unit_atoms)
                                   : std::abs(at->Exp + t.Exp) > max_dimension_exponents)
        return false;
      unit_add(a, t);
    }
    int total{std::abs(a.Scale.Pi) + std::abs(b.Scale.Pi)};
    for (std::int8_t i = 0; i < a.size(); ++i)
    {
      const unit_atom& t{a.Atoms[i]};
      total += std::abs(t.U->Mag.Pi * t.Exp);
      for (std::size_t j = 0; j < t.U->Dim.Size; ++j)
        total += std::abs(t.U->Dim.Exp[j] * t.Exp);
    }
    if (total > max_dimension_exponents)
      return false;
    a.Scale = sign > 0 ? a.Scale * b.Scale : a.Scale / b.Scale;
    return true;
  }
  constexpr bool small_exponents(const reference& r)
  {
    return std::ranges::all_of(r.derived().F, [](const kind_factor& f) { return std::abs(f.Exp) <= 60; });
  }

  // Two operands that add, subtract or compare: how each value comes into the common unit, and what the result means.
  struct meaning_sum
  {
    error       Code{};
    unit_meaning Meaning;
    grid_number FA{1}, SA{}, FB{1}, SB{};
  };
  constexpr meaning_sum sum_meaning(unit_meaning a, unit_meaning b, arith_op op, bool compare)
  {
    meaning_sum    r;
    const auto fail = [&]
    {
      r.Code = error::incompatible_unit;
      return r;
    };
    if (!a.Quantity && !b.Quantity)
      return r;
    const auto one = [] { return unit_meaning{reference::generic(unit_value{}), &origin_def::none, true, false}; };
    if (!a.Quantity || !b.Quantity) // a number meets a quantity that is one
    {
      if (!number_like_meaning(a.Quantity ? a : b))
        return fail();
      (a.Quantity ? b : a) = one();
    }
    if (a.Point && b.Point) // the second counted from the first's origin
    {
      if (!compare && op != arith_op::sub)
        return fail();
      const origin_shift s{shift_of(b.Origin, a.Origin, b.Ref.unit())};
      if (s.Why != unit_error::none)
        return fail();
      r.SB = s.By;
    }
    else if (a.Point || b.Point) // the quantity in the point's unit
    {
      if (compare || op == arith_op::mod || (op == arith_op::sub && b.Point))
        return fail();
      unit_meaning&       q{a.Point ? b : a};
      const unit_meaning& p{a.Point ? a : b};
      const unit_conversion c{conversion_of(q.Ref.unit(), p.Ref.unit())};
      if (c.Why != unit_error::none)
        return fail();
      (a.Point ? r.FB : r.FA) = c.Factor.Ratio;
      q.Ref                   = q.Ref.with_unit(p.Ref.unit());
      r.Meaning.Point         = true;
      r.Meaning.Origin        = p.Origin;
    }
    const unit_sum s{sum_of(a.Ref, b.Ref)};
    if (s.Why != unit_error::none)
      return fail();
    const grid_number fa{conversion_of(a.Ref.unit(), s.Ref.unit()).Factor.Ratio};
    const grid_number fb{conversion_of(b.Ref.unit(), s.Ref.unit()).Factor.Ratio};
    r.FA               = grid_number::mul(r.FA, fa);
    r.FB               = grid_number::mul(r.FB, fb);
    r.SB               = grid_number::mul(r.SB, fb);
    r.Meaning.Ref      = s.Ref;
    r.Meaning.Quantity = true;
    return r;
  }

  // A value of a, as a store into b takes it: units of one dimension, a kind that converts, one absolute origin.
  // (any_kind: read out in a unit, whatever the kind.)
  constexpr meaning_sum conversion_meaning(const unit_meaning& a, const unit_meaning& b, bool any_kind = false)
  {
    meaning_sum    r;
    const auto fail = [&]
    {
      r.Code = error::incompatible_unit;
      return r;
    };
    if (a.Point != b.Point)
      return fail();
    if (!a.Quantity && !b.Quantity)
      return r;
    if (!b.Quantity && number_like_meaning(a))
    {
      r.FA = conversion_of(a.Ref.unit(), unit_value{}).Factor.Ratio;
      return r;
    }
    if (!a.Quantity || !b.Quantity || !(any_kind || kind_converts(a.Ref, b.Ref)))
      return fail();
    const unit_conversion c{conversion_of(a.Ref.unit(), b.Ref.unit())};
    if (c.Why != unit_error::none)
      return fail();
    r.FA = c.Factor.Ratio;
    if (a.Point)
    {
      const origin_shift s{shift_of(a.Origin, b.Origin, b.Ref.unit())};
      if (s.Why != unit_error::none)
        return fail();
      r.SA = s.By;
    }
    return r;
  }

  // The meaning of a·b or a/b: the units multiply, the kinds too.
  constexpr std::expected<unit_meaning, error> product_meaning(const unit_meaning& a, const unit_meaning& b, int sign)
  {
    if (!a.Quantity && !b.Quantity)
      return unit_meaning{};
    if (a.Point || b.Point)
      return std::unexpected{error::incompatible_unit};
    if (!b.Quantity)
      return a;
    if (!a.Quantity && sign > 0)
      return b;
    const reference one{reference::empty_product()}, &ra{a.Quantity ? a.Ref : one};
    unit_value      u{ra.unit()};
    if (!unit_product(u, b.Ref.unit(), sign) || !small_exponents(ra) || !small_exponents(b.Ref))
      return std::unexpected{error::incompatible_unit};
    unit_meaning m;
    m.Ref      = kind_product(ra, b.Ref, sign, u);
    m.Quantity = true;
    return m;
  }
} // namespace q::detail

#endif // LIBQ_UNITS_DETAIL_MEANING_HPP
