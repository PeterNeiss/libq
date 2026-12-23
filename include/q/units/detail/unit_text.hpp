// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A quantity read from text with its unit: the units its text names (units/detail/unit_grammar.hpp), and the exact
// factor (for a point also the shift) from that unit into a quantity's.
// Internal: include <q/units/io.hpp>.
#ifndef LIBQ_UNITS_DETAIL_UNIT_TEXT_HPP
#define LIBQ_UNITS_DETAIL_UNIT_TEXT_HPP

#include <q/id/detail/config.hpp>

#include <q/units/core.hpp>
#include <q/units/detail/unit_grammar.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <meta>
#include <optional>
#include <string_view>
#include <vector>

namespace q::detail
{
  // A quantity's text split: the number up to the first space and the unit after it, or without a space the number
  // as far as its grammar reads and the unit against it (90°, 90deg). Spaces around the unit are dropped.
  struct quantity_text
  {
    std::string_view Number;
    std::string_view Unit;
  };
  constexpr quantity_text split_quantity_text(std::string_view t)
  {
    while (t.ends_with(' '))
      t.remove_suffix(1);
    const std::size_t space{t.find(' ')};
    const std::size_t i{space != std::string_view::npos ? space : number_text_end(t)};
    std::string_view  unit{t.substr(i)};
    while (unit.starts_with(' '))
      unit.remove_prefix(1);
    while (unit.ends_with(' '))
      unit.remove_suffix(1);
    return {t.substr(0, i), unit};
  }

  struct text_term
  {
    std::size_t Atom{0};
    std::int8_t Prefix{0};
    std::int8_t Exp{1};
  };

  // A unit's text, read: its symbols with prefixes and exponents, and a scale ([1/381 ft], [π rad]).
  struct read_unit_text
  {
    text_term                       Terms[max_unit_atoms]{};
    std::size_t                     Size{0};
    wide_rational<text_scale_limbs> Scale{1, 1};
    std::int8_t                     ScalePi{0};
    bool                            Scaled{false};
  };

  // ---- What each unit says, for a quantity (unit R.unit()) or a point (and its origin O) ----

  // The bits of a ratio's larger part (numerator or denominator).
  consteval int ratio_bits(const grid_number& r)
  {
    return std::max(grid_bits(grid_numerator(r)), grid_bits(grid_denominator(r)));
  }

  struct text_atom
  {
    const unit_def*  U{};
    std::int8_t      Prefix{0};
    grid_number      Ratio{1};        // its magnitude (without the prefix), against the coherent unit of its dimension
    std::int8_t      Pi{0};
    bool             KindOk{false};   // as a whole text: a quantity in it adds to one of the target's kind
    bool             OriginOk{false}; // a point: its origin (or the dimension's zero) shares the target's absolute one
    grid_number      Shift{0};        // a point: that origin into the target's, in the target's unit
  };

  // Where a word is looked up among the units of a set: the units by the last byte of their symbol and of their
  // ASCII one (a word names only a unit whose symbol ends it), and the shortest and longest text that names each
  // (names_unit's: each spelling of its prefix, µ, μ or u, before its ASCII symbol or its symbol). The same for every
  // target, so once per set.
  template <unit_set S>
  struct unit_set_names
  {
    static constexpr std::size_t last_of(std::string_view symbol) { return static_cast<unsigned char>(symbol.back()); }

    // The units that end in byte c are units_by_last[by_last_begin[c] .. by_last_begin[c + 1]), in the set's order
    // (a unit once for each of its two last bytes, once where they are one).
    static consteval std::array<std::size_t, 257> by_last_begin_of()
    {
      std::array<std::size_t, 257> b{};
      for (std::size_t a = 0; a < S.Size; ++a)
      {
        ++b[last_of(S.Units[a]->Utf8) + 1];
        if (last_of(S.Units[a]->ascii()) != last_of(S.Units[a]->Utf8))
          ++b[last_of(S.Units[a]->ascii()) + 1];
      }
      for (std::size_t c = 1; c < b.size(); ++c)
        b[c] += b[c - 1];
      return b;
    }
    static constexpr std::array<std::size_t, 257> by_last_begin = by_last_begin_of();
    static consteval std::array<std::size_t, by_last_begin[256]> units_by_last_of()
    {
      std::array<std::size_t, by_last_begin[256]> u{};
      std::array<std::size_t, 256>                 next{};
      std::ranges::copy(by_last_begin.begin(), by_last_begin.end() - 1, next.begin());
      for (std::size_t a = 0; a < S.Size; ++a)
      {
        u[next[last_of(S.Units[a]->Utf8)]++] = a;
        if (last_of(S.Units[a]->ascii()) != last_of(S.Units[a]->Utf8))
          u[next[last_of(S.Units[a]->ascii())]++] = a;
      }
      return u;
    }
    static constexpr std::array<std::size_t, by_last_begin[256]> units_by_last = units_by_last_of();

    static consteval std::array<std::size_t, S.Size> name_lengths_of(bool longest)
    {
      std::array<std::size_t, S.Size> n{};
      for (std::size_t a = 0; a < S.Size; ++a)
      {
        std::size_t lo{std::string_view::npos}, hi{0};
        const auto  spelled = [&](std::size_t prefix)
        {
          for (const std::size_t sym : {S.Units[a]->ascii().size(), S.Units[a]->Utf8.size()})
          {
            lo = std::min(lo, prefix + sym);
            hi = std::max(hi, prefix + sym);
          }
        };
        if (S.Prefixes[a] == 0)
          spelled(0);
        for (const text_prefix& x : text_prefixes)
          if (S.Prefixes[a] != 0 && x.Pow == S.Prefixes[a])
            spelled(x.Sym.size());
        n[a] = longest ? hi : lo;
      }
      return n;
    }
    static constexpr std::array<std::size_t, S.Size> shortest_name = name_lengths_of(false);
    static constexpr std::array<std::size_t, S.Size> longest_name  = name_lengths_of(true);
  };

  template <unit_set S, reference R, origin_ref O, bool Point>
  struct unit_text_facts
  {
    // The base dimensions of the target and of every unit: a dimension is a vector of exponents over them.
    static consteval std::vector<const base_dimension_def*> basis_of()
    {
      std::vector<const base_dimension_def*> b;
      const auto add = [&](const dimension& d)
      {
        for (std::size_t i = 0; i < d.Size; ++i)
          if (std::ranges::none_of(b, [&](const base_dimension_def* x) { return x->Name == d.Base[i]->Name; }))
            b.push_back(d.Base[i]);
      };
      add(dimension_of(R.unit()));
      for (std::size_t a = 0; a < S.Size; ++a)
        add(S.Units[a]->Dim);
      return b;
    }
    static constexpr std::size_t B     = basis_of().size();
    static constexpr auto        basis = std::define_static_array(basis_of());

    static consteval std::array<std::int8_t, B> exponents_of(const dimension& d)
    {
      std::array<std::int8_t, B> e{};
      for (std::size_t i = 0; i < d.Size; ++i)
        for (std::size_t j = 0; j < B; ++j)
          if (basis[j]->Name == d.Base[i]->Name)
            e[j] = d.Exp[i];
      return e;
    }
    static constexpr std::array<std::int8_t, B> target_dim = exponents_of(dimension_of(R.unit()));
    static constexpr magnitude                  target_mag = magnitude_of(R.unit());

    static consteval std::array<std::int8_t, S.Size * B> atom_dims_of()
    {
      std::array<std::int8_t, S.Size * B> e{};
      for (std::size_t a = 0; a < S.Size; ++a)
      {
        const auto x{exponents_of(S.Units[a]->Dim)};
        std::ranges::copy(x, e.begin() + static_cast<std::ptrdiff_t>(a * B));
      }
      return e;
    }
    static constexpr std::array<std::int8_t, S.Size * B> atom_dims = atom_dims_of();

    // A text in no single unit counts from the dimension's zero.
    static constexpr bool        implicit_origin_ok = !Point || (!has(absolute_of(O)) && target_mag.Pi == 0);
    static constexpr grid_number implicit_shift     = implicit_origin_ok && Point
                                                        ? (grid_number{0} - offset_of(O)) / target_mag.Ratio
                                                        : grid_number{0};

    static consteval text_atom atom_of(const unit_def* u, std::int8_t p)
    {
      static constexpr dimension target = dimension_of(R.unit()); // (once, not for every unit of the set)
      text_atom                  t{u, p, u->Mag.Ratio, u->Mag.Pi, false, false, grid_number{0}};
      // A unit of its own kind reads into that kind's line only (its ancestors or descendants), as a store does:
      // a dBm text (a power level) is no field level, although the two add.
      if (u->Dim == target)
        t.KindOk = common_kind(reference_of(unit_value{*u}), R).Ok
                && (!has(u->Kind) || !has(R.kind()) || is_within_kind_ancestor(u->Kind, R.kind())
                    || is_within_kind_ancestor(R.kind(), u->Kind));
      if constexpr (Point)
        if (target_mag.Pi == 0 && same(absolute_of(u->Origin), absolute_of(O)))
        {
          t.OriginOk = true;
          t.Shift    = (offset_of(u->Origin) - offset_of(O)) / target_mag.Ratio;
        }
      return t;
    }
    static consteval std::array<text_atom, S.Size> atoms_of()
    {
      std::array<text_atom, S.Size> t{};
      for (std::size_t a = 0; a < S.Size; ++a)
        t[a] = atom_of(S.Units[a], S.Prefixes[a]);
      return t;
    }
    static constexpr std::array<text_atom, S.Size> atoms = atoms_of();

    // The bits of each unit's ratio and of a point's shift into the target, for a text's bound below.
    static consteval std::array<int, S.Size> atom_bits_of(bool shift)
    {
      std::array<int, S.Size> b{};
      for (std::size_t a = 0; a < S.Size; ++a)
        b[a] = ratio_bits(shift ? atoms[a].Shift : atoms[a].Ratio);
      return b;
    }
    static constexpr std::array<int, S.Size> atom_bits  = atom_bits_of(false);
    static constexpr std::array<int, S.Size> shift_bits = atom_bits_of(true);

    // The width of the exact factor: the powers of the units (each with a prefix up to 10^30), the scale, the
    // target's magnitude and a point's shift.
    static consteval int factor_bits()
    {
      int a{0};
      for (const text_atom& t : atoms)
        a = std::max(a, ratio_bits(t.Ratio));
      int s{ratio_bits(implicit_shift)};
      for (const text_atom& t : atoms)
        s = std::max(s, ratio_bits(t.Shift));
      return max_text_exponents * (a + text_prefix_bits) + 2 * 64 * static_cast<int>(text_scale_limbs)
             + 2 * ratio_bits(target_mag.Ratio) + 2 * s + 8;
    }
    static constexpr std::size_t KF = limbs_for_bits(factor_bits());

    // ---- Reading ----

    struct symbol_match
    {
      std::size_t Atom{std::string_view::npos};
      std::int8_t Prefix{0};
    };
    // The unit a symbol names, a whole one (units/detail/unit_key.hpp's rule): the first group's one unit that has
    // it; none when no unit has it, or when two of one group do.
    // (Only the units that end in its last byte, unit_set_names, in the set's order; the length first.)
    static constexpr symbol_match match_exact(std::string_view w)
    {
      using N = unit_set_names<S>;
      if (w.empty())
        return {};
      const std::size_t last{N::last_of(w)};
      symbol_match      m;
      std::size_t       group_end{0}; // the end of m's group
      for (std::size_t i = N::by_last_begin[last]; i < N::by_last_begin[last + 1]; ++i)
      {
        const std::size_t a{N::units_by_last[i]};
        if (m.Atom != std::string_view::npos && a >= group_end)
          return m;
        if (w.size() >= N::shortest_name[a] && w.size() <= N::longest_name[a]
            && names_unit(atoms[a].U, atoms[a].Prefix, w))
        {
          if (m.Atom != std::string_view::npos)
            return {};
          m         = {a, atoms[a].Prefix};
          group_end = *std::upper_bound(S.Ends, S.Ends + S.Groups, a);
        }
      }
      return m;
    }

    // A plain unit (unit_grammar.hpp's syntax), with a whole symbol tried first (unless the text holds what no
    // symbol holds: a space, '*', '/', '^', a bracket or parenthesis, unit_symbol_of's rule).
    static constexpr bool read_plain(std::string_view t, read_unit_text& u)
    {
      if (const symbol_match m{t.find_first_of(" */^[]()") == std::string_view::npos ? match_exact(t) : symbol_match{}};
          m.Atom != std::string_view::npos)
      {
        u.Terms[u.Size++] = {m.Atom, m.Prefix, 1};
        return true;
      }
      const plain_unit_syntax p{read_plain_syntax(t)};
      if (!p.Expected.empty())
        return false;
      for (std::size_t k = 0; k < p.Size; ++k)
      {
        const symbol_match m{match_exact(p.Terms[k].Symbol)};
        if (m.Atom == std::string_view::npos || u.Size == max_unit_atoms)
          return false;
        u.Terms[u.Size++] = {m.Atom, m.Prefix, static_cast<std::int8_t>(p.Terms[k].Sign * p.Terms[k].Exp)};
      }
      return true;
    }

    // A unit, or [N/D π^k·unit]: a scale (a number, π with an exponent, or both: 2π, ASCII 2*pi, pi^-1), then a
    // separator and the unit (the separator a space in older text).
    static constexpr std::expected<read_unit_text, error> read_unit(std::string_view t)
    {
      read_unit_text   u;
      std::string_view plain{t};
      if (t.starts_with('['))
      {
        if (!t.ends_with(']'))
          return std::unexpected{error::unknown_unit};
        const unit_scale_syntax c{read_scale_syntax(t.substr(1, t.size() - 2))};
        if (!c.Expected.empty())
          return std::unexpected{error::unknown_unit};
        if (!c.Number.empty())
        {
          const auto w{parse_exact<text_scale_limbs>(c.Number.data(), c.Number.data() + c.Number.size())};
          if (!w || !(wide_rational<text_scale_limbs>{0, 1} < *w))
            return std::unexpected{error::unknown_unit};
          u.Scale = *w;
        }
        u.ScalePi = static_cast<std::int8_t>(c.Pi);
        u.Scaled  = true;
        if (!c.HasUnit)
          return u;
        plain = c.Unit;
      }
      if (!read_plain(plain, u))
        return std::unexpected{error::unknown_unit};
      return u;
    }

    // ---- Converting ----

    // A bound on the bits of u's factor and shift, numerator and denominator alike: the bits of each unit's ratio
    // and prefix times its exponent, the scale's, the target's and a point's shift. Most texts take one limb
    // (km/h into m/s is 5/18), which KF, every readable unit's width, exceeds by far.
    static constexpr int factor_bits(const read_unit_text& u)
    {
      int bits{bit_width_of(u.Scale.Num) + bit_width_of(u.Scale.Den) + 2 * ratio_bits(target_mag.Ratio)};
      for (std::size_t k = 0; k < u.Size; ++k)
      {
        const text_term& t{u.Terms[k]};
        bits += (t.Exp < 0 ? -t.Exp : t.Exp) * (atom_bits[t.Atom] + (t.Prefix < 0 ? -t.Prefix : t.Prefix) * 10 / 3 + 1);
      }
      if constexpr (Point)
      {
        const bool single{u.Size == 1 && u.Terms[0].Exp == 1 && !u.Scaled};
        bits = std::max(bits, single ? shift_bits[u.Terms[0].Atom] : ratio_bits(implicit_shift));
      }
      return bits;
    }

    template <std::size_t K>
    struct conversion
    {
      wide_rational<K> Factor{1, 1};
      wide_rational<K> Shift{0, 1};
    };
    template <std::size_t K>
    static constexpr wide_rational<K> power_of_ten(int p)
    {
      wide_sint<K> t{1};
      for (int k = 0; k < (p < 0 ? -p : p); ++k)
        t = t * wide_sint<K>{10};
      return p < 0 ? wide_rational<K>{wide_sint<K>{1}, t} : wide_rational<K>{t, wide_sint<K>{1}};
    }
    // The factor from the text's unit to the target's, and a point's shift, in K limbs (factor_bits fits them);
    // incompatible_unit when the dimensions or the powers of π differ, a single unit's kind does not add to the
    // target's, or a point's origin has another absolute origin.
    template <std::size_t K>
    static constexpr std::expected<conversion<K>, error> convert(const read_unit_text& u)
    {
      std::array<int, B> d{};
      int                pi{u.ScalePi};
      for (std::size_t k = 0; k < u.Size; ++k)
      {
        const text_term& t{u.Terms[k]};
        for (std::size_t j = 0; j < B; ++j)
          d[j] += atom_dims[t.Atom * B + j] * t.Exp;
        pi += atoms[t.Atom].Pi * t.Exp;
      }
      for (std::size_t j = 0; j < B; ++j)
        if (d[j] != target_dim[j])
          return std::unexpected{error::incompatible_unit};
      if (pi != target_mag.Pi)
        return std::unexpected{error::incompatible_unit};
      const bool single{u.Size == 1 && u.Terms[0].Exp == 1 && !u.Scaled};
      if (single && !atoms[u.Terms[0].Atom].KindOk)
        return std::unexpected{error::incompatible_unit};
      conversion<K> c;
      c.Factor = {static_cast<wide_sint<K>>(u.Scale.Num), static_cast<wide_sint<K>>(u.Scale.Den)}; // (factor_bits)
      for (std::size_t k = 0; k < u.Size; ++k)
      {
        const text_term&       t{u.Terms[k]};
        const wide_rational<K> a{exact_of<K>(atoms[t.Atom].Ratio) * power_of_ten<K>(t.Prefix)};
        for (int n = 0; n < (t.Exp < 0 ? -t.Exp : t.Exp); ++n)
          c.Factor = t.Exp < 0 ? c.Factor / a : c.Factor * a;
      }
      c.Factor = reduced(c.Factor / exact_of<K>(target_mag.Ratio));
      if constexpr (Point)
      {
        if (single ? !atoms[u.Terms[0].Atom].OriginOk : !implicit_origin_ok)
          return std::unexpected{error::incompatible_unit};
        c.Shift = exact_of<K>(single ? atoms[u.Terms[0].Atom].Shift : implicit_shift);
      }
      return c;
    }
  };

  // The quantity type of Q (a quantity, or a point's quantity from its origin), and the origin of a point.
  template <class Q>
  struct text_target
  {
    using type                       = Q;
    static constexpr origin_ref origin = {};
    static constexpr bool       point  = false;
  };
  template <class Q>
    requires is_quantity_point_v<Q>
  struct text_target<Q>
  {
    using type                       = typename Q::quantity_type;
    static constexpr origin_ref origin = Q::origin;
    static constexpr bool       point  = true;
  };

  // The number times the factor as a 64-bit rational, reduced, where both parts fit (none where they do not).
  constexpr std::optional<rational> narrow_product(const wide_rational<1>& n, const wide_rational<1>& factor)
  {
    const std::int64_t a{static_cast<std::int64_t>(n.Num)};
    const std::int64_t f{static_cast<std::int64_t>(factor.Num)};
    std::uint64_t      num{}, den{};
    if (mul_overflow(safe_abs(a), safe_abs(f), &num)
        || mul_overflow(static_cast<std::uint64_t>(n.Den), static_cast<std::uint64_t>(factor.Den), &den)
        || den > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()))
      return std::nullopt;
    const bool negative{num != 0 && (a < 0) != (f < 0)};
    return reduced_parts(num, negative ? -static_cast<std::int64_t>(den) : static_cast<std::int64_t>(den));
  }

  // The number, times the factor, plus the shift, stored by the target's number type: as the num's parser stores a
  // 64-bit rational where the product is one (a number and a factor of one limb each, no shift: most texts), else
  // exactly in the width of every value it may be. The same value and error either way (the_three_stores_agree).
  template <class Q, policy_flag F, bool Exact, std::size_t KN, std::size_t KF>
  constexpr std::expected<Q, error> store_quantity_text(const wide_rational<KN>& n, const wide_rational<KF>& factor,
                                                        const wide_rational<KF>& shift)
  {
    using T   = typename text_target<Q>::type;
    using Rep = typename T::rep;
    std::expected<Rep, error> r;
    std::optional<rational>   v;
    if constexpr (KN == 1 && KF == 1)
      if (shift.Num.is_zero())
        v = narrow_product(n, factor);
    if (v)
      r = store_text_rational<Rep, F, Exact>(*v);
    else
    {
      constexpr std::size_t K{KN + 2 * KF + 1};
      r = store_text_value<Rep, F, Exact>(
        reduced(wide_rational<K>{n} * wide_rational<K>{factor} + wide_rational<K>{shift}));
    }
    if (!r)
      return std::unexpected{r.error()};
    const T q{quantity_access::make<T>(*r)};
    if constexpr (text_target<Q>::point)
      return Q{q};
    else
      return q;
  }

  // The number read exactly: a plain decimal at once, else in one limb where it fits (most texts), else in the
  // width of every value it may be (parse_limbs, past 4000 bits); then stored: the same value each way.
  template <class Q, policy_flag F, bool Exact, std::size_t KF>
  constexpr std::expected<Q, error> store_quantity_text(std::string_view number, const wide_rational<KF>& factor,
                                                        const wide_rational<KF>& shift)
  {
    if (const plain_decimal_t d{plain_decimal(number.data(), number.data() + number.size())}; d.Ok)
      return store_quantity_text<Q, F, Exact>(
        wide_rational<1>{wide_sint<1>{d.Value}, wide_sint<1>{power_of_ten(d.Decimals)}}, factor, shift);
    if (const auto n{parse_exact<1>(number.data(), number.data() + number.size())}; n)
      return store_quantity_text<Q, F, Exact>(*n, factor, shift);
    else if (n.error() != error::overflow)
      return std::unexpected{n.error()};
    constexpr std::size_t KN{std::max(exact_limbs<typename text_target<Q>::type::rep>, parse_limbs)};
    const auto            n{parse_exact<KN>(number.data(), number.data() + number.size())};
    if (!n)
      return std::unexpected{n.error()};
    return store_quantity_text<Q, F, Exact>(*n, factor, shift);
  }

  // A number in the quantity's own unit (a factor of 1, no shift): the num's parser reads it into the number type,
  // its plain decimals and lattices at once, and it is the quantity's number (the value and error of the stores
  // above, units_text.test's the_three_stores_agree).
  template <class Q, policy_flag F, bool Exact>
  constexpr std::expected<Q, error> store_plain_number(std::string_view number)
  {
    using T   = typename text_target<Q>::type;
    using Rep = typename T::rep;
    const char* const first{number.data()};
    const char* const last{first + number.size()};
    std::expected<Rep, error> r;
    if constexpr (Exact)
      r = ::q::parse_exact<Rep>(first, last);
    else
      r = ::q::parse<Rep>(first, last, make_policy<F>());
    if (!r)
      return std::unexpected{r.error()};
    const T q{quantity_access::make<T>(*r)};
    if constexpr (text_target<Q>::point)
      return Q{q};
    else
      return q;
  }

  // A quantity's own unit as its type spells it (km/h, m/s^2), which reads back as that unit: a text in it needs no
  // symbol looked up and converts by a factor of 1. Where that is so: a quantity (a point's unit may shift it), and
  // for a single unit, one whose kind adds to the quantity's (as convert checks).
  template <reference R>
  inline constexpr unit_key own_unit_key = written_key_of<R.unit()>();
  template <reference R>
  inline constexpr bool own_unit_reads = []
  {
    const unit_value u{R.unit()};
    return u.Scale.is_one() && (u.size() != 1 || u.Atoms[0].Exp != 1 || common_kind(reference_of(u), R).Ok);
  }();

  // parse<Q>(number, unit text): the unit read and checked against the units S, then the number stored.
  template <class Q, policy_flag F, bool Exact, unit_set S>
  constexpr std::expected<Q, error> parse_quantity_text(std::string_view number, std::string_view unit)
  {
    using T     = typename text_target<Q>::type;
    using Facts = unit_text_facts<S, T::reference, text_target<Q>::origin, text_target<Q>::point>;
    if constexpr (!text_target<Q>::point && own_unit_reads<T::reference>)
      if (unit == own_unit_key<T::reference>.view())
        return store_plain_number<Q, F, Exact>(number);
    if (unit.empty())
    {
      // Only a quantity of unit one prints no unit.
      if constexpr (T::reference.unit() == unit_value{})
        return store_plain_number<Q, F, Exact>(number);
      else
        return std::unexpected{number.empty() ? error::invalid_format : error::missing_unit};
    }
    const auto u{Facts::read_unit(unit)};
    if (!u)
      return std::unexpected{u.error()};
    // The factor in one limb where it fits (most texts), else in every readable unit's width: the same factor.
    if (Facts::factor_bits(*u) <= 62)
    {
      const auto c{Facts::template convert<1>(*u)};
      if (!c)
        return std::unexpected{c.error()};
      return store_quantity_text<Q, F, Exact, 1>(number, c->Factor, c->Shift);
    }
    const auto c{Facts::template convert<Facts::KF>(*u)};
    if (!c)
      return std::unexpected{c.error()};
    return store_quantity_text<Q, F, Exact, Facts::KF>(number, c->Factor, c->Shift);
  }

  // A unit named in code converts exactly to Q's: the same dimension, no factor of π between them, and for a
  // point the same absolute origin.
  template <class Q, unit_value U>
  consteval bool text_unit_converts()
  {
    using T = typename text_target<Q>::type;
    if (!(dimension_of(U) == dimension_of(T::reference.unit()))
        || magnitude_of(U).Pi != magnitude_of(T::reference.unit()).Pi)
      return false;
    if constexpr (text_target<Q>::point)
      return magnitude_of(T::reference.unit()).Pi == 0 && same(absolute_of(origin_of_unit(U)), absolute_of(Q::origin));
    else
      return true;
  }

  // parse<Q>(number, u): the number in the unit u, named in code.
  template <class Q, policy_flag F, bool Exact, unit_value U>
  constexpr std::expected<Q, error> parse_quantity_in(std::string_view number)
  {
    using T = typename text_target<Q>::type;
    constexpr magnitude   from{magnitude_of(U)}, to{magnitude_of(T::reference.unit())};
    constexpr grid_number factor{from.Ratio / to.Ratio};
    constexpr grid_number shift{text_target<Q>::point
                                  ? (offset_of(origin_of_unit(U)) - offset_of(text_target<Q>::origin)) / to.Ratio
                                  : grid_number{0}};
    if constexpr (factor == grid_number{1} && shift == grid_number{0})
      return store_plain_number<Q, F, Exact>(number);
    else
    {
      constexpr std::size_t KF{limbs_for_bits(2 * std::max(ratio_bits(factor), ratio_bits(shift)) + 8)};
      return store_quantity_text<Q, F, Exact, KF>(number, exact_of<KF>(factor), exact_of<KF>(shift));
    }
  }
} // namespace q::detail

#endif // LIBQ_UNITS_DETAIL_UNIT_TEXT_HPP
