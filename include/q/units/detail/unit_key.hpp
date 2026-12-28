// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A quantity's type spelled as text: the unit, kind and origin of id<"[0..100] [m]{height} @sea_level">, read among
// the tags in q::units (the catalog's and your own) where the type is named, and written back as their canonical text:
//   unit    its symbols (kg*m^2/s^2, us, [1/381*ft], e1*e2), ASCII where the unit has an ASCII symbol
//           (GCC prints the other bytes of a key as octal escapes)
//   kind    in braces after the unit, when it is not the unit's own: {height}, {any length*duration}, {none}
//   origin  after @, a point's: @ice_point, @0 for the zero of the dimension
// Internal: include <q/units.hpp>.
#ifndef LIBQ_UNITS_DETAIL_UNIT_KEY_HPP
#define LIBQ_UNITS_DETAIL_UNIT_KEY_HPP

#include <q/id/detail/config.hpp>

#include <q/id/key.hpp>
#include <q/units/detail/algebra.hpp>
#include <q/units/detail/unit_grammar.hpp>

#include <cstddef>
#include <cstdint>
#include <iterator> // std::size
#include <string_view>
#include <type_traits>
#include <vector>

// The catalog's tags, read once after the catalog (units/systems.hpp defines catalog_index::table).
namespace q::detail::catalog_index
{
}

namespace q::detail
{
  // The catalog's units (each with its prefix), kinds and origins, interned. (Two arrays of scalars,
  // not one of unit_atom: GCC 16 interns an array of a class type with its first elements zeroed.)
  struct atom_set
  {
    const unit_def* const* Units{};
    const std::int8_t*     Prefixes{};
    std::size_t            Size{0};

    [[nodiscard]] constexpr unit_atom operator[](std::size_t i) const { return unit_atom{Units[i], Prefixes[i], 1}; }
  };
  template <class Def>
  struct def_set
  {
    const Def* const* Data{};
    std::size_t       Size{0};
  };
  struct catalog_sets
  {
    atom_set            Units;
    def_set<kind_def>   Kinds;
    def_set<origin_def> Origins;
  };
  consteval catalog_sets intern_tags(const tag_vectors& v)
  {
    std::vector<const unit_def*> defs;
    std::vector<std::int8_t>     prefixes;
    for (const unit_atom& a : v.Units)
    {
      defs.push_back(a.U);
      prefixes.push_back(a.Prefix);
    }
    const auto u{std::define_static_array(defs)};
    const auto p{std::define_static_array(prefixes)};
    const auto k{std::define_static_array(v.Kinds)};
    const auto o{std::define_static_array(v.Origins)};
    return {{u.data(), p.data(), u.size()}, {k.data(), k.size()}, {o.data(), o.size()}};
  }
  // The catalog's tables in their order: units/systems.hpp's (the units, then si2019's constants, whose symbols c,
  // e, k would be others' prefixes), then units/constants.hpp's when it is included. Before its table,
  // the parts the catalog has read so far (Complete false: a name none of them has may still be the catalog's).
  struct catalog_list
  {
    catalog_sets Sets[16]{};
    std::size_t  Size{0};
    bool         Complete{false};
  };

  // The catalog's tables where they have been read, else none (inside the catalog itself, while it is declared).
  // (A template on what asks, a text or a literal: a call without arguments is evaluated once, where it is first asked,
  // which is inside the catalog.)
  template <class Context>
  consteval catalog_list catalog_table()
  {
    // (The catalog's units first, by name: reflection lists a namespace's members in no promised order.)
    catalog_list c;
    for (const bool main : {true, false})
      for (const std::meta::info m : std::meta::members_of(^^catalog_index, std::meta::access_context::unchecked()))
        if (std::meta::is_variable(m) && std::meta::remove_cvref(std::meta::type_of(m)) == (^^catalog_sets)
            && (std::meta::identifier_of(m) == "table") == main
            && c.Size < std::size(c.Sets) - 1) // (one is left for readable_names)
        {
          c.Sets[c.Size++] = std::meta::extract<const catalog_sets&>(m);
          c.Complete       = c.Complete || main;
        }
    return c;
  }

  // The units a quantity's text reads at run time (parse<Q>, >>), as a key's text reads them:
  // the catalog's tables, then every other unit tag visible here, each a group; basis vectors are left out.
  // (Context only makes the call depend on the template, so it runs where parse<Q> is used.)
  template <class Context>
  consteval unit_set readable_units()
  {
    const catalog_list           c{catalog_table<Context>()};
    std::vector<const unit_def*> units;
    std::vector<std::int8_t>     prefixes;
    std::vector<std::size_t>     ends;
    const auto                   add = [&](const unit_def* u, std::int8_t p)
    {
      if (!has_basis(u->Dim))
      {
        units.push_back(u);
        prefixes.push_back(p);
      }
    };
    for (std::size_t t = 0; t < c.Size; ++t)
    {
      for (std::size_t i = 0; i < c.Sets[t].Units.Size; ++i)
        add(c.Sets[t].Units.Units[i], c.Sets[t].Units.Prefixes[i]);
      ends.push_back(units.size());
    }
    tag_vectors others;
    collect_tags(^^q::units, others, c.Complete);
    for (const unit_atom& a : others.Units)
      add(a.U, a.Prefix);
    ends.push_back(units.size());
    const auto u{std::define_static_array(units)};
    const auto p{std::define_static_array(prefixes)};
    const auto e{std::define_static_array(ends)};
    return {u.data(), p.data(), e.data(), e.size(), u.size()};
  }

  // The units, kinds and origins that a type's text may name when it is read at run time (dynid):
  // the catalog's tables, then every other tag visible where the call is.
  using name_sets = catalog_list;
  template <class Context>
  consteval name_sets readable_names()
  {
    name_sets   c{catalog_table<Context>()};
    tag_vectors others;
    collect_tags(^^q::units, others, c.Complete);
    c.Sets[c.Size++] = intern_tags(others);
    return c;
  }

  // What a name names: the unit (kind, origin) of that name in the first of the catalog's tables that has it,
  // else the program's own tag (every tag in q::units and the namespaces in it, but the catalog's once its tables have
  // been read). Hits counts what has the name where it is found (more than one: several have it).
  // Read once per name, not per text: the walk over the program's tags costs most of a lookup,
  // and copying the catalog's tables much of the rest.
  template <class T>
  struct name_found
  {
    T   Found{};
    int Hits{0};
  };
  // (A template on the name read: a call that depends on nothing would run where it is written, once.)
  template <symbol_text Name>
  struct name_context
  {
  };

  // The units u[0, n) (with prefixes p) that w names, counted into f. The last bytes are compared first,
  // as a call per unit is most of a search.
  constexpr void count_units(const unit_def* const* u, const std::int8_t* p, std::size_t n, std::string_view w,
                             name_found<unit_atom>& f)
  {
    const char last{w.back()};
    for (std::size_t i = 0; i < n; ++i)
    {
      const unit_def& d{*u[i]};
      if ((d.Utf8.back() == last || (!d.Ascii.empty() && d.Ascii.Text[d.Ascii.Size - 1] == last))
          && names_unit(u[i], p[i], w) && f.Hits++ == 0)
        f.Found = unit_atom{u[i], p[i], 1};
    }
  }
  template <class Def>
  constexpr void count_defs(const Def* const* d, std::size_t n, std::string_view w, name_found<const Def*>& f)
  {
    for (std::size_t i = 0; i < n; ++i)
      if (d[i]->Name == w && f.Hits++ == 0)
        f.Found = d[i];
  }

  // Counts x into f: the first one found, or a second one that differs. Tags of one unit (equal by content) count once.
  consteval void count_found(name_found<unit_atom>& f, const unit_atom& x)
  {
    if (f.Hits == 0)
      f = {x, 1};
    else if (!same(f.Found.U, x.U) || f.Found.Prefix != x.Prefix)
      f.Hits = 2;
  }
  template <class Def>
  consteval void count_found(name_found<const Def*>& f, const Def* x)
  {
    if (f.Hits == 0)
      f = {x, 1};
    else if (!same(f.Found, x))
      f.Hits = 2;
  }

  // The same at run time, in the sets of readable_names.
  template <class T>
  constexpr name_found<T> found_in(const name_sets& names, std::string_view w)
  {
    name_found<T> f;
    for (std::size_t t = 0; t < names.Size && f.Hits == 0; ++t)
    {
      const catalog_sets& c{names.Sets[t]};
      if constexpr (std::is_same_v<T, unit_atom>)
        count_units(c.Units.Units, c.Units.Prefixes, c.Units.Size, w, f);
      else if constexpr (std::is_same_v<T, const kind_def*>)
        count_defs(c.Kinds.Data, c.Kinds.Size, w, f);
      else
        count_defs(c.Origins.Data, c.Origins.Size, w, f);
    }
    return f;
  }

  // The program's own tags in ns (and the namespaces in it) that have the name w, counted into f:
  // one look at each member, and a tag's fields read only where its type is a tag's. A unit's tag brings its kind
  // and origin (a base_unit's kind has no tag of its own). (but_catalog: leave the catalog's namespaces out.
  // A variable without a parent is a variable template's specialization, which GCC lists among a namespace's members.)
  template <class T>
  consteval void walk_named(std::meta::info ns, std::string_view w, bool but_catalog, name_found<T>& f)
  {
    const char last{w.back()};
    for (const std::meta::info m : std::meta::members_of(ns, std::meta::access_context::unchecked()))
      if (std::meta::is_namespace(m))
      {
        if (searched_namespace(m) && !(but_catalog && catalog_namespace(m)))
          walk_named(m, w, but_catalog, f);
      }
      else if (std::meta::is_variable(m) && std::meta::has_parent(m))
      {
        const std::meta::info t{std::meta::remove_cvref(std::meta::type_of(m))};
        if (!std::meta::has_template_arguments(t))
          continue;
        const std::meta::info of{std::meta::template_of(t)};
        if (of == ^^unit_t)
        {
          const tag_fields d{std::meta::extract<tag_fields>(std::meta::substitute(^^tag_fields_of, {m}))};
          if (!d.Named)
            continue;
          if constexpr (std::is_same_v<T, unit_atom>)
          {
            if ((d.Def->Utf8.back() == last || (!d.Def->Ascii.empty() && d.Def->Ascii.Text[d.Def->Ascii.Size - 1] == last))
                && names_unit(d.Def, d.Prefix, w))
              count_found(f, unit_atom{d.Def, d.Prefix, 1});
          }
          else if constexpr (std::is_same_v<T, const kind_def*>)
          {
            if (has(d.Def->Kind) && d.Def->Kind->Name == w)
              count_found(f, d.Def->Kind);
          }
          else if (has(d.Def->Origin) && d.Def->Origin->Name == w)
            count_found(f, d.Def->Origin);
        }
        else if constexpr (std::is_same_v<T, const kind_def*>)
        {
          if (of == ^^kind_t)
            if (const kind_def* k{std::meta::extract<const kind_def*>(std::meta::template_arguments_of(t)[0])};
                k->Name == w)
              count_found(f, k);
        }
        else if constexpr (std::is_same_v<T, const origin_def*>)
        {
          if (of == ^^origin_t)
            if (const origin_def* o{std::meta::extract<origin_ref>(std::meta::template_arguments_of(t)[0])};
                o->Name == w)
              count_found(f, o);
        }
      }
  }

  // (A function, not a lambda: an immediate call in a lambda runs twice, once to try it as a constant on its own.)
  template <class T, symbol_text Name>
  consteval name_found<T> find_named()
  {
    const std::string_view w{Name.view()};
    const catalog_list     c{catalog_table<name_context<Name>>()};
    name_found<T>          f;
    for (std::size_t t = 0; t < c.Size && f.Hits == 0; ++t)
      if constexpr (std::is_same_v<T, unit_atom>)
        count_units(c.Sets[t].Units.Units, c.Sets[t].Units.Prefixes, c.Sets[t].Units.Size, w, f);
      else if constexpr (std::is_same_v<T, const kind_def*>)
        count_defs(c.Sets[t].Kinds.Data, c.Sets[t].Kinds.Size, w, f);
      else
        count_defs(c.Sets[t].Origins.Data, c.Sets[t].Origins.Size, w, f);
    if (f.Hits == 0)
      walk_named(^^q::units, w, c.Complete, f);
    return f;
  }
  template <symbol_text Name>
  inline constexpr name_found<unit_atom> unit_named = find_named<unit_atom, Name>();
  template <symbol_text Name>
  inline constexpr name_found<const kind_def*> kind_named = find_named<const kind_def*, Name>();
  template <symbol_text Name>
  inline constexpr name_found<const origin_def*> origin_named = find_named<const origin_def*, Name>();

  // What a name names (unit_named, kind_named or origin_named), read where it is asked;
  // a name too long to be a template argument names none.
  template <class T>
  consteval name_found<T> named(std::meta::info cache, std::string_view w)
  {
    if (w.empty() || w.size() >= symbol_text::capacity)
      return {};
    symbol_text n;
    for (std::size_t i = 0; i < w.size(); ++i)
      n.Text[i] = w[i];
    n.Size = static_cast<std::uint8_t>(w.size());
    return std::meta::extract<name_found<T>>(std::meta::substitute(cache, {std::meta::reflect_constant(n)}));
  }

  // ---- Reading ----

  // A quantity's text read into its reference and origin; false where it does not read, with what was expected.
  //   unit    symbols, each with an optional prefix and an exponent (^n, ^-n or superscripts), joined by '*', '·'
  //           or a space, then '/' and a symbol or a parenthesized product (or 1/…); a scaled unit in brackets
  //           ([1/381*ft], [pi*rad], [2*pi^-1]); 1 is the unit one. Read factor by factor (a basis vector's order
  //           holds: e1*e2 is not e2*e1).
  //   kind    none, any, or [any] names with exponents joined by '*' and '/' (length*duration, area/duration)
  //   origin  a name, or 0
  // A symbol is a whole one: a unit's own, or a prefixed unit's that a tag names (the catalog's km, ms, kHz, …; a tag
  // of your own, inline constexpr auto kftm = si::kilo(ftm)). No prefix is read into a symbol (rd is no ronto-day).
  // Each symbol or name is looked up once, in the catalog first (find_named).
  // At run time the names are looked up in the sets that readable_names found where the text is read.
  struct quantity_key_reader
  {
    std::string_view Expected{};
    const name_sets* Names{}; // (only at run time)

    constexpr bool fail(std::string_view expected)
    {
      Expected = expected;
      return false;
    }

    // The one definition a name names (ambiguous: several have it).
    template <class T>
    constexpr bool match(std::string_view w, T& found, bool& ambiguous) const
    {
      name_found<T> f;
      if consteval
      {
        if constexpr (std::is_same_v<T, unit_atom>)
          f = named<T>(^^unit_named, w);
        else if constexpr (std::is_same_v<T, const kind_def*>)
          f = named<T>(^^kind_named, w);
        else
          f = named<T>(^^origin_named, w);
      }
      else
      {
        f = found_in<T>(*Names, w);
      }
      ambiguous = f.Hits > 1;
      found     = f.Found;
      return f.Hits == 1;
    }
    // The unit a symbol names (unit_grammar.hpp: names_unit).
    constexpr bool match_symbol(std::string_view w, unit_atom& a, bool& ambiguous)
    {
      return match(w, a, ambiguous);
    }

    // A plain unit, each symbol a visible unit's.
    constexpr bool read_plain(std::string_view t, unit_value& u)
    {
      const plain_unit_syntax p{read_plain_syntax(t)};
      if (!p.Expected.empty())
        return fail(p.Expected);
      for (std::size_t k = 0; k < p.Size; ++k)
      {
        unit_atom a{};
        bool      ambiguous{false};
        if (!match_symbol(p.Terms[k].Symbol, a, ambiguous))
          return fail(ambiguous ? "a symbol one unit in q::units has (several have this one)"
                                : "a unit in q::units: its symbol, or a prefixed unit's that a tag names (the "
                                  "catalog's km, ms, us; your own, in namespace q::units: inline constexpr auto "
                                  "kftm = si::kilo(ftm))");
        if (u.size() == static_cast<std::int8_t>(max_unit_atoms))
          return fail("at most 6 units in a product");
        if (is_blade_atom(a) || has_blade_atoms(u)) // a basis vector's order holds: e₂e₁ is −e₁e₂
        {
          a.Exp = static_cast<std::int8_t>(p.Terms[k].Exp);
          u     = unit_mul(u, unit_value{a}, p.Terms[k].Sign);
        }
        else
        {
          a.Exp = static_cast<std::int8_t>(p.Terms[k].Exp * p.Terms[k].Sign);
          unit_add(u, a);
        }
      }
      return true;
    }

    // [N/D π^k·unit]: a scale (a number, π with an exponent, or both: 2*pi, pi^-1), then the unit.
    constexpr bool read_scaled(std::string_view s, unit_value& u)
    {
      const unit_scale_syntax c{read_scale_syntax(s)};
      if (!c.Expected.empty())
        return fail(c.Expected);
      grid_number ratio{1};
      if (!c.Number.empty())
      {
        id_reader        r{c.Number};
        std::string_view expected;
        if (!r.number(ratio, expected) || r.At != c.Number.size())
          return fail("a scale: a number");
      }
      if (c.HasUnit && !read_plain(c.Unit, u))
        return false;
      u.Scale = magnitude{ratio, static_cast<std::int8_t>(c.Pi)} * u.Scale;
      return true;
    }

    constexpr bool read_unit(std::string_view t, unit_value& u)
    {
      if (t == "1")
        return true; // the unit one
      if (t.starts_with('['))
      {
        if (!t.ends_with(']'))
          return fail("']' to close the scaled unit");
        return read_scaled(t.substr(1, t.size() - 2), u);
      }
      return read_plain(t, u);
    }

    // The kind a name names, the catalog's first.
    constexpr bool match_kind(std::string_view w, const kind_def*& k)
    {
      bool ambiguous{false};
      if (match(w, k, ambiguous))
        return true;
      return fail(ambiguous ? "a name one kind in q::units has (several have this one)"
                            : "a kind in q::units (your own: in namespace q::units)");
    }

    // The kind of a quantity on unit u: r, its reference.
    constexpr bool read_kind(std::string_view t, const unit_value& u, reference& r)
    {
      if (t == "none" || t == "any")
      {
        r = reference{&kind_def::none, t == "any", {}, u};
        return true;
      }
      const bool any{t.starts_with("any ")};
      if (any)
      {
        t.remove_prefix(4);
        while (t.starts_with(' '))
          t.remove_prefix(1);
      }
      recipe      f{};
      dimension   d{dim_one};
      std::size_t i{0};
      int         sign{1}, total{0};
      while (true)
      {
        std::size_t end{i};
        while (end < t.size() && identifier_name(t.substr(end, 1)))
          ++end;
        if (end == i)
          return fail("a kind's name");
        const kind_def* k{};
        if (!match_kind(t.substr(i, end - i), k))
          return false;
        i = end;
        const int e{read_text_exponent(t, i)};
        total += e < 0 ? -e : e;
        if (e == 0 || total > max_dimension_exponents)
          return fail("an exponent");
        if (!recipe_add(f, k, sign * e))
          return fail("at most 6 kinds in a product");
        d = d * k->Dim.pow(sign * e);
        if (i == t.size())
          break;
        if (t[i] != '*' && t[i] != '/')
          return fail("'*', '/' or the end of the kind");
        sign = t[i] == '*' ? 1 : -1;
        ++i;
      }
      if (!(d == dimension_of(u)))
        return fail("a kind of the unit's dimension");
      if (f.Size == 1 && f.F[0].Exp == 1)
      {
        const kind_ref own{kind_of(u)};
        if (has(own) && !same(kind_root(own), kind_root(f.F[0].Kind)))
          return fail("a kind the unit measures (not Hz for activity)");
        r = reference{f.F[0].Kind, any, {}, u};
      }
      else
        r = reference{&kind_def::none, any, f, u};
      return true;
    }

    constexpr bool read_origin(std::string_view t, origin_ref& o)
    {
      if (t == "0")
      {
        o = &origin_def::none;
        return true;
      }
      bool ambiguous{false};
      if (match(t, o, ambiguous))
        return true;
      return fail(ambiguous ? "a name one origin in q::units has (several have this one)"
                            : "an origin in q::units (its name, or 0; your own: in namespace q::units)");
    }
  };

  // ---- Writing ----

  // A symbol's exponent: ^e, ^-e, nothing for 1.
  constexpr void put_exponent(text_out& t, int e)
  {
    if (e == 1)
      return;
    t.put('^');
    if (e < 0)
      t.put('-');
    t.put(static_cast<std::uint64_t>(e < 0 ? -e : e));
  }

  // A unit's canonical text: its symbols (the ASCII one where it has one, with an ASCII prefix: us, not µs)
  // in the unit's order, those with a positive exponent first, then '/' and the others;
  // a unit with a basis vector all in its order (e1*e2); a scale in brackets; 1 for the unit one.
  // False for an empty symbol, or a prefix that has no symbol (a unit's definition rejects a symbol no text reads).
  constexpr bool write_unit_text(text_out& t, const unit_value& u)
  {
    const auto prefix = [&](int p, std::string_view& sym)
    {
      sym = prefix_text(p, true);
      return p == 0 || !sym.empty();
    };
    const std::int8_t n{u.size()};
    int               num{0};
    bool              blades{false};
    for (std::int8_t i = 0; i < n; ++i)
    {
      std::string_view p;
      if (u.Atoms[i].U->ascii().empty() || !prefix(u.Atoms[i].Prefix, p))
        return false;
      num += u.Atoms[i].Exp > 0;
      blades = blades || is_basis_atom(u.Atoms[i]);
    }
    // The atoms of one sign with |exponent| (sign ±1), or all of them with their own exponent (sign 0).
    const auto atoms = [&](int sign)
    {
      bool first{true};
      for (std::int8_t i = 0; i < n; ++i)
      {
        const unit_atom& a{u.Atoms[i]};
        if (sign != 0 && (a.Exp > 0) != (sign > 0))
          continue;
        if (!first)
          t.put('*');
        first = false;
        std::string_view p;
        (void)prefix(a.Prefix, p);
        t.put(p);
        t.put(a.U->ascii());
        put_exponent(t, sign == 0 ? a.Exp : a.Exp * sign);
      }
    };
    const bool scaled{!u.Scale.is_one()};
    if (scaled)
    {
      t.put('[');
      if (u.Scale.Pi == 0 || !(u.Scale.Ratio == grid_number{1}))
        t.put(u.Scale.Ratio);
      if (u.Scale.Pi != 0)
      {
        t.put(u.Scale.Ratio == grid_number{1} ? "pi" : "*pi");
        put_exponent(t, u.Scale.Pi);
      }
      if (n > 0)
        t.put('*');
    }
    else if (n == 0)
      t.put('1');
    if (n > 0)
    {
      if (num == 0 || blades) // only a denominator (s^-1), or a basis vector's order to keep
        atoms(0);
      else
      {
        atoms(1);
        if (num < n)
        {
          t.put('/');
          if (n - num > 1)
            t.put('(');
          atoms(-1);
          if (n - num > 1)
            t.put(')');
        }
      }
    }
    if (scaled)
      t.put(']');
    return true;
  }

  // A reference's kind when it is not its unit's own: none, any, [any] a name, or [any] a recipe (those with a positive
  // exponent first, then '/' and the others, in the recipe's order: by name). Nothing for the unit's own kind.
  constexpr bool write_kind_text(text_out& t, const reference& r)
  {
    if (r == reference_of(r.unit()))
      return true;
    const recipe f{r.derived()};
    if (!has(r.kind()) && f.Size == 0)
    {
      t.put(r.kind_of() ? "any" : "none");
      return true;
    }
    if (r.kind_of())
      t.put("any ");
    if (has(r.kind()))
    {
      t.put(r.kind()->Name);
      return true;
    }
    int pos{0};
    for (std::int8_t i = 0; i < f.Size; ++i)
      pos += f.F[i].Exp > 0;
    bool first{true};
    for (const int sign : {1, -1})
      for (std::int8_t i = 0; i < f.Size; ++i)
      {
        const kind_factor& k{f.F[i]};
        if ((k.Exp > 0) != (sign > 0))
          continue;
        if (!first || (sign < 0 && pos > 0))
          t.put(sign < 0 && pos > 0 ? '/' : '*');
        first = false;
        t.put(k.Kind->Name);
        put_exponent(t, pos > 0 ? k.Exp * sign : k.Exp);
      }
    return true;
  }

  // A point's origin: its name, or 0 for the zero of the dimension.
  constexpr bool write_origin_text(text_out& t, origin_ref o)
  {
    t.put(has(o) ? o->Name : "0");
    return true;
  }

  // ---- For a key ----

  // The reference of a quantity (and origin of a point) that a text names.
  struct quantity_read
  {
    reference        Ref{};
    origin_ref       Origin{&origin_def::none};
    bool             Ok{false};
    std::string_view Expected{};
    std::size_t      At{0}; // which part went wrong: 0 the unit, 1 the kind, 2 the origin
  };
  constexpr quantity_read read_quantity(std::string_view unit, std::string_view kind, std::string_view origin,
                                        const name_sets* names = nullptr)
  {
    quantity_key_reader r{{}, names};
    quantity_read       q;
    unit_value          u;
    if (!r.read_unit(unit, u))
    {
      q.Expected = r.Expected;
      return q;
    }
    if (!(u.Scale.Ratio > 0))
    {
      q.Expected = "a unit with a scale above 0 (a quantity's sign is its number's)";
      return q;
    }
    q.Ref = reference_of(u);
    if (!kind.empty() && !r.read_kind(kind, u, q.Ref))
    {
      q.Expected = r.Expected;
      q.At       = 1;
      return q;
    }
    if (!origin.empty())
    {
      if (!r.read_origin(origin, q.Origin))
      {
        q.Expected = r.Expected;
        q.At       = 2;
        return q;
      }
      if (has(q.Origin) && !(q.Origin->Dim == dimension_of(u)))
      {
        q.Expected = "an origin of the unit's dimension";
        q.At       = 2;
        return q;
      }
    }
    q.Ok = true;
    return q;
  }

  // The canonical texts of a quantity's reference (and a point's origin).
  struct quantity_name_or_none
  {
    quantity_name Name;
    bool          Ok{false};
  };
  constexpr quantity_name_or_none quantity_name_for(const reference& r, origin_ref o, bool point)
  {
    quantity_name_or_none n;
    text_out              tu{n.Name.Unit.Text, sizeof n.Name.Unit.Text};
    text_out              tk{n.Name.Kind.Text, sizeof n.Name.Kind.Text};
    text_out              to{n.Name.Origin.Text, sizeof n.Name.Origin.Text};
    n.Ok = write_unit_text(tu, r.unit()) && write_kind_text(tk, r) && (!point || write_origin_text(to, o));
    return n;
  }

  // A key's quantity texts, as a quantity_name (without the origin: a point's quantity).
  consteval quantity_name quantity_name_of(const id_spec& s, bool origin = true)
  {
    quantity_name n;
    const auto    copy = [](unit_name& out, std::string_view text)
    {
      text_out t{out.Text, sizeof out.Text};
      t.put(text);
    };
    copy(n.Unit, s.Unit);
    copy(n.Kind, s.Kind);
    if (origin)
      copy(n.Origin, s.Origin);
    return n;
  }

  // A quantity's text (canonical or not), read once where it is first used, and its canonical text.
  template <quantity_name T>
  inline constexpr quantity_read quantity_of_name = read_quantity(T.Unit.view(), T.Kind.view(), T.Origin.view());
  template <quantity_name T>
  inline constexpr quantity_name_or_none canonical_name =
    quantity_name_for(quantity_of_name<T>.Ref, quantity_of_name<T>.Origin, !T.Origin.view().empty());

  // The units' reader of a key's quantity text (id/key.hpp: units_marker): the canonical text of the quantity it names.
  template <std::size_t N>
  struct units_reader
  {
  };
  template <std::size_t N>
  units_reader<N> units_marker(text_hook<N>, int);
  template <std::size_t N>
  consteval bool canonical_quantity_text(units_reader<N>, const id_spec& s, quantity_name& q,
                                         std::string_view& expected, std::size_t& at)
  {
    // (The variables above, by substitution: the text is a function argument here.)
    const std::meta::info text{std::meta::reflect_constant(quantity_name_of(s))};
    const quantity_read&  r{std::meta::extract<const quantity_read&>(std::meta::substitute(^^quantity_of_name, {text}))};
    if (!r.Ok)
    {
      expected = r.Expected;
      at       = r.At == 0 ? s.UnitAt : r.At == 1 ? s.KindAt : s.OriginAt;
      return false;
    }
    const quantity_name_or_none& n{
      std::meta::extract<const quantity_name_or_none&>(std::meta::substitute(^^canonical_name, {text}))};
    if (!n.Ok)
    {
      expected = "a unit, kind and origin a text names (a symbol without a space, * / ^ brackets or parentheses; "
                 "names of letters, digits and _)";
      at       = s.UnitAt;
      return false;
    }
    q = n.Name;
    return true;
  }

  consteval quantity_read checked_quantity(const quantity_read& q)
  {
    if (!q.Ok)
      constexpr_error<"units: a quantity's unit, kind or origin is none in q::units (it names none, or several)">();
    return q;
  }
  // The reference (and origin) of a key with a unit.
  template <key K>
  inline constexpr quantity_read key_quantity = checked_quantity(quantity_of_name<quantity_name_of(key_spec<K>)>);
  template <key K>
  inline constexpr reference key_reference = key_quantity<K>.Ref;
  template <key K>
  inline constexpr origin_ref key_origin = key_quantity<K>.Origin;

  // Whether a key spells a quantity on R (a point from origin O): its text reads back to R (and O)
  // where the type is first formed.
  template <reference R, origin_ref O = &origin_def::none, bool Point = false>
  consteval bool reference_has_text()
  {
    constexpr quantity_name_or_none n{quantity_name_for(R, O, Point)};
    if constexpr (!n.Ok)
      return false;
    else
    {
      constexpr quantity_read q{quantity_of_name<n.Name>};
      return q.Ok && q.Ref == R && (!Point || same(q.Origin, O));
    }
  }

  // ---- A unit's key (unit_t<unit_key>) ----

  // A unit's text read: the unit, or what was expected.
  struct unit_read
  {
    unit_value       U{};
    bool             Ok{false};
    std::string_view Expected{};
  };
  consteval unit_read unit_read_of(std::string_view text)
  {
    quantity_key_reader r;
    unit_read           u;
    u.Ok       = r.read_unit(text, u.U);
    u.Expected = r.Expected;
    return u;
  }
  // A unit's canonical text; false when it has none (an empty symbol, a prefix without one).
  consteval bool unit_text_of(const unit_value& u, unit_name& n)
  {
    text_out t{n.Text, sizeof n.Text};
    return write_unit_text(t, u);
  }

  consteval unit_key canonical_unit_key(std::string_view text)
  {
    const unit_read r{unit_read_of(text)};
    unit_name       n;
    if (!r.Ok)
      constexpr_error<"units: unit_t<\"...\"> - the text names no unit in q::units (symbols with powers, joined by "
                      "'*' and '/', each a unit's or a prefixed unit's that a tag names; a scale in brackets)">();
    (void)unit_text_of(r.U, n);
    return written_unit_key(n.view());
  }

  template <unit_key Key>
  consteval unit_value unit_value_of()
  {
    const unit_read r{unit_read_of(Key.view())};
    if (!r.Ok)
      constexpr_error<"units: a unit's text names no unit in q::units here (its symbols are units' in q::units, "
                      "or prefixed units' that a tag names: inline constexpr auto yg = si::yocto(si::gram) in "
                      "q::units)">();
    return r.U;
  }

  // The unit U's text as written; checked_unit_key reads it back as the type's value (one read).
  template <unit_value U>
  consteval unit_key written_key_of()
  {
    unit_name n;
    if (!unit_text_of(U, n))
      constexpr_error<"units: a unit with no text (a symbol of its own that is empty, or a prefix without one)">();
    return written_unit_key(n.view());
  }
  template <unit_value U>
  consteval unit_key checked_unit_key()
  {
    constexpr unit_key k{written_key_of<U>()};
    if (!(unit_t<k>::value == U))
      constexpr_error<"units: this unit has no text that names it - a unit of your own needs a tag in q::units "
                      "with a symbol of its own (a symbol the catalog reads names the catalog's unit)">();
    return k;
  }

  // (The catalog's tables as they are where the tag is declared: a context per definition.)
  template <const unit_def* D>
  struct definition_context
  {
  };
  template <const unit_def* D>
  consteval unit_key named_unit_key()
  {
    const unit_value u{*D};
    unit_name        n;
    if (!unit_text_of(u, n))
      constexpr_error<"units: a unit's symbol has no text">();
    const catalog_list    c{catalog_table<definition_context<D>>()};
    name_found<unit_atom> f;
    for (std::size_t t = 0; t < c.Size && f.Hits == 0; ++t)
      count_units(c.Sets[t].Units.Units, c.Sets[t].Units.Prefixes, c.Sets[t].Units.Size, n.view(), f);
    if (f.Hits != 0 && !(unit_value{f.Found} == u))
      constexpr_error<"units: a unit of your own needs a symbol of its own - the catalog reads this one as its "
                      "unit">();
    return written_unit_key(n.view());
  }

  template <unit_key Key, int P>
  consteval unit_key prefixed_unit_key()
  {
    if (prefix_text(P, true).empty())
      constexpr_error<"units: a prefix without a symbol (10^4) has no text, so no unit of it does">();
    unit_name n;
    text_out  t{n.Text, sizeof n.Text};
    t.put(prefix_text(P, true));
    t.put(Key.view());
    return written_unit_key(n.view());
  }

  // ---- A reference's key (reference_t<reference_key>) ----

  // A reference's text, split: [unit]{kind}, the brackets of a scaled unit inside ([[1/381*ft]]{depth}).
  struct reference_parts
  {
    std::string_view Unit{};
    std::string_view Kind{};
    bool             Ok{false};
  };
  consteval reference_parts reference_parts_of(std::string_view t)
  {
    reference_parts p;
    if (!t.starts_with('['))
      return p;
    std::size_t i{0};
    for (int depth = 0; i < t.size(); ++i)
      if (t[i] == '[')
        ++depth;
      else if (t[i] == ']' && --depth == 0)
        break;
    if (i == t.size())
      return p;
    p.Unit = t.substr(1, i - 1);
    const std::string_view rest{t.substr(i + 1)};
    if (!rest.empty() && (!rest.starts_with('{') || !rest.ends_with('}')))
      return p;
    p.Kind = rest.empty() ? rest : rest.substr(1, rest.size() - 2);
    p.Ok   = true;
    return p;
  }
  // A reference's canonical text; false when it has none.
  consteval bool reference_text_of(const reference& r, unit_name& unit, unit_name& kind)
  {
    const quantity_name_or_none n{quantity_name_for(r, &origin_def::none, false)};
    unit = n.Name.Unit;
    kind = n.Name.Kind;
    return n.Ok;
  }
  consteval reference_key written_reference_key_of(const unit_name& unit, const unit_name& kind)
  {
    char     buffer[sizeof(reference_key::Text)]{};
    text_out t{buffer, sizeof buffer};
    t.put('[');
    t.put(unit.view());
    t.put(']');
    if (!kind.view().empty())
    {
      t.put('{');
      t.put(kind.view());
      t.put('}');
    }
    return written_reference_key({buffer, t.Size});
  }

  consteval reference_key canonical_reference_key(std::string_view text)
  {
    const reference_parts p{reference_parts_of(text)};
    if (!p.Ok)
      constexpr_error<"units: reference_t<\"...\"> - a reference's text is [unit]{kind}: the unit in brackets, then "
                      "the kind in braces when it is not the unit's own">();
    const quantity_read q{read_quantity(p.Unit, p.Kind, {})};
    unit_name           unit, kind;
    if (!q.Ok || !reference_text_of(q.Ref, unit, kind))
      constexpr_error<"units: reference_t<\"...\"> - the text names no unit and kind in q::units">();
    return written_reference_key_of(unit, kind);
  }

  template <reference_key Key>
  consteval reference reference_value_of()
  {
    const reference_parts p{reference_parts_of(Key.view())};
    const quantity_read   q{read_quantity(p.Unit, p.Kind, {})};
    if (!p.Ok || !q.Ok)
      constexpr_error<"units: a reference's text names no unit and kind in q::units here (one of your own: declare "
                      "it in q::units with a name of its own)">();
    return q.Ref;
  }

  // The reference R's text as written; checked_reference_key reads it back as the type's value (one read).
  template <reference R>
  consteval reference_key written_reference_key_for()
  {
    unit_name unit, kind;
    if (!reference_text_of(R, unit, kind))
      constexpr_error<"units: a reference with no text (a unit or kind without a name of its own)">();
    return written_reference_key_of(unit, kind);
  }
  template <reference R>
  consteval reference_key checked_reference_key()
  {
    constexpr reference_key k{written_reference_key_for<R>()};
    if (!(reference_t<k>::value == R))
      constexpr_error<"units: this reference has no text that names it - a unit or kind of your own needs a tag "
                      "in q::units with a name of its own">();
    return k;
  }
} // namespace q::detail

#endif // LIBQ_UNITS_DETAIL_UNIT_KEY_HPP
