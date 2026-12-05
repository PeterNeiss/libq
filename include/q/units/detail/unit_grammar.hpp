// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The units a text may name (every unit visible where it is read, found by reflection) and the grammar of a
// unit's text: shared by a quantity read from text (units/detail/unit_text.hpp) and a quantity's type spelled as
// text (units/detail/unit_key.hpp).
// Internal: include <q/units.hpp>.
#ifndef LIBQ_UNITS_DETAIL_UNIT_GRAMMAR_HPP
#define LIBQ_UNITS_DETAIL_UNIT_GRAMMAR_HPP

#include <q/id/detail/config.hpp>

#include <q/units/detail/algebra.hpp>

#include <array>
#include <cstddef>
#include <cstdint>
#include <meta>
#include <string_view>
#include <vector>

namespace q::detail
{
  // ---- The units a text may name: every unit visible at the call ----

  // The units a quantity's text may name, interned: named units with their prefixes (a tag of km names km), in
  // groups searched one after another (units/detail/unit_key.hpp: the catalog's tables, then every other unit tag
  // visible where the text is read). A template argument, so each set is a specialization of its own.
  struct unit_set
  {
    const unit_def* const* Units{};
    const std::int8_t*     Prefixes{};
    const std::size_t*     Ends{}; // where each group ends
    std::size_t            Groups{0};
    std::size_t            Size{0};
  };

  // The namespaces searched within q::units: all but detail and reserved names. Unnamed namespaces are searched.
  consteval bool searched_namespace(std::meta::info ns)
  {
    if (std::meta::is_namespace_alias(ns))
      return false;
    if (!std::meta::has_identifier(ns))
      return true;
    const std::string_view name{std::meta::identifier_of(ns)};
    return name != "detail" && !name.starts_with('_');
  }
  // The catalog's namespaces in q::units (units/systems.hpp, units/constants.hpp), which its tables hold.
  // (units/international.hpp has no table: a text finds its units as it finds units of your own.)
  consteval bool catalog_namespace(std::meta::info ns)
  {
    if (!std::meta::has_identifier(ns) || std::meta::parent_of(ns) != ^^q::units)
      return false;
    const std::string_view name{std::meta::identifier_of(ns)};
    return name == "isq" || name == "si" || name == "si2019" || name == "codata2022";
  }

  // The tags' definitions a key's text may name: the units (each with its prefix: a tag of km names km), kinds and
  // origins of every tag variable read.
  struct tag_vectors
  {
    std::vector<unit_atom>         Units; // (exponent 1)
    std::vector<const kind_def*>   Kinds;
    std::vector<const origin_def*> Origins;

    // Each tag once: an atom, kind or origin equal by content to one there is skipped.
    // (Loops written out: a comparison through a function object costs the catalog's walk a call each.)
    consteval void add(unit_atom a)
    {
      a.Exp = 1;
      for (const unit_atom& v : Units)
        if (v.Prefix == a.Prefix && same(v.U, a.U))
          return;
      Units.push_back(a);
    }
    consteval void add(const kind_def* k)
    {
      for (const kind_def* v : Kinds)
        if (same(v, k))
          return;
      Kinds.push_back(k);
    }
    consteval void add(const origin_def* o)
    {
      for (const origin_def* v : Origins)
        if (same(v, o))
          return;
      Origins.push_back(o);
    }
  };

  // A unit tag's fields, read from the tag (a variable) by reflection.
  struct tag_fields
  {
    const unit_def* Def{};
    std::int8_t     Prefix{0};
    bool            Named{false};
  };
  template <const auto& Tag>
  inline constexpr tag_fields tag_fields_of{Tag.Def, Tag.Prefix, Tag.Named};

  // The units, kinds and origins of the tags only (si::metre, isq::height, si::ice_point, defined_by<cent_def>, a
  // one-line unit<"ftm", …>), not of the definition objects: a type named while a definition object is initialized
  // (unit_def cent_def{"ct", 0.01_q * euro}) would read that object before its value exists. A named unit's tag
  // holds its definition (a kind's and an origin's type does), and a tag exists only once its definition does; a
  // product's tag (km/h) names no unit of its own. Every catalog definition has its tag.
  // Basis vectors and polynomial variables are units too here.
  // (but_catalog: leave the catalog's namespaces out, its tables read them; nested: whether to read the
  // namespaces within ns too.)
  consteval void collect_tags(std::meta::info ns, tag_vectors& out, bool but_catalog = false, bool nested = true)
  {
    for (const std::meta::info m : std::meta::members_of(ns, std::meta::access_context::unchecked()))
      if (std::meta::is_namespace(m))
      {
        if (nested && searched_namespace(m) && !(but_catalog && catalog_namespace(m)))
          collect_tags(m, out, but_catalog);
      }
      else if (std::meta::is_variable(m) && std::meta::has_parent(m)) // (not a specialization, which GCC lists)
      {
        const std::meta::info t{std::meta::remove_cvref(std::meta::type_of(m))};
        if (!std::meta::has_template_arguments(t))
          continue;
        const std::meta::info of{std::meta::template_of(t)};
        if (of == ^^unit_t)
        {
          // A named unit's tag: its definition and prefix, from the tag object (a unit's type is its text).
          const tag_fields f{std::meta::extract<tag_fields>(std::meta::substitute(^^tag_fields_of, {m}))};
          if (!f.Named)
            continue;
          // (A unit's kind and origin come with it: base_unit's kind has no tag of its own.)
          out.add(unit_atom{f.Def, f.Prefix, 1});
          if (has(f.Def->Kind))
            out.add(f.Def->Kind);
          if (has(f.Def->Origin))
            out.add(f.Def->Origin);
        }
        else if (of == ^^kind_t)
          out.add(std::meta::extract<const kind_def*>(std::meta::template_arguments_of(t)[0]));
        else if (of == ^^origin_t)
          out.add(std::meta::extract<origin_ref>(std::meta::template_arguments_of(t)[0]));
      }
  }

  // ---- The grammar of a unit's text ----

  inline constexpr int max_text_exponent  = 9;  // |exponent| of one symbol
  inline constexpr int max_text_exponents = 12; // the sum of |exponent| over a unit's symbols
  inline constexpr int text_prefix_bits   = 100; // 10^30, the largest prefix
  inline constexpr std::size_t text_scale_limbs = 4; // a scaled unit's [N/D …]

  struct text_prefix
  {
    std::string_view Sym;
    std::int8_t      Pow;
  };
  // The longest first: da before d.
  inline constexpr text_prefix text_prefixes[] = {
    {"da", 1},  {"q", -30}, {"r", -27}, {"y", -24}, {"z", -21}, {"a", -18}, {"f", -15}, {"p", -12}, {"n", -9},
    {"µ", -6},  {"μ", -6},  {"u", -6},  {"m", -3},  {"c", -2},  {"d", -1},  {"h", 2},   {"k", 3},   {"M", 6},
    {"G", 9},   {"T", 12},  {"P", 15},  {"E", 18},  {"Z", 21},  {"Y", 24},  {"R", 27},  {"Q", 30}};

  // The symbol of the prefix 10^p (the first of the table: µ in UTF-8, u in ASCII); empty for none, and for p = 0.
  constexpr std::string_view prefix_text(int p, bool ascii)
  {
    if (p != 0)
      for (const text_prefix& x : text_prefixes)
        if (x.Pow == p && (!ascii || (x.Sym != "µ" && x.Sym != "μ")))
          return x.Sym;
    return {};
  }

  // The superscript digits and the superscript minus (⁻).
  inline constexpr std::string_view text_superscripts[] = {"⁰", "¹", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹", "⁻"};

  // Whether w is the symbol of the unit u with the prefix p: the prefix's symbol (µ, μ or u for micro) and the
  // unit's ASCII symbol, or its symbol where that is not ASCII (µs, Ω, ℃). A plain symbol with an ASCII one of its
  // own is only printed: Boltzmann's k reads as k_B, so that k stays free (a quaternion's).
  // (The symbol ends w: most units are told apart there, before a prefix is tried.)
  constexpr bool names_unit(const unit_def* u, std::int8_t p, std::string_view w)
  {
    const auto prefix_then = [&](std::string_view sym)
    {
      if (!w.ends_with(sym))
        return false;
      const std::string_view before{w.substr(0, w.size() - sym.size())};
      if (p == 0)
        return before.empty();
      if (before.empty() || before.size() > 2) // a prefix's symbol: one or two bytes (da, µ)
        return false;
      for (const text_prefix& x : text_prefixes)
        if (x.Pow == p && before == x.Sym)
          return true;
      return false;
    };
    if (prefix_then(u->ascii()))
      return true;
    if (!w.ends_with(u->Utf8))
      return false;
    for (char c : u->Utf8)
      if (static_cast<unsigned char>(c) >= 0x80)
        return prefix_then(u->Utf8);
    return false;
  }

  // A separator between a unit's factors at i: a space, '*' or the middle dot; its length in bytes, 0 for none.
  // (The middle dot and the superscripts are two or three bytes from a lead byte past ASCII: a text is read a
  // character at a time, and most of its characters are ASCII, which these tell at once.)
  constexpr std::size_t text_separator(std::string_view t, std::size_t i)
  {
    if (t[i] == ' ' || t[i] == '*')
      return 1;
    return static_cast<unsigned char>(t[i]) >= 0x80 && t.substr(i, 2) == "·" ? 2 : 0;
  }

  // A superscript at i: its digit, 10 for ⁻, -1 for none; len its bytes.
  constexpr int superscript_at(std::string_view t, std::size_t i, std::size_t& len)
  {
    if (i >= t.size() || static_cast<unsigned char>(t[i]) < 0x80)
      return -1;
    for (int d = 0; d < 11; ++d)
      if (t.substr(i, text_superscripts[d].size()) == text_superscripts[d])
      {
        len = text_superscripts[d].size();
        return d;
      }
    return -1;
  }

  // Where a symbol starting at i ends: at a separator, '/', a parenthesis or bracket, '^' or a superscript.
  constexpr std::size_t symbol_end(std::string_view t, std::size_t i)
  {
    std::size_t len{0};
    while (i < t.size() && text_separator(t, i) == 0 && t[i] != '/' && t[i] != '(' && t[i] != ')' && t[i] != '['
           && t[i] != ']' && t[i] != '^' && superscript_at(t, i, len) < 0)
      ++i;
    return i;
  }

  // The exponent after a symbol: ^n, ^-n, or superscript digits after an optional ⁻; 1 when none, 0 when invalid.
  constexpr int read_text_exponent(std::string_view t, std::size_t& i)
  {
    int         sign{1}, e{0}, digits{0};
    std::size_t len{0};
    if (i < t.size() && t[i] == '^')
    {
      ++i;
      if (i < t.size() && (t[i] == '-' || t[i] == '+'))
        sign = t[i++] == '-' ? -1 : 1;
      for (; i < t.size() && t[i] >= '0' && t[i] <= '9' && digits < 3; ++i, ++digits)
        e = e * 10 + (t[i] - '0');
      return digits == 0 || digits == 3 ? 0 : sign * e;
    }
    int d{superscript_at(t, i, len)};
    if (d < 0)
      return 1;
    if (d == 10)
    {
      sign = -1;
      i += len;
      d    = superscript_at(t, i, len);
    }
    for (; d >= 0 && d < 10 && digits < 3; ++digits)
    {
      e = e * 10 + d;
      i += len;
      d = superscript_at(t, i, len);
    }
    return digits == 0 || digits == 3 ? 0 : sign * e;
  }

  // Where a number's text ends, in the grammar parse reads: a sign, then a decimal (digits, '.', ' separators, an
  // e exponent), a 0x hexadecimal (with a p exponent) or a 0b binary number, then /denominator.
  constexpr std::size_t number_text_end(std::string_view t)
  {
    const auto digit = [&](std::size_t i, int base)
    {
      if (i >= t.size())
        return false;
      const char c{t[i]};
      return (c >= '0' && c <= '9' && c - '0' < base)
             || (base == 16 && ((c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')));
    };
    const auto exponent = [&](std::size_t& i, char lower)
    {
      if (i < t.size() && (t[i] == lower || t[i] == lower - 32))
      {
        std::size_t j{i + 1};
        if (j < t.size() && (t[j] == '+' || t[j] == '-'))
          ++j;
        if (digit(j, 10))
        {
          for (i = j; digit(i, 10); ++i)
          {
          }
        }
      }
    };
    const auto number = [&](std::size_t i)
    {
      if (i < t.size() && (t[i] == '+' || t[i] == '-'))
        ++i;
      const int base{t.substr(i, 2) == "0x" || t.substr(i, 2) == "0X"   ? 16
                     : t.substr(i, 2) == "0b" || t.substr(i, 2) == "0B" ? 2
                                                                          : 10};
      if (base != 10)
        i += 2;
      while (digit(i, base) || (i < t.size() && (t[i] == '.' || t[i] == '\'')))
        ++i;
      if (base == 10)
        exponent(i, 'e');
      else if (base == 16)
        exponent(i, 'p');
      return i;
    };
    std::size_t i{number(0)};
    if (i + 1 < t.size() && t[i] == '/' && digit(i + 1, 10))
      i = number(i + 1);
    return i;
  }

  // ---- The syntax of a unit's text, which unit_key.hpp's reader (while compiling) and unit_text.hpp's (at run
  // time) share ----
  //   unit    := plain | '[' scale [separator plain] ']'
  //   plain   := factors ['/' (term | '(' factors ')')] | '1/' (term | '(' factors ')')
  //   factors := term {separator term},   term := symbol [exponent]
  //   scale   := number [π [exponent]] | π [exponent]   (π, pi, or *pi after a number)
  // The syntax only: each reader looks its symbols up (the catalog, a unit set) and reads the scale's number.
  // Expected is what the text lacks where it stops, empty when it reads.

  // A plain unit's terms: each symbol, its exponent as written, and Sign −1 in the denominator.
  struct unit_term
  {
    std::string_view Symbol;
    int              Exp;
    int              Sign;
  };
  struct plain_unit_syntax
  {
    std::array<unit_term, max_text_exponents> Terms{}; // each |Exp| ≥ 1, their sum at most max_text_exponents
    std::size_t                               Size{0};
    std::string_view                          Expected{};
  };
  constexpr plain_unit_syntax read_plain_syntax(std::string_view t)
  {
    plain_unit_syntax p;
    std::size_t       i{0};
    int               total{0};
    const auto        fail = [&](std::string_view expected)
    {
      p.Expected = expected;
      return false;
    };
    const auto term = [&](int sign)
    {
      const std::size_t end{symbol_end(t, i)};
      if (end == i)
        return fail("a unit's symbol");
      const std::string_view symbol{t.substr(i, end - i)};
      i = end;
      const int e{read_text_exponent(t, i)};
      total += e < 0 ? -e : e;
      if (e == 0 || e > max_text_exponent || e < -max_text_exponent || total > max_text_exponents)
        return fail("an exponent of at most 9, 12 over the unit");
      p.Terms[p.Size++] = {symbol, e, sign};
      return true;
    };
    const auto factors = [&](int sign)
    {
      if (!term(sign))
        return false;
      while (i < t.size())
      {
        const std::size_t s{text_separator(t, i)};
        if (s == 0)
          break;
        i += s;
        if (!term(sign))
          return false;
      }
      return true;
    };
    const auto read = [&]
    {
      const bool numerator{!t.starts_with("1/")};
      if (numerator && !factors(1))
        return false;
      if (!numerator || (i < t.size() && t[i] == '/'))
      {
        i += numerator ? 1 : 2;
        if (i < t.size() && t[i] == '(')
        {
          ++i;
          if (!factors(-1))
            return false;
          if (i >= t.size() || t[i] != ')')
            return fail("')' to close the denominator");
          ++i;
        }
        else if (!term(-1))
          return false;
      }
      return i == t.size() || fail("the end of the unit, '*' or '/'");
    };
    read();
    return p;
  }

  // A scaled unit's inner text: the scale's number (empty for none) and power of π, then the unit after a separator.
  struct unit_scale_syntax
  {
    std::string_view Number{};
    int              Pi{0};
    bool             HasUnit{false};
    std::string_view Unit{};
    std::string_view Expected{};
  };
  constexpr unit_scale_syntax read_scale_syntax(std::string_view t)
  {
    unit_scale_syntax      c;
    const auto             fail = [&](std::string_view expected)
    {
      c.Expected = expected;
      return c;
    };
    std::size_t            i{number_text_end(t)};
    const std::string_view rest{t.substr(i)};
    const std::size_t      pi{rest.starts_with("π") || rest.starts_with("pi") ? std::size_t{2}
                              : i > 0 && rest.starts_with("*pi")             ? std::size_t{3}
                                                                              : std::size_t{0}};
    c.Number = t.substr(0, i);
    if (pi != 0)
    {
      i += pi;
      c.Pi = read_text_exponent(t, i);
      if (c.Pi == 0)
        return fail("an exponent of pi");
    }
    else if (i == 0)
      return fail("a scale: a number, pi, or both");
    if (i < t.size())
    {
      const std::size_t sep{text_separator(t, i)};
      if (sep == 0)
        return fail("'*' and the unit");
      c.HasUnit = true;
      c.Unit    = t.substr(i + sep);
    }
    return c;
  }
} // namespace q::detail

#endif // LIBQ_UNITS_DETAIL_UNIT_GRAMMAR_HPP
