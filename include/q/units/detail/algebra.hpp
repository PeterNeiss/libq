// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The compile-time algebra of units.hpp: dimensions, magnitudes, quantity kinds, point origins, units, named units,
// references and the exact unit conversion of a number.
// Internal: include <q/units.hpp> or <q/units/core.hpp>.
// Defines LIBQ_UNITS_WHY_PI, which units/core.hpp undefines.
#ifndef LIBQ_UNITS_DETAIL_ALGEBRA_HPP
#define LIBQ_UNITS_DETAIL_ALGEBRA_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>
#include <q/id/predicates.hpp>
#include <q/units/detail/keys.hpp> // unit_key, reference_key; the tag types declared

#include <algorithm>
#include <compare>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <meta>
#include <ranges>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

// The diagnostic of a π conversion asked to be exact (rescale, in()).
#define LIBQ_UNITS_WHY_PI                                                                        \
  "units: this conversion multiplies by a power of pi, which has no exact grid - round it with " \
  "value_cast<unit, Rep>(q) from <q/units/math.hpp>, Rep declared with a rounding mode"

namespace q
{
  using q::grid_number;

  // The units, kinds, origins and basis vectors a text names live in q::units and the namespaces in it: the
  // catalog's (q::units::si, …) and your own. A text reads nothing elsewhere. q sees them all: si::metre.
  namespace units
  {
  }
  using namespace units;

  // dimension: a product of base dimensions to integer powers.
  // Every base dimension is a base_dimension<"name">: the SI ones (length, mass, time…) and yours (currency,
  // information) alike. Angle is dimensionless, as in SI.
  struct unit_def;

  namespace detail
  {
    // How a basis vector multiplies (basis_vector<"e₁", geometric<+1>>).
    // A geometric one squares to Square (+1, -1 or 0), and two of them anticommute.
    // An inner one squares to 1, and the product of two of them is 0.
    // A polynomial one is a variable: its exponent adds as a unit's does, and it commutes with everything.
    enum class basis_product : std::int8_t { none, geometric, inner, polynomial };

    struct basis_rule
    {
      basis_product Product{basis_product::none};
      std::int8_t   Square{0};

      friend constexpr bool operator==(const basis_rule&, const basis_rule&) = default;
    };

    // A name of a kind or an origin: letters, digits and _ (a quantity's type spells it: [m]{height}, @ice_point).
    constexpr bool identifier_name(std::string_view s)
    {
      for (char c : s)
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'))
          return false;
      return !s.empty();
    }
    // A kind's or an origin's name, checked: one there, and an identifier_name.
    template <q::detail::fixed_string Empty, q::detail::fixed_string Bad>
    constexpr std::string_view checked_name(std::string_view name)
    {
      if (name.empty())
        q::detail::constexpr_error<Empty>();
      if (!identifier_name(name))
        q::detail::constexpr_error<Bad>();
      return name;
    }
    // A unit's symbol (and its ASCII one), as a quantity's type spells it: no space, '*', '/', '^', bracket or
    // parenthesis ([km/h]).
    constexpr std::string_view unit_symbol_of(std::string_view s)
    {
      for (char c : s)
        if (c == ' ' || c == '*' || c == '/' || c == '^' || c == '[' || c == ']' || c == '(' || c == ')')
          constexpr_error<"units: a unit's symbol holds no space, '*', '/', '^', bracket or parenthesis (a "
                          "quantity's type spells it, [km/h])">();
      return s;
    }

    consteval basis_rule geometric_rule(int square)
    {
      if (square != 1 && square != -1 && square != 0)
        q::detail::constexpr_error<"units: a basis vector squares to +1, -1 or 0">();
      return {basis_product::geometric, static_cast<std::int8_t>(square)};
    }
  } // namespace detail

  // geometric<S>: the rule of a basis vector of a geometric algebra, by its square S (+1, -1 or 0).
  template <int Square>
  inline constexpr detail::basis_rule geometric = detail::geometric_rule(Square);

  // inner: the rule of a basis vector of Rⁿ with the dot product: b·b = 1 and b₁·b₂ = 0,
  // so the product of two vectors is their dot product, a number.
  // It is not associative: (b₁b₁)b₂ = b₂, but b₁(b₁b₂) = 0.
  inline constexpr detail::basis_rule inner{detail::basis_product::inner, 1};

  // polynomial: the rule of a polynomial's variable x: x·x = x², and x commutes with everything,
  // so 3 + 2 x + x² is a sum of parts (units/geoalg.hpp); units/polynomial.hpp has its calculus.
  inline constexpr detail::basis_rule polynomial{detail::basis_product::polynomial, 0};

  namespace detail
  {
    // A base dimension: base_dimension<"currency"> (units/detail/define.hpp).
    // A basis vector is one too (see basis_vector): its Rule says how it multiplies, and Vector is its unit.
    // Vector is read only for a basis vector. A vector's exponent (a geometric or an inner one's) is 0 or 1;
    // a polynomial variable's is any, as a unit's.
    struct base_dimension_def
    {
      std::string_view Name;
      basis_rule       Rule{};
      const unit_def*  Vector{};

      [[nodiscard]] constexpr bool basis() const { return Rule.Product != basis_product::none; }
      [[nodiscard]] constexpr bool vector() const { return basis() && Rule.Product != basis_product::polynomial; }
    };
  } // namespace detail

  struct dimension;

  namespace detail
  {
    // The base dimensions of a dimension being computed, in transient vectors: sorted by name, no zero exponents.
    struct exponents
    {
      std::vector<const base_dimension_def*> D;
      std::vector<std::int8_t>               E;

      constexpr exponents() = default;
      constexpr explicit exponents(const dimension& d);
      // b^e merged in: an exponent reaching 0 drops out.
      constexpr void add(const base_dimension_def* b, int e);
      // The dimension of these, interned.
      constexpr dimension intern() const;
    };
  } // namespace detail

  struct dimension
  {
    // The base dimensions, sorted by name, and their exponents (none zero).
    // Interned in static storage with std::define_static_array, as big grid numbers' limbs are,
    // so a dimension holds any number of them.
    // Two arrays of scalars, not one of pairs: GCC 16 cannot intern an array of a class type that equals one
    // already interned.
    const detail::base_dimension_def* const* Base{};
    const std::int8_t*               Exp{};
    std::size_t                      Size{0}; // tested instead of the pointers (see big_int::Size)

    // An exponent past ±127 is an error, not a wrap.
    static constexpr std::int8_t exponent(int e)
    {
      if (e < -127 || e > 127)
        q::detail::constexpr_error<"units: a dimension exponent past 127">();
      return static_cast<std::int8_t>(e);
    }

    // By content: a base dimension is its name (and, for a basis vector, its rule).
    friend constexpr bool operator==(const dimension& a, const dimension& b)
    {
      if (a.Size != b.Size)
        return false;
      for (std::size_t i = 0; i < a.Size; ++i)
        if (a.Base[i]->Name != b.Base[i]->Name || a.Base[i]->Rule != b.Base[i]->Rule || a.Exp[i] != b.Exp[i])
          return false;
      return true;
    }
    friend consteval dimension operator*(const dimension& a, const dimension& b)
    {
      if (b.Size == 0)
        return a;
      if (a.Size == 0)
        return b;
      detail::exponents u{a};
      for (std::size_t i = 0; i < b.Size; ++i)
        u.add(b.Base[i], b.Exp[i]);
      return u.intern();
    }
    // (Merged in one pass, interned once: a * b.pow(-1) interns twice.)
    friend consteval dimension operator/(const dimension& a, const dimension& b)
    {
      if (b.Size == 0)
        return a;
      detail::exponents u{a};
      for (std::size_t i = 0; i < b.Size; ++i)
        u.add(b.Base[i], -b.Exp[i]);
      return u.intern();
    }
    // Merged afresh: a basis vector's exponent is taken mod 2 and drops out at 0.
    consteval dimension pow(int n) const
    {
      detail::exponents u;
      for (std::size_t i = 0; i < Size; ++i)
        u.add(Base[i], Exp[i] * n);
      return u.intern();
    }
    // The n-th root; every exponent must divide.
    consteval dimension root(int n) const
    {
      detail::exponents u{*this};
      for (auto& e : u.E)
      {
        if (e % n != 0)
          q::detail::constexpr_error<"units: the root of a dimension needs exponents it divides">();
        e = static_cast<std::int8_t>(e / n);
      }
      return u.intern();
    }
  };

  namespace detail
  {
    constexpr exponents::exponents(const dimension& d)
    {
      for (std::size_t i = 0; i < d.Size; ++i)
      {
        D.push_back(d.Base[i]);
        E.push_back(d.Exp[i]);
      }
    }

    // A basis vector's exponent is 0 or 1: v·v is a number (its square).
    constexpr int basis_exponent(int e) { return ((e % 2) + 2) % 2; }

    constexpr void exponents::add(const base_dimension_def* b, int e)
    {
      if (b->vector())
        e = basis_exponent(e);
      if (e == 0)
        return;
      std::size_t i{0};
      while (i < D.size() && D[i]->Name < b->Name)
        ++i;
      if (i < D.size() && D[i]->Name == b->Name)
      {
        if (D[i]->Rule != b->Rule)
          q::detail::constexpr_error<"units: two base dimensions of one name differ">();
        E[i] = b->vector() ? static_cast<std::int8_t>(basis_exponent(E[i] + e)) : dimension::exponent(E[i] + e);
        if (E[i] == 0)
        {
          D.erase(D.begin() + i);
          E.erase(E.begin() + i);
        }
        return;
      }
      D.insert(D.begin() + i, b);
      E.insert(E.begin() + i, dimension::exponent(e));
    }

    constexpr dimension exponents::intern() const
    {
      if (D.empty())
        return {};
      if consteval
      {
        const auto names{std::define_static_array(D)};
        return {names.data(), std::define_static_array(E).data(), names.size()};
      }
      else
      {
        q::detail::constexpr_error<"units: a dimension is formed at compile time">();
      }
    }

    // x^e merged into the sorted items[0, size): an item `same` as x takes the summed exponent and drops out at 0;
    // otherwise x goes in at its place by `before`. False when items is full.
    template <class T, std::size_t N, class Same, class Before>
    constexpr bool sorted_add(T (&items)[N], std::int8_t& size, T x, int e, Same same, Before before)
    {
      T* const end{items + size};
      if (T* const it{std::find_if(items, end, [&](const T& y) { return same(y, x); })}; it != end)
      {
        it->Exp = dimension::exponent(it->Exp + e);
        if (it->Exp == 0)
        {
          std::shift_left(it, end, 1);
          items[--size] = {};
        }
        return true;
      }
      if (e == 0)
        return true;
      if (size == static_cast<std::int8_t>(N))
        return false;
      x.Exp = dimension::exponent(e);
      std::int8_t at{size};
      while (at > 0 && before(x, items[at - 1]))
      {
        items[at] = items[at - 1];
        --at;
      }
      items[at] = x;
      ++size;
      return true;
    }
  } // namespace detail

  // The dimension of one base dimension (its exponent 1).
  constexpr dimension dimension_of(const detail::base_dimension_def& b)
  {
    detail::exponents u;
    u.add(&b, 1);
    return u.intern();
  }

  // The dimension of a number.
  inline constexpr dimension dim_one{};

  // Blades: the basis vectors of a dimension (its polynomial variables are not in its blade).
  // A blade's canonical value is the product of its basis vectors in name order;
  // two different basis vectors anticommute and each squares to its Square.
  namespace detail
  {
    // A blade being computed: its basis vectors, sorted by name.
    using blade = std::vector<const base_dimension_def*>;

    constexpr blade blade_of(const dimension& d)
    {
      blade b;
      for (std::size_t i = 0; i < d.Size; ++i)
        if (d.Base[i]->vector())
          b.push_back(d.Base[i]);
      return b;
    }
    // Whether one of d's base dimensions passes the test.
    template <class Test>
    constexpr bool any_base(const dimension& d, Test test)
    {
      for (std::size_t i = 0; i < d.Size; ++i)
        if (test(*d.Base[i]))
          return true;
      return false;
    }
    constexpr bool has_blade(const dimension& d)
    {
      return any_base(d, [](const base_dimension_def& b) { return b.vector(); });
    }
    // Whether d has a basis vector or a polynomial variable.
    constexpr bool has_basis(const dimension& d)
    {
      return any_base(d, [](const base_dimension_def& b) { return b.basis(); });
    }
    constexpr bool has_inner(const dimension& d)
    {
      return any_base(d, [](const base_dimension_def& b) { return b.Rule.Product == basis_product::inner; });
    }
    constexpr bool has_polynomial(const dimension& d)
    {
      return any_base(d, [](const base_dimension_def& b) { return b.Rule.Product == basis_product::polynomial; });
    }
    // The polynomial variables of d and their exponents, by name: the monomial x² y.
    struct monomial_factor
    {
      const base_dimension_def* Var;
      int                       Exp;
    };
    using monomial = std::vector<monomial_factor>;
    constexpr monomial monomial_of(const dimension& d)
    {
      monomial m;
      for (std::size_t i = 0; i < d.Size; ++i)
        if (d.Base[i]->Rule.Product == basis_product::polynomial)
          m.push_back({d.Base[i], d.Exp[i]});
      return m;
    }
    // The order of monomials: by total degree, then by variable (the higher power of the first variable first):
    // 1, x, y, x², x y, y².
    constexpr bool monomial_less(const dimension& a, const dimension& b)
    {
      const monomial x{monomial_of(a)}, y{monomial_of(b)};
      const auto     degree = [](const monomial& m)
      {
        int s{0};
        for (const monomial_factor& f : m)
          s += f.Exp;
        return s;
      };
      if (degree(x) != degree(y))
        return degree(x) < degree(y);
      return std::ranges::lexicographical_compare(x, y,
                                                  [](const monomial_factor& p, const monomial_factor& q)
                                                  { return p.Var->Name != q.Var->Name ? p.Var->Name < q.Var->Name
                                                                                      : p.Exp > q.Exp; });
    }
    // Whether every basis vector of d is a geometric one.
    constexpr bool geometric_only(const dimension& d)
    {
      return !any_base(d, [](const base_dimension_def& b)
                       { return b.basis() && b.Rule.Product != basis_product::geometric; });
    }
    // Whether a and b are equal but for their basis vectors and polynomial variables.
    constexpr bool same_outside_blade(const dimension& a, const dimension& b)
    {
      std::size_t i{0}, j{0};
      for (;;)
      {
        while (i < a.Size && a.Base[i]->basis())
          ++i;
        while (j < b.Size && b.Base[j]->basis())
          ++j;
        if (i == a.Size || j == b.Size)
          return i == a.Size && j == b.Size;
        if (a.Base[i]->Name != b.Base[j]->Name || a.Exp[i] != b.Exp[j])
          return false;
        ++i;
        ++j;
      }
    }

    // The sign s of A·B = s·(A ⊕ B), A and B canonical: -1 for each pair out of name order,
    // times the square of each basis vector in both. 0 when a null vector meets itself
    // or two different inner vectors meet.
    constexpr int blade_sign(const blade& a, const blade& b)
    {
      int s{1};
      for (const base_dimension_def* x : a)
        for (const base_dimension_def* y : b)
        {
          const bool inner_x{x->Rule.Product == basis_product::inner};
          if (inner_x != (y->Rule.Product == basis_product::inner))
            q::detail::constexpr_error<"units: inner and geometric basis vectors do not multiply">();
          if (x->Name == y->Name)
            s *= x->Rule.Square;
          else if (inner_x)
            return 0;
          else if (x->Name > y->Name)
            s = -s;
        }
      return s;
    }
    // a·b into a (the symmetric difference); the sign of the product.
    constexpr int blade_mul(blade& a, const blade& b)
    {
      const int   s{blade_sign(a, b)};
      blade       r;
      std::size_t i{0}, j{0};
      while (i < a.size() || j < b.size())
      {
        if (j == b.size() || (i < a.size() && a[i]->Name < b[j]->Name))
          r.push_back(a[i++]);
        else if (i == a.size() || b[j]->Name < a[i]->Name)
          r.push_back(b[j++]);
        else // in both: v·v is a number
        {
          ++i;
          ++j;
        }
      }
      a = std::move(r);
      return s;
    }
    constexpr int blade_sign(const dimension& a, const dimension& b) { return blade_sign(blade_of(a), blade_of(b)); }
    // B·B: +1 or -1, 0 for a blade with a null vector.
    constexpr int blade_square(const dimension& d)
    {
      const blade b = blade_of(d);
      return blade_sign(b, b);
    }
    // B·B for an inverse, B⁻¹ = B·B²: a null blade has none.
    consteval int inverse_square(const blade& b)
    {
      const int s{blade_sign(b, b)};
      if (s == 0)
        q::detail::constexpr_error<"units: a null blade (a basis vector that squares to 0) has no inverse">();
      return s;
    }
    // The sign of B's reverse, involute and Clifford conjugate, by its grade k:
    // (-1)^(k(k-1)/2), (-1)^k, (-1)^(k(k+1)/2).
    constexpr int grade_of(const dimension& d) { return static_cast<int>(blade_of(d).size()); }
    constexpr int reverse_sign(int k) { return (k * (k - 1) / 2) % 2 == 0 ? 1 : -1; }
    constexpr int involute_sign(int k) { return k % 2 == 0 ? 1 : -1; }
    constexpr int conjugate_sign(int k) { return (k * (k + 1) / 2) % 2 == 0 ? 1 : -1; }
  } // namespace detail

  // magnitude: Ratio·π^Pi, exact.
  struct magnitude
  {
    grid_number Ratio{1};
    std::int8_t Pi{0};

    // A power of π past ±127 is an error, not a wrap (as a dimension exponent is).
    static consteval std::int8_t pi_exponent(int e)
    {
      if (e < -127 || e > 127)
        q::detail::constexpr_error<"units: a pi exponent past 127">();
      return static_cast<std::int8_t>(e);
    }

    friend constexpr bool operator==(const magnitude&, const magnitude&) = default;
    friend consteval magnitude operator*(const magnitude& a, const magnitude& b)
    {
      return {a.Ratio * b.Ratio, pi_exponent(a.Pi + b.Pi)};
    }
    friend consteval magnitude operator/(const magnitude& a, const magnitude& b)
    {
      return {a.Ratio / b.Ratio, pi_exponent(a.Pi - b.Pi)};
    }
    consteval magnitude pow(int n) const
    {
      magnitude r{};
      for (int i = 0; i < (n < 0 ? -n : n); ++i)
        r = r * *this;
      return n < 0 ? magnitude{} / r : r;
    }
    constexpr bool is_one() const { return Ratio == grid_number{1} && Pi == 0; }
  };

  namespace detail
  {
    // mag<r>: a magnitude tag, mag<1000> * si::metre, mag<1_g / 3_g> * …
    template <magnitude M>
    struct mag_t
    {
      static constexpr magnitude value = M;
    };

    template <auto R>
    inline constexpr mag_t<magnitude{grid_number{R}}>    mag{};
    inline constexpr mag_t<magnitude{grid_number{1}, 1}> mag_pi{};
    // A named definition's magnitude, to a power: the catalog multiplies these into a derived constant's,
    // mag<2> * mag_of<elementary_charge_def> / mag_of<planck_constant_def>, forming no unit.
    template <const auto& D, int N = 1>
    inline constexpr mag_t<D.Mag.pow(N)> mag_of{};
  } // namespace detail

  template <magnitude A, magnitude B>
  consteval auto operator*(detail::mag_t<A>, detail::mag_t<B>)
  {
    return detail::mag_t<A * B>{};
  }
  template <magnitude A, magnitude B>
  consteval auto operator/(detail::mag_t<A>, detail::mag_t<B>)
  {
    return detail::mag_t<A / B>{};
  }

  // kind_def: a quantity kind (length, height, speed, energy, torque…).
  // A named kind's definition is a static object (units/detail/define.hpp); the tags users write (isq::height) carry
  // a pointer to it. A kind has a parent (height → altitude → length) or a recipe (speed = length / time), or both
  // (velocity: a speed whose recipe is displacement / duration).
  // Distinct starts a separate kind under its parent: it never converts implicitly across that boundary
  // (angular_measure vs a dimensionless ratio).
  struct kind_def;
  struct origin_def;

  namespace detail
  {
    // A reference to a kind's definition, a static object (a parent kind, a unit's kind, a quantity's kind).
    // None is the named object kind_def::none, never null: a reference is tested by content (detail::has:
    // kind_def::none has no name), never against nullptr, and compared by content, never by address
    // (under GCC's -fsanitize=undefined `&obj == nullptr`, and under -fsanitize=pointer-compare `&a == &b`,
    // is no constant expression). A plain pointer, so that a type which holds one prints and mangles the
    // definition's name: (& q::units::isq::length_def).
    using kind_ref = const kind_def*;

    constexpr bool has(kind_ref k);

    struct kind_factor
    {
      const kind_def* Kind{};
      std::int8_t     Exp{};
      friend constexpr bool operator==(const kind_factor& a, const kind_factor& b);
    };

    inline constexpr std::size_t max_kind_factors = 6;
  } // namespace detail

  // A product of named kinds to integer powers, sorted by name.
  struct recipe
  {
    detail::kind_factor F[detail::max_kind_factors]{};
    std::int8_t Size{0};
    // (Assigned as an lvalue only: an assignment to reference::derived() would change nothing.)
    constexpr recipe& operator=(const recipe&) & = default;
    friend constexpr bool operator==(const recipe& a, const recipe& b)
    {
      return a.Size == b.Size && std::equal(a.F, a.F + a.Size, b.F);
    }
  };

  namespace detail
  {
    // An anonymous kind expression: what length / time is, before it is named.
    struct kind_expr
    {
      recipe    Recipe{};
      dimension Dim{};
    };
  } // namespace detail

  // A kind's options, all optional:
  //   .distinct  true for a kind that never mixes with its siblings, although
  //              they share a dimension (activity and frequency are both 1/s)
  //   .recipe    the quantities it is made of, for a child that has a recipe of
  //              its own (velocity: displacement / duration, under speed)
  struct kind_options
  {
    bool      distinct{false};
    detail::kind_expr recipe{};
  };

  struct kind_def
  {
    std::string_view Name;
    dimension        Dim{};
    detail::kind_ref         Parent{&none};
    recipe           Recipe{};
    bool             Distinct{false};

    // The kind_def that means none: no name. (A static member: an extern variable redeclared inline constexpr
    // crashes GCC 16 under -fmodules-ts, which CMake's module scan turns on with Ninja.)
    static const kind_def none;
    constexpr kind_def() = default;
    // A base quantity: a dimension of its own (length, currency).
    constexpr kind_def(std::string_view name, dimension d) : Name{named(name)}, Dim{d} {}
    // A child of a named kind.
    template <const kind_def* P>
    constexpr kind_def(std::string_view name, kind_t<P>) : Name{named(name)}, Dim{P->Dim}, Parent{P} {}
    // A derived root: named by its recipe.
    constexpr kind_def(std::string_view name, const detail::kind_expr& e)
      : Name{named(name)}, Dim{e.Dim}, Recipe{e.Recipe} {}
    // Any of these with options, as kind<"name", parent, options> takes them:
    // kind_def{"velocity", isq::speed, {.recipe = isq::displacement / isq::duration}}.
    template <class P>
    constexpr kind_def(std::string_view name, const P& parent, const kind_options& o) : kind_def{name, parent}
    {
      Distinct = o.distinct;
      if (o.recipe.Recipe.Size == 0)
        return;
      if (!detail::has(Parent))
        q::detail::constexpr_error<"units: a recipe of its own is for a child of a named kind - "
                                     "kind<\"velocity\", isq::speed, {.recipe = …}>">();
      if (!(o.recipe.Dim == Dim))
        q::detail::constexpr_error<"units: a kind's recipe must have its parent's dimension">();
      Recipe = o.recipe.Recipe;
    }

  private:
    // A kind has a name (kind_def::none is the one without).
    // (Letters, digits and _: a quantity's type spells it, [m]{height}.)
    static constexpr std::string_view named(std::string_view name)
    {
      return detail::checked_name<"units: a kind needs a name",
                                  "units: a kind's name is letters, digits and _ (a quantity's type spells it, "
                                  "[m]{height})">(name);
    }
  };

  inline constexpr kind_def kind_def::none{};

  namespace detail
  {
    // Whether a kind reference names a kind: everything but kind_def::none, the one without a name.
    constexpr bool has(kind_ref k) { return !k->Name.empty(); }

    // Identity by content (see kind_ref).
    // A kind is its name, dimension, recipe, kind boundary and parent chain:
    // a user kind that reuses a name ("length") under another parent is another kind.
    constexpr bool same(kind_ref a, kind_ref b)
    {
      if (!has(a) || !has(b))
        return !has(a) && !has(b);
      if (a->Name != b->Name || !(a->Dim == b->Dim) || a->Distinct != b->Distinct || !(a->Recipe == b->Recipe))
        return false;
      return same(a->Parent, b->Parent);
    }

    constexpr bool operator==(const kind_factor& a, const kind_factor& b)
    {
      return same(a.Kind, b.Kind) && a.Exp == b.Exp;
    }

    // The kind's kind root: the first Distinct kind on the way up, else the root.
    consteval const kind_def* kind_root(const kind_def* s)
    {
      while (!s->Distinct && has(s->Parent))
        s = s->Parent;
      return s;
    }
    // a is s or an ancestor of s within s's kind (not above an Distinct boundary).
    consteval bool is_within_kind_ancestor(const kind_def* s, const kind_def* a)
    {
      for (;;)
      {
        if (same(s, a))
          return true;
        if (s->Distinct || !has(s->Parent))
          return false;
        s = s->Parent;
      }
    }

    // r · f^e, merged and kept sorted by name; an exponent that reaches 0 drops out.
    // Returns false when the recipe is full.
    consteval bool recipe_add(recipe& r, const kind_def* f, int e)
    {
      return sorted_add(
        r.F, r.Size, kind_factor{f, 0}, e,
        [](const kind_factor& a, const kind_factor& b) { return same(a.Kind, b.Kind); },
        [](const kind_factor& a, const kind_factor& b) { return a.Kind->Name < b.Kind->Name; });
    }

    // a · b^sign; false when the product does not fit a recipe.
    consteval bool recipe_merge(recipe& a, const recipe& b, int sign)
    {
      for (std::int8_t i = 0; i < b.Size; ++i)
        if (!recipe_add(a, b.F[i].Kind, b.F[i].Exp * sign))
          return false;
      return true;
    }

    consteval recipe recipe_of(const kind_def* s)
    {
      if (s->Recipe.Size > 0)
        return s->Recipe;
      recipe r{};
      recipe_add(r, s, 1);
      return r;
    }

    // The recipe with every factor replaced by its kind root, summed.
    consteval recipe recipe_by_kind(const recipe& r)
    {
      recipe out{};
      for (std::int8_t i = 0; i < r.Size; ++i)
        recipe_add(out, kind_root(r.F[i].Kind), r.F[i].Exp);
      return out;
    }

    // Each factor of `want` matched by a factor of `have` with the same exponent that is it or descends from it,
    // one to one.
    consteval bool recipe_matches(const recipe& have, const recipe& want)
    {
      if (have.Size != want.Size)
        return false;
      bool used[max_kind_factors]{};
      for (std::int8_t i = 0; i < want.Size; ++i)
      {
        bool found{false};
        for (std::int8_t j = 0; j < have.Size && !found; ++j)
          if (!used[j] && have.F[j].Exp == want.F[i].Exp
              && is_within_kind_ancestor(have.F[j].Kind, want.F[i].Kind))
          {
            used[j] = true;
            found   = true;
          }
        if (!found)
          return false;
      }
      return true;
    }
  } // namespace detail

  template <const kind_def* S>
  struct kind_t
  {
    static constexpr const kind_def* value = S;
    constexpr operator detail::kind_ref() const { return S; } // unit_options{.kind = isq::frequency}
    // isq::height[si::metre], defined after unit_t and reference_t.
    template <class U>
    consteval auto operator[](U) const;
  };

  namespace detail
  {
    // Kind algebra for recipes: length / time, pow<2>(length), inverse(radius).
    template <const kind_def* S>
    consteval kind_expr expr_of(kind_t<S>)
    {
      kind_expr e{};
      recipe_add(e.Recipe, S, 1);
      e.Dim = S->Dim;
      return e;
    }
    consteval kind_expr expr_of(const kind_expr& e) { return e; }

    template <class T>
    concept kind_operand = requires(T t) { expr_of(t); };

    consteval kind_expr kind_combine(const kind_expr& a, const kind_expr& b, int sign)
    {
      kind_expr r{a};
      if (!recipe_merge(r.Recipe, b.Recipe, sign))
        q::detail::constexpr_error<"units: a recipe holds at most 6 factors">();
      r.Dim = sign > 0 ? a.Dim * b.Dim : a.Dim / b.Dim;
      return r;
    }
  } // namespace detail

  template <detail::kind_operand A, detail::kind_operand B>
  consteval detail::kind_expr operator*(A a, B b)
  {
    return detail::kind_combine(detail::expr_of(a), detail::expr_of(b), 1);
  }
  template <detail::kind_operand A, detail::kind_operand B>
  consteval detail::kind_expr operator/(A a, B b)
  {
    return detail::kind_combine(detail::expr_of(a), detail::expr_of(b), -1);
  }
  // Two kinds are equal when their expressions are: one named kind, or one recipe of named kinds
  // (isq::length / isq::duration == isq::length / isq::time).
  template <detail::kind_operand A, detail::kind_operand B>
  consteval bool operator==(A a, B b)
  {
    const detail::kind_expr x{detail::expr_of(a)}, y{detail::expr_of(b)};
    return x.Recipe == y.Recipe && x.Dim == y.Dim;
  }

  template <int N, detail::kind_operand A>
  consteval detail::kind_expr pow(A a)
  {
    detail::kind_expr r{};
    for (int i = 0; i < (N < 0 ? -N : N); ++i)
      r = detail::kind_combine(r, detail::expr_of(a), N < 0 ? -1 : 1);
    return r;
  }
  template <detail::kind_operand A>
  consteval detail::kind_expr inverse(A a)
  {
    return detail::kind_combine(detail::kind_expr{}, detail::expr_of(a), -1);
  }
  // An operand may be a type of q::detail (a kind_expr, a mag_t), whose functions are looked up there.
  namespace detail
  {
    using q::operator*;
    using q::operator/;
    using q::operator==;
    using q::inverse;
    using q::pow;
  } // namespace detail

  // origin_def: where a point's number counts from.
  // An absolute origin (absolute zero) or one at an exact offset from one, in the coherent unit of the dimension
  // (the ice point: absolute zero + 273.15 K).
  // A reference to an origin's definition, as kind_ref is to a kind's: none is origin_def::none, the implicit zero of a
  // dimension, tested by content (detail::has).
  using origin_ref = const origin_def*;

  struct origin_def
  {
    std::string_view Name;
    dimension        Dim{};
    origin_ref       Absolute{&none}; // none for an absolute origin
    grid_number      Offset{0};       // from Absolute, in the coherent unit

    // The origin_def that means none, the implicit zero of a dimension: no name (a static member, as kind_def's).
    static const origin_def none;
    constexpr origin_def() = default;
    // An absolute origin: the zero of a dimension, or of a kind's (absolute zero).
    constexpr origin_def(std::string_view name, dimension d) : Name{named(name)}, Dim{d} {}
    template <const kind_def* K>
    constexpr origin_def(std::string_view name, kind_t<K>) : Name{named(name)}, Dim{K->Dim} {}
    // One at an offset (in the coherent unit) from an absolute origin (the catalog's form, which forms no point):
    // origin_def{"ice_point", &si::absolute_zero_def, 273.15_g}.
    constexpr origin_def(std::string_view name, const origin_def* absolute, grid_number offset)
      : Name{named(name)}, Dim{absolute->Dim}, Absolute{absolute}, Offset{offset}
    {
      if (!absolute->Absolute->Name.empty()) // (by its name, not its address: see detail::has)
        q::detail::constexpr_error<"units: an origin's offset is from an absolute origin">();
    }
    // One at a constant point of another origin: origin_def{"ice_point", si::absolute_zero + 273.15_q * si::kelvin}
    // (defined in units/detail/define.hpp).
    template <class P>
      requires requires(const P& p) { p.quantity_from_origin(); }
    constexpr origin_def(std::string_view name, const P&);

    // An origin has a name (origin_def::none is the one without).
    // (Letters, digits and _: a point's type spells it, @ice_point.)
    static constexpr std::string_view named(std::string_view name)
    {
      return detail::checked_name<"units: an origin needs a name",
                                  "units: an origin's name is letters, digits and _ (a point's type spells it, "
                                  "@ice_point)">(name);
    }
  };

  inline constexpr origin_def origin_def::none{};

  template <origin_ref O>
  struct origin_t
  {
    static constexpr origin_ref value = O;
    constexpr operator origin_ref() const { return O; } // unit_options{.origin = si::ice_point}
  };

  namespace detail
  {
    // Whether an origin reference names an origin: everything but origin_def::none, the one without a name.
    constexpr bool has(origin_ref o) { return !o->Name.empty(); }
    consteval origin_ref absolute_of(origin_ref o) { return has(o) && has(o->Absolute) ? o->Absolute : o; }
    // By content, as same() for kinds and units (see there).
    constexpr bool same(origin_ref a, origin_ref b)
    {
      if (!has(a) || !has(b))
        return !has(a) && !has(b);
      return a->Name == b->Name && a->Dim == b->Dim && a->Offset == b->Offset && same(a->Absolute, b->Absolute);
    }
    consteval grid_number offset_of(origin_ref o)
    {
      return has(o) && has(o->Absolute) ? o->Offset : grid_number{0};
    }

    // A short text held by value (a symbol, a name), so that a type which holds one is structural:
    // a template argument, as in unit<"ftm", …> and {.ascii = "R"}.
    struct symbol_text
    {
      static constexpr std::size_t capacity = 64;
      char                         Text[capacity]{};
      std::uint8_t                 Size{0};

      constexpr symbol_text() = default;
      template <std::size_t N>
      consteval symbol_text(const char (&s)[N]) : Size{static_cast<std::uint8_t>(N - 1)}
      {
        if (N > capacity)
          q::detail::constexpr_error<"units: a symbol or name is at most 63 bytes">();
        for (std::size_t i = 0; i + 1 < N; ++i)
          Text[i] = s[i];
      }
      [[nodiscard]] constexpr std::string_view view() const { return {Text, Size}; }
      [[nodiscard]] constexpr bool empty() const { return Size == 0; }
      friend constexpr bool operator==(const symbol_text&, const symbol_text&) = default;
    };
  } // namespace detail

  // A named unit's options, all optional (designated, in this order):
  //   .ascii         the ASCII symbol ("ohm" for Ω), else the symbol itself
  //   .kind          the quantity kind it measures, else its definition's
  //   .origin        the default origin of its points (℃: the ice point)
  //   .space_before  false for a symbol written against the number (90°)
  struct unit_options
  {
    detail::symbol_text ascii{};
    detail::kind_ref    kind{&kind_def::none};
    origin_ref  origin{&origin_def::none};
    bool        space_before{true};
  };

  namespace detail
  {
    struct unit_atom
    {
      const unit_def* U{};
      std::int8_t     Prefix{0}; // power of ten
      std::int8_t     Exp{0};
      friend constexpr bool operator==(const unit_atom& a, const unit_atom& b);
    };

    inline constexpr std::size_t max_unit_atoms = 6;
  } // namespace detail

  // unit: a product of named units to integer powers, each with an optional decimal prefix (k, m, µ…),
  // times a scale (mag<1000> * m; the common unit of a sum). A structural value: it is the template argument.
  // The atoms in use come first, sorted; an unused one is zero (exponent 0), so the count needs no member of its own
  // and a type name spells none.
  struct unit_value
  {
    detail::unit_atom Atoms[detail::max_unit_atoms]{};
    magnitude Scale{};

    constexpr unit_value() = default;
    constexpr unit_value(const unit_def& u) : Atoms{{&u, 0, 1}} {}
    constexpr explicit unit_value(detail::unit_atom a) : Atoms{a} {} // (by value: see reference)
    // (Assigned as an lvalue only: an assignment to reference::unit() would change nothing.)
    constexpr unit_value& operator=(const unit_value&) & = default;

    // The number of atoms in use.
    [[nodiscard]] constexpr std::int8_t size() const
    {
      std::int8_t n{0};
      while (n < static_cast<std::int8_t>(detail::max_unit_atoms) && Atoms[n].Exp != 0)
        ++n;
      return n;
    }

    friend constexpr bool operator==(const unit_value& a, const unit_value& b)
    {
      const std::int8_t n{a.size()};
      return n == b.size() && a.Scale == b.Scale && std::equal(a.Atoms, a.Atoms + n, b.Atoms);
    }
  };

  // (unit_key, the template argument of a unit's type: units/detail/keys.hpp.)

  namespace detail
  {
    // The unit a key's text names, read where it is first asked.
    template <unit_key Key>
    consteval unit_value unit_value_of();
    // The key of the unit U, checked to read back to U where it is formed.
    template <unit_value U>
    consteval unit_key checked_unit_key();

    consteval unit_key written_unit_key(std::string_view text)
    {
      if (text.size() >= sizeof(unit_key::Text))
        constexpr_error<"units: a unit's text is at most 255 characters">();
      unit_key k;
      for (std::size_t i = 0; i < text.size(); ++i)
        k.Text[i] = text[i];
      return k;
    }
  } // namespace detail

  // A unit's tag. Its type is its canonical text: si::kilo(si::metre) / si::hour is unit_t<unit_key{"km/h"}>, as is
  // unit_t<"km/h">, and value is the unit the text names, read where it is first asked.
  // A named unit's tag (si::metre, unit<"ftm", …>, defined_by<d>, si::kilo(fathom)) holds its definition and its
  // prefix too: a text finds a unit of your own by its tag (units/detail/unit_grammar.hpp: collect_tags).
  // (Named is a flag, not a test of Def: GCC 16 with ASan rejects a null test on a definition's address.)
  template <unit_key Key>
  struct unit_t
  {
    const unit_def* Def{};
    std::int8_t     Prefix{0};
    bool            Named{false};

    static constexpr unit_value value = detail::unit_value_of<Key>();
  };

  // The tag of the unit U (a quantity's Q::unit): q.numerical_value_in(unit_type<Q::unit>{}).
  template <unit_value U>
  using unit_type = unit_t<detail::checked_unit_key<U>()>;

  namespace detail
  {
    // Whether T is a quantity (specialized in units/detail/quantity.hpp).
    template <class T>
    inline constexpr bool is_quantity_v = false;

    // A unit's ASCII symbol, checked as unit_symbol_of checks the symbol.
    constexpr symbol_text checked_ascii(const symbol_text& s)
    {
      (void)unit_symbol_of(s.view());
      return s;
    }
  } // namespace detail

  // unit_def: the definition of a unit with a symbol (m, s, N, Ω, °C), a static object that unit<"sym", …> makes.
  // Its magnitude is relative to the coherent unit of its dimension;
  // Kind (if any) is the quantity kind it measures (Hz: frequency, Bq: activity).
  struct unit_def
  {
    std::string_view Utf8;
    detail::symbol_text      Ascii; // empty: the symbol itself
    dimension        Dim{};
    magnitude        Mag{};
    detail::kind_ref         Kind{&kind_def::none};
    bool             SpaceBefore{true};
    origin_ref       Origin{&origin_def::none}; // the default origin of its points (K: absolute zero)

    // A base unit of a kind: the coherent unit of its dimension, or a scale of it (g: 1/1000 of the coherent kg).
    template <const kind_def* K>
    constexpr unit_def(std::string_view sym, kind_t<K>, unit_options o = {})
      : unit_def{sym, detail::mag_t<magnitude{}>{}, kind_t<K>{}, o} {}
    template <magnitude M, const kind_def* K>
    constexpr unit_def(std::string_view sym, detail::mag_t<M>, kind_t<K>, unit_options o = {})
      : Utf8{detail::unit_symbol_of(sym)}, Ascii{detail::checked_ascii(o.ascii)}, Dim{K->Dim}, Mag{M}, Kind{K},
        SpaceBefore{o.space_before}, Origin{o.origin} {}
    // A unit given by its magnitude and dimension, its kind and origin the options' (the catalog's form:
    // unit_def{"W", detail::mag<1>, q::detail::si_dimension({.L = 2, .M = 1, .T = -3})}, which forms no unit to
    // define one).
    template <magnitude M>
    constexpr unit_def(std::string_view sym, detail::mag_t<M>, dimension d, unit_options o = {})
      : Utf8{detail::unit_symbol_of(sym)}, Ascii{detail::checked_ascii(o.ascii)}, Dim{d}, Mag{M}, Kind{o.kind},
        SpaceBefore{o.space_before}, Origin{o.origin}
    {
      if (detail::has(Kind) && !(Kind->Dim == Dim))
        q::detail::constexpr_error<"units: a unit's kind must have the unit's dimension">();
      if (detail::has(Origin) && !(Origin->Dim == Dim))
        q::detail::constexpr_error<"units: a unit's origin must have the unit's dimension">();
    }
    // A unit defined by others: unit_def{"N", kg * m / s², isq::force}.
    // Its kind is the given one, else .kind, else its one factor's (min: 60 s).
    template <unit_key U>
    constexpr unit_def(std::string_view sym, unit_t<U>, unit_options o = {});
    template <unit_key U, const kind_def* K>
    constexpr unit_def(std::string_view sym, unit_t<U>, kind_t<K>, unit_options o = {});
    // A unit defined by the constant quantity it equals: unit_def{"ftm", 1.8288_q * si::metre}
    // (defined in units/detail/define.hpp).
    template <class Q>
      requires detail::is_quantity_v<Q>
    constexpr unit_def(std::string_view sym, const Q&, unit_options o = {});

    [[nodiscard]] constexpr std::string_view ascii() const { return Ascii.empty() ? Utf8 : Ascii.view(); }

  private:
    friend struct basis_vector_def;
    // A basis vector's unit, its dimension set by basis_vector.
    constexpr unit_def(std::string_view sym, unit_options o)
      : Utf8{detail::unit_symbol_of(sym)}, Ascii{detail::checked_ascii(o.ascii)}, SpaceBefore{o.space_before} {}
  };

  // basis_vector_def: the definition of a basis vector (basis_vector<"e₁", geometric<+1>>):
  // a base dimension of your own and its unit in one static object, with its rule. A geometric one squares to
  // +1, -1 or 0 (a null vector), and two different ones anticommute, so a product of units is again a unit, up to
  // a sign: e₂e₁ = -e₁e₂.
  struct basis_vector_def
  {
    unit_def           Unit;
    detail::base_dimension_def Self;

    consteval basis_vector_def(std::string_view sym, detail::basis_rule rule, unit_options o = {})
      : Unit{sym, o}, Self{sym, rule, &Unit}
    {
      if (rule.Product == detail::basis_product::none)
        q::detail::constexpr_error<"units: a basis vector has a rule - geometric<S>">();
      if (detail::has(o.kind) || detail::has(o.origin))
        q::detail::constexpr_error<"units: a basis vector has no kind or origin">();
      Unit.Dim = dimension_of(Self);
    }
  };

  namespace detail
  {
    // A unit is its symbols, dimension, magnitude, kind and origin.
    constexpr bool same(const unit_def* a, const unit_def* b) // both set
    {
      return a->Utf8 == b->Utf8 && a->ascii() == b->ascii() && a->Dim == b->Dim && a->Mag == b->Mag
             && same(a->Kind, b->Kind) && same(a->Origin, b->Origin);
    }

    constexpr bool operator==(const unit_atom& a, const unit_atom& b)
    {
      return same(a.U, b.U) && a.Prefix == b.Prefix && a.Exp == b.Exp;
    }

    constexpr bool atom_before(const unit_atom& a, const unit_atom& b)
    {
      if (a.U->Utf8 != b.U->Utf8)
        return a.U->Utf8 < b.U->Utf8;
      return a.Prefix < b.Prefix;
    }

    consteval void unit_add(unit_value& u, unit_atom a)
    {
      std::int8_t size{u.size()};
      if (!sorted_add(
            u.Atoms, size, a, a.Exp,
            [](const unit_atom& x, const unit_atom& y) { return same(x.U, y.U) && x.Prefix == y.Prefix; },
            atom_before))
        q::detail::constexpr_error<"units: a unit holds at most 6 factors - name it with unit<\"sym\", …>">();
    }

    // An atom whose named unit holds basis vectors (e₁, i = e₁e₂).
    constexpr bool is_blade_atom(const unit_atom& a) { return has_blade(a.U->Dim); }
    constexpr bool is_basis_atom(const unit_atom& a) { return has_basis(a.U->Dim); }
    constexpr bool has_blade_atoms(const unit_value& u)
    {
      return std::any_of(u.Atoms, u.Atoms + u.size(), [](const unit_atom& a) { return is_blade_atom(a); });
    }

    consteval unit_value blade_unit_mul(const unit_value& a, const unit_value& b, int sign);

    consteval unit_value unit_mul(unit_value a, const unit_value& b, int sign)
    {
      if (has_blade_atoms(a) || has_blade_atoms(b))
        return blade_unit_mul(a, b, sign);
      for (std::int8_t i = 0; i < b.size(); ++i)
      {
        unit_atom t{b.Atoms[i]};
        t.Exp = static_cast<std::int8_t>(t.Exp * sign);
        unit_add(a, t);
      }
      if (!b.Scale.is_one()) // (a symbol's unit has none: no product of grid numbers then)
        a.Scale = sign > 0 ? a.Scale * b.Scale : a.Scale / b.Scale;
      return a;
    }

    consteval unit_value unit_pow(const unit_value& u, int n)
    {
      if (has_blade_atoms(u)) // repeated products: the blades do not commute
      {
        unit_value r{};
        for (int i = 0; i < (n < 0 ? -n : n); ++i)
          r = unit_mul(r, u, n < 0 ? -1 : 1);
        return r;
      }
      unit_value r{};
      for (std::int8_t i = 0; i < u.size(); ++i)
        unit_add(r, {u.Atoms[i].U, u.Atoms[i].Prefix, dimension::exponent(u.Atoms[i].Exp * n)});
      r.Scale = u.Scale.pow(n);
      return r;
    }

    consteval unit_value unit_scaled(unit_value u, const magnitude& m)
    {
      u.Scale = m * u.Scale;
      return u;
    }
    consteval unit_value unit_prefixed(unit_value u, int p)
    {
      u.Atoms[0].Prefix = static_cast<std::int8_t>(p);
      return u;
    }

    consteval magnitude ten_pow(int p)
    {
      magnitude ten{grid_number{10}};
      return ten.pow(p);
    }
  } // namespace detail

  // A unit's dimension, magnitude (relative to the coherent unit of its dimension) and kind.
  consteval dimension dimension_of(const unit_value& u)
  {
    if (u.size() == 1 && u.Atoms[0].Exp == 1) // a named unit: its dimension, interned already
      return u.Atoms[0].U->Dim;
    detail::exponents d;
    for (std::int8_t i = 0; i < u.size(); ++i)
    {
      const dimension& a{u.Atoms[i].U->Dim};
      for (std::size_t j = 0; j < a.Size; ++j)
        d.add(a.Base[j], a.Exp[j] * u.Atoms[i].Exp);
    }
    return d.intern();
  }
  // The same of a constant unit, computed once for each unit: GCC keeps the result of a consteval call, but not of one
  // that interns or reflects, which runs again at every use. A static constexpr variable keeps it.
  // (Only for a result that depends on the template arguments alone: what units are visible depends on where the
  // call is, see readable_units.)
  template <unit_value U>
  consteval dimension dimension_of()
  {
    static constexpr dimension d = dimension_of(U);
    return d;
  }
  namespace detail
  {
    // The sign of the product of u's blade atoms in stored order against the canonical blade of their product:
    // ±1, or 0 for a product that vanishes.
    consteval int atoms_blade_sign(const unit_value& u)
    {
      blade acc;
      int   s{1};
      for (std::int8_t i = 0; i < u.size(); ++i)
      {
        if (!is_blade_atom(u.Atoms[i]))
          continue;
        const blade b = blade_of(u.Atoms[i].U->Dim);
        const int   e = u.Atoms[i].Exp;
        const int   f{e < 0 ? inverse_square(b) : 1};
        for (int k = 0; k < (e < 0 ? -e : e); ++k)
          s *= f * blade_mul(acc, b); // B⁻¹ = B·B²
      }
      return s;
    }
  } // namespace detail

  consteval magnitude magnitude_of(const unit_value& u)
  {
    magnitude m{u.Scale};
    for (std::int8_t i = 0; i < u.size(); ++i)
      m = m * (u.Atoms[i].U->Mag * detail::ten_pow(u.Atoms[i].Prefix)).pow(u.Atoms[i].Exp);
    if (detail::has_blade_atoms(u))
      m = m * magnitude{grid_number{detail::atoms_blade_sign(u)}};
    return m;
  }
  template <unit_value U>
  consteval magnitude magnitude_of() // (once for each unit, as dimension_of<U>)
  {
    static constexpr magnitude m = magnitude_of(U);
    return m;
  }

  namespace detail
  {
    // a·b (sign 1) or a/b (sign -1) of units with blades. The non-blade atoms merge as usual.
    // The blade atoms are kept when they share no basis vector (1·i stays i, i·j stays "i j"),
    // else the blade of the product is spelled by its basis vectors (i·i is 1, e₁·e₁₂₃ is e₂e₃).
    // The scale makes the magnitude the true one, sign included:
    // a negative scale is the number's sign, a zero scale a product that vanishes (ε·ε).
    consteval unit_value blade_unit_mul(const unit_value& a, const unit_value& b, int sign)
    {
      const dimension da{dimension_of(a)}, db{dimension_of(b)};
      blade           bl = blade_of(da);
      const blade     br = blade_of(db);
      int             s{blade_mul(bl, br)};
      if (sign < 0) // B⁻¹ = B·B²
        s *= inverse_square(br);
      const magnitude target{sign > 0 ? magnitude_of(a) * magnitude_of(b) : magnitude_of(a) / magnitude_of(b)};

      unit_value             r{};
      std::vector<unit_atom> blades;
      const auto take = [&](const unit_value& u, int sgn)
      {
        for (std::int8_t i = 0; i < u.size(); ++i)
        {
          unit_atom t{u.Atoms[i]};
          if (is_blade_atom(t))
          {
            t.Exp = 1;
            blades.push_back(t);
          }
          else
          {
            t.Exp = static_cast<std::int8_t>(t.Exp * sgn);
            unit_add(r, t);
          }
        }
      };
      take(a, 1);
      take(b, sign);
      bool disjoint{true};
      for (std::size_t i = 0; i < blades.size() && disjoint; ++i)
        for (std::size_t j = i + 1; j < blades.size() && disjoint; ++j)
        {
          blade x = blade_of(blades[i].U->Dim);
          blade_mul(x, blade_of(blades[j].U->Dim));
          disjoint = x.size() == blade_of(blades[i].U->Dim).size() + blade_of(blades[j].U->Dim).size();
        }
      if (disjoint)
        for (const unit_atom& t : blades)
          unit_add(r, t);
      else
        for (const base_dimension_def* v : bl)
          unit_add(r, unit_atom{v->Vector, 0, 1});
      r.Scale = s == 0 ? magnitude{grid_number{0}} : target * magnitude{grid_number{s}} / magnitude_of(r);
      return r;
    }

    // One named unit (with a prefix too) to the power 1, unscaled: its kind, origin and spacing are the unit's.
    consteval bool is_single_named(const unit_value& u)
    {
      return u.size() == 1 && u.Atoms[0].Exp == 1 && u.Scale.is_one();
    }
    // Whether a quantity's text puts a space before the unit (not before °), and in ASCII (before deg, a word of
    // its own: 90 deg, 30 arcmin).
    consteval bool space_before(const unit_value& u)
    {
      return !(is_single_named(u) && !u.Atoms[0].U->SpaceBefore);
    }
    consteval bool space_before_ascii(const unit_value& u)
    {
      return space_before(u) || u.Atoms[0].U->ascii() != u.Atoms[0].U->Utf8;
    }
  } // namespace detail

  // The kind a unit measures: a named unit's (with a prefix too), else none.
  consteval detail::kind_ref kind_of(const unit_value& u)
  {
    return detail::is_single_named(u) ? u.Atoms[0].U->Kind : &kind_def::none;
  }

  namespace detail
  {
    // The default origin of a unit's points: its named unit's (K, ℃, ℉), else none.
    consteval origin_ref origin_of_unit(const unit_value& u)
    {
      return is_single_named(u) ? u.Atoms[0].U->Origin : &origin_def::none;
    }
    // Two origins at one place: the same absolute origin, the same offset from it (K and mK: absolute zero).
    consteval bool same_place(origin_ref a, origin_ref b)
    {
      return same(absolute_of(a), absolute_of(b)) && offset_of(a) == offset_of(b);
    }

    // The kind a unit defined by U inherits: its one factor's (min: 60 s).
    consteval kind_ref inherited_kind(const unit_value& u)
    {
      return u.size() == 1 && u.Atoms[0].Exp == 1 ? u.Atoms[0].U->Kind : &kind_def::none;
    }
  } // namespace detail

  template <unit_key U>
  constexpr unit_def::unit_def(std::string_view sym, unit_t<U>, unit_options o)
    : Utf8{detail::unit_symbol_of(sym)},
      Ascii{detail::checked_ascii(o.ascii)},
      Dim{dimension_of(unit_t<U>::value)},
      Mag{magnitude_of(unit_t<U>::value)},
      Kind{detail::has(o.kind) ? o.kind : detail::inherited_kind(unit_t<U>::value)},
      SpaceBefore{o.space_before},
      Origin{o.origin}
  {
    if (detail::has(Kind) && !(Kind->Dim == Dim))
      q::detail::constexpr_error<"units: a unit's kind must have the unit's dimension">();
    if (detail::has(Origin) && !(Origin->Dim == Dim))
      q::detail::constexpr_error<"units: a unit's origin must have the unit's dimension">();
    if (detail::has_basis(Dim) && !detail::same_outside_blade(Dim, dim_one))
      q::detail::constexpr_error<"units: a named unit with basis vectors names only a blade - "
                                   "write si::metre * e1, not a unit of both">();
    if (Mag.Ratio == grid_number{0})
      q::detail::constexpr_error<"units: a named unit of a product that vanishes (a null vector "
                                   "squared, or two inner basis vectors)">();
  }
  template <unit_key U, const kind_def* K>
  constexpr unit_def::unit_def(std::string_view sym, unit_t<U>, kind_t<K>, unit_options o)
    : unit_def{sym, unit_t<U>{}, unit_options{o.ascii, K, o.origin, o.space_before}} {}

  // The tag of a definition object: what unit<…>, kind<…> and origin<…> give (units/detail/define.hpp).
  namespace detail
  {
    template <class N>
    consteval const unit_def& def_of(const N& n)
    {
      if constexpr (std::same_as<N, basis_vector_def>)
        return n.Unit;
      else
        return n;
    }

    // A named unit's key: its ASCII symbol, unread (its tag is being declared, so no text can find it yet). A
    // symbol the catalog reads as another unit is an error (units/detail/unit_key.hpp).
    template <const unit_def* D>
    consteval unit_key named_unit_key();
    template <const auto& N>
      requires std::same_as<std::remove_cvref_t<decltype(N)>, unit_def>
            || std::same_as<std::remove_cvref_t<decltype(N)>, basis_vector_def>
    inline constexpr unit_t<named_unit_key<&detail::def_of(N)>()> unit_tag{&detail::def_of(N), 0, true};
    template <const kind_def& S>
    inline constexpr kind_t<&S> kind_tag{};
    template <const origin_def& O>
    inline constexpr origin_t<&O> origin_tag{};
  } // namespace detail

  // The dimensionless unit 1.
  inline constexpr unit_t<detail::written_unit_key("1")> one{};

  // (Two units compare by value, as one of each: units/detail/quantity.hpp.)
  template <unit_key A, unit_key B>
  consteval auto operator*(unit_t<A>, unit_t<B>)
  {
    return unit_type<detail::unit_mul(unit_t<A>::value, unit_t<B>::value, 1)>{};
  }
  template <unit_key A, unit_key B>
  consteval auto operator/(unit_t<A>, unit_t<B>)
  {
    return unit_type<detail::unit_mul(unit_t<A>::value, unit_t<B>::value, -1)>{};
  }
  template <magnitude M, unit_key B>
  consteval auto operator*(detail::mag_t<M>, unit_t<B>)
  {
    return unit_type<detail::unit_scaled(unit_t<B>::value, M)>{};
  }
  template <magnitude M, unit_key B>
  consteval auto operator/(detail::mag_t<M>, unit_t<B>)
  {
    return unit_type<detail::unit_scaled(detail::unit_pow(unit_t<B>::value, -1), M)>{};
  }
  template <unit_key B, magnitude M>
  consteval auto operator*(unit_t<B>, detail::mag_t<M>)
  {
    return unit_type<detail::unit_scaled(unit_t<B>::value, M)>{};
  }
  template <unit_key B, magnitude M>
  consteval auto operator/(unit_t<B>, detail::mag_t<M>)
  {
    return unit_type<detail::unit_scaled(unit_t<B>::value, magnitude{} / M)>{};
  }
  template <int N, unit_key A>
  consteval auto pow(unit_t<A>)
  {
    return unit_type<detail::unit_pow(unit_t<A>::value, N)>{};
  }
  template <unit_key A>
  consteval auto square(unit_t<A>)
  {
    return unit_type<detail::unit_pow(unit_t<A>::value, 2)>{};
  }
  template <unit_key A>
  consteval auto cubic(unit_t<A>)
  {
    return unit_type<detail::unit_pow(unit_t<A>::value, 3)>{};
  }
  template <unit_key A>
  consteval auto inverse(unit_t<A>)
  {
    return unit_type<detail::unit_pow(unit_t<A>::value, -1)>{};
  }

  namespace detail
  {
    // A prefixed unit's key: the prefix's ASCII symbol before the unit's (units/detail/unit_key.hpp).
    template <unit_key Key, int P>
    consteval unit_key prefixed_unit_key();
  } // namespace detail

  // A decimal prefix: si::kilo(si::metre). Only on a named unit's tag, once; the result is a named tag too, so
  // a tag of it names the prefixed unit (inline constexpr auto kftm = si::kilo(ftm)).
  template <int P>
  struct prefix_t
  {
    template <unit_key U>
    consteval auto operator()(unit_t<U> u) const
    {
      if (!u.Named || u.Prefix != 0)
        q::detail::constexpr_error<"units: a prefix applies to a named unit's tag without a prefix "
                                     "(kilo(metre), not kilo(m/s))">();
      return unit_t<detail::prefixed_unit_key<U, P>()>{u.Def, P, true};
    }
  };

  // reference: what a quantity's number means, a unit plus a kind.
  // Its parts (unit(), kind(), kind_of(), derived()):
  //   kind named, kind_of false   isq::height[m]: exactly that kind
  //   kind named, kind_of true    a unit's kind (si::hertz): any kind of its kind
  //   kind none, derived set      a product of kinds (width * height)
  //   kind none, derived empty    any quantity of the unit's dimension (m/s)
  // Equal references are equal members (a kind compares by content), so they are one template argument.
  struct reference
  {
    detail::kind_ref   Kind{&kind_def::none};
    unit_value U{};
    bool       KindOf{false};
    recipe     Derived{}; // (KindOf and Derived last: false and empty drop out of a mangled name)

    constexpr reference() = default;
    // (By value: a member copied from a const object through a reference keeps its const in GCC's template
    // argument, which then differs from an equal one.)
    constexpr reference(detail::kind_ref k, bool any_of_kind, recipe derived, unit_value u)
      : Kind{k}, U{u}, KindOf{any_of_kind}, Derived{derived} {}
    // A unit tag as a reference: id<quantity_key<si::metre, …>>.
    template <unit_key K>
    constexpr reference(unit_t<K>)
      : reference{q::kind_of(unit_t<K>::value), detail::has(q::kind_of(unit_t<K>::value)), recipe{},
                  unit_t<K>::value} {}

    [[nodiscard]] constexpr unit_value unit() const { return U; }
    [[nodiscard]] constexpr detail::kind_ref   kind() const { return Kind; }
    [[nodiscard]] constexpr bool       kind_of() const { return KindOf; }
    [[nodiscard]] constexpr recipe     derived() const { return Derived; }
    // The same kind facts on another unit.
    [[nodiscard]] constexpr reference with_unit(const unit_value& u) const
    {
      return reference{kind(), kind_of(), derived(), u};
    }
    // Any quantity of u's dimension; the empty product of kinds (kind none, KindOf, no recipe: 1 / x starts there).
    [[nodiscard]] static constexpr reference generic(const unit_value& u) { return {&kind_def::none, false, {}, u}; }
    [[nodiscard]] static constexpr reference empty_product() { return {&kind_def::none, true, {}, unit_value{}}; }

    friend constexpr bool operator==(const reference& a, const reference& b)
    {
      return detail::same(a.kind(), b.kind()) && a.kind_of() == b.kind_of() && a.derived() == b.derived()
          && a.unit() == b.unit();
    }
  };

  consteval reference reference_of(const unit_value& u)
  {
    const detail::kind_ref k{kind_of(u)};
    return reference{k, detail::has(k), recipe{}, u};
  }

  // (reference_key, the template argument of a reference tag's type: units/detail/keys.hpp.)

  namespace detail
  {
    // The reference a key's text names, read where it is first asked.
    template <reference_key Key>
    consteval reference reference_value_of();
    // The key of the reference R, checked to read back to R where it is formed.
    template <reference R>
    consteval reference_key checked_reference_key();

    consteval reference_key written_reference_key(std::string_view text)
    {
      if (text.size() >= sizeof(reference_key::Text))
        constexpr_error<"units: a reference's text is at most 511 characters">();
      reference_key k;
      for (std::size_t i = 0; i < text.size(); ++i)
        k.Text[i] = text[i];
      return k;
    }
  } // namespace detail

  // A reference tag (isq::height[si::metre]): a unit with a kind. Its type is its text, and value is the reference
  // the text names, read where it is first asked.
  template <detail::reference_key Key>
  struct reference_t
  {
    static constexpr reference value = detail::reference_value_of<Key>();
    constexpr operator reference() const { return value; }
  };

  namespace detail
  {
    // The tag of the reference R.
    template <reference R>
    using reference_type = reference_t<checked_reference_key<R>()>;

    template <class T>
    inline constexpr bool is_unit_tag_v = false;
    template <unit_key U>
    inline constexpr bool is_unit_tag_v<unit_t<U>> = true;

    template <class T>
    inline constexpr bool is_reference_tag_v = false;
    template <unit_key U>
    inline constexpr bool is_reference_tag_v<unit_t<U>> = true;
    template <reference_key R>
    inline constexpr bool is_reference_tag_v<reference_t<R>> = true;
    template <class T>
    concept reference_tag = is_reference_tag_v<T>;
  } // namespace detail

  // The reference of a tag: a unit_t is the unit with its kind.
  template <unit_key U>
  consteval reference reference_of(unit_t<U>)
  {
    return reference_of(unit_t<U>::value);
  }
  template <detail::reference_key R>
  consteval reference reference_of(reference_t<R>)
  {
    return reference_t<R>::value;
  }

  template <const kind_def* S>
  template <class U>
  consteval auto kind_t<S>::operator[](U) const
  {
    static_assert(detail::is_unit_tag_v<U>, "units: kind[unit] takes a unit");
    constexpr unit_value u{U::value};
    static_assert(dimension_of(u) == S->Dim, "units: kind[unit] - the unit has another dimension than the kind");
    constexpr detail::kind_ref k{kind_of(u)};
    static_assert(!detail::has(k) || detail::same(detail::kind_root(k), detail::kind_root(S)),
                  "units: kind[unit] - the unit measures another kind of quantity (Hz for activity?)");
    return detail::reference_type<reference{S, false, recipe{}, u}>{};
  }

  namespace detail
  {
    // Which kind facts a reference carries.
    consteval bool is_generic(const reference& r) { return !has(r.kind()) && r.derived().Size == 0; }

    // Whether a reference's quantity may convert implicitly to a named kind `to`.
    consteval bool derived_converts_to(const reference& from, const kind_def* to)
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
    consteval bool kind_converts(const reference& from, const reference& to)
    {
      if (is_generic(to)) // a dimension's quantity takes any of its kinds but an Distinct one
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

    // Explicit conversion (kind_cast): any kind of the same dimension, but not across Distinct kinds.
    consteval bool kind_casts(const reference& from, const kind_def* to)
    {
      const kind_ref  fk{has(from.kind()) ? kind_root(from.kind()) : &kind_def::none};
      const kind_def* tk{kind_root(to)};
      if (same(fk, tk))
        return true;
      if (has(fk) && fk->Distinct)
        return false;
      return !tk->Distinct || !has(from.kind());
    }

    // The kind part of a sum's reference; ok = false when the two cannot add.
    struct kind_result
    {
      bool      Ok{false};
      reference R{};
    };

    consteval kind_result common_kind(const reference& a, const reference& b)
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

    // The kind part of a product: named factors multiply into a recipe.
    // (Kind none, KindOf, no recipe) is the empty product: 1 / x starts there.
    consteval reference kind_product(const reference& a, const reference& b, int sign, const unit_value& u)
    {
      const auto empty = [](const reference& r) consteval
      {
        return !has(r.kind()) && r.kind_of() && r.derived().Size == 0;
      };
      if ((is_generic(a) && !empty(a)) || (is_generic(b) && !empty(b)))
        return reference::generic(u);
      const auto factors = [](const reference& r) consteval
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
  } // namespace detail

  // Unit conversion of a number: the value in unit From as a value in unit To, value · mag(From) / mag(To).
  // A rational factor rescales the grid (the raw is kept where the storage allows); a π factor has no exact rescale.
  namespace detail
  {
    template <magnitude M>
    inline constexpr bool exact_factor_v = M.Pi == 0;

    template <magnitude M, num_like V>
    constexpr auto rescale(const V& v)
    {
      static_assert(exact_factor_v<M>, LIBQ_UNITS_WHY_PI);
      if constexpr (M.is_one())
        return v;
      else
      {
        // The product's grid with v's policy: a conversion keeps clamp, wrap and the rounding mode.
        const auto x{v * detail::point_v<M.Ratio>};
        if constexpr (policy_of<decltype(x)> == policy_of<V>)
          return x;
        else
          return with_flags_t<decltype(x), policy_of<V>>::from_raw(x.raw(), unsafe);
      }
    }

    template <unit_value From, unit_value To>
    inline constexpr magnitude conversion_factor = magnitude_of<From>() / magnitude_of<To>();

    // A fixed order of units: fewer atoms first, then by symbol and exponent.
    consteval bool unit_before(const unit_value& a, const unit_value& b)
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

    // The common unit of a sum: the smaller unit when it divides the other (km + m → m),
    // else the smaller unit scaled to the gcd of the magnitudes (ft + m and m + ft → [1/381 ft]);
    // of two spellings of one size, the shorter (J + N m → J). The sum's type is the same either way.
    // A magnitude may carry a sign (e₃₁ := e₃e₁ is -1 of the canonical e₁e₃): sizes compare without it.
    consteval unit_value common_unit(const unit_value& a, const unit_value& b)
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
      u.Scale = u.Scale * magnitude{g / (a_smaller ? sa : sb)};
      return u;
    }

    // Whether rescale<M>(v) forms: num's v · M exists. A pi factor passes, for rescale's static_assert to explain.
    template <magnitude M, class V>
    concept rescale_forms = !exact_factor_v<M> || M.is_one() || requires(const V& v) { v * detail::point_v<M.Ratio>; };

    // Whether a number of V in unit From rescales to unit To.
    template <unit_value From, unit_value To, class V>
    concept rescalable = rescale_forms<conversion_factor<From, To>, V>;

    // Whether num's x Op y exists (Op one of + - % * / = <, the last two for == and <=>).
    template <class X, class Y, char Op>
    concept number_op = (Op == '+' && requires(const X& x, const Y& y) { x + y; })
                     || (Op == '-' && requires(const X& x, const Y& y) { x - y; })
                     || (Op == '%' && requires(const X& x, const Y& y) { x % y; })
                     || (Op == '*' && requires(const X& x, const Y& y) { x * y; })
                     || (Op == '/' && requires(const X& x, const Y& y) { x / y; })
                     || (Op == '=' && requires(const X& x, const Y& y) { x == y; })
                     || (Op == '<' && requires(const X& x, const Y& y) { x <=> y; });

    // Why q.in(To) cannot convert from From, if it cannot: another dimension, or a factor of pi (which value_cast
    // rounds). A deleted overload per reason.
    enum class in_error : unsigned char { none, dimension, pi };
    template <unit_value From, unit_value To>
    consteval in_error in_error_of()
    {
      static constexpr in_error why = [] // (once for each pair, as dimension_of<U>: every overload's constraint asks)
      {
        if (dimension_of<From>() != dimension_of<To>())
          return in_error::dimension;
        if (magnitude_of<From>().Pi != magnitude_of<To>().Pi)
          return in_error::pi;
        return in_error::none;
      }();
      return why;
    }
  } // namespace detail
} // namespace q

#endif // LIBQ_UNITS_DETAIL_ALGEBRA_HPP
