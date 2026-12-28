// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Internal: include <q/dynid.hpp>, not this.
#ifndef LIBQ_ID_DETAIL_DYN_TYPE_HPP
#define LIBQ_ID_DETAIL_DYN_TYPE_HPP

#include <q/id/detail/config.hpp>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/units/core.hpp>
#include <q/units/detail/unit_text.hpp>
#include <q/units/io.hpp>

#include <cstddef>
#include <cstdint>
#include <expected>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>

// LIBQ_DYNID_TYPE_BITS: the bits of a dynid's 64 that number its type, 4 to 20. The first 2^bits types of a run fit
// into them, and the 63 - bits left hold a value; further types and larger values are allocated.
// The number is part of dynid's name for the linker: source files that disagree do not link.
#if !defined(LIBQ_DYNID_TYPE_BITS)
  #define LIBQ_DYNID_TYPE_BITS 10
#endif
#if LIBQ_DYNID_TYPE_BITS < 4 || LIBQ_DYNID_TYPE_BITS > 20
  #error "LIBQ_DYNID_TYPE_BITS: a dynid takes 4 to 20 bits for its type"
#endif
#define LIBQ_DYNID_JOIN_2(a, b) a##b
#define LIBQ_DYNID_JOIN(a, b)   LIBQ_DYNID_JOIN_2(a, b)
#define LIBQ_DYNID_VERSION      LIBQ_DYNID_JOIN(type_bits_, LIBQ_DYNID_TYPE_BITS)

// The types that exist only at run time, for dynid: a table of them, the word that holds a type and a value, and the
// exact operations. An exact value of any size is a grid_number, held by a run_time_numbers while an operation runs.
namespace q::detail
{
  inline namespace LIBQ_DYNID_VERSION
  {
    inline constexpr int dyn_type_bits  = LIBQ_DYNID_TYPE_BITS;
    inline constexpr int dyn_value_bits = 63 - dyn_type_bits;
    // A fraction within the value's bits: a signed numerator above an unsigned denominator.
    inline constexpr int dyn_den_bits = (dyn_value_bits - 1) / 2;

    // ---- Types ----

    // What a type's numbers count: nothing (a number), a unit, or a point's distance from an origin in a unit.
    struct dyn_meaning
    {
      reference  Ref{};
      origin_ref Origin{&origin_def::none};
      bool       Quantity{false};
      bool       Point{false}; // then Quantity too
    };

    // What a type is, apart from what an operation reads each time.
    struct dyn_details
    {
      grid        Grid;
      dyn_meaning Meaning;
      std::string Text;        // the canonical text of the id
      grid_number Zero;        // a lattice's value is Zero + count·Notch: 0, or Lower off the multiples and on points
      grid_int    Lo, Hi;      // the counts of a lattice's limits
      int         Decimals{0}; // those every value prints with (fixed_decimals)
    };
    // (All zero bits are the type "[0]", number 0: a default dynid needs no table.)
    struct dyn_type
    {
      const dyn_details* Details{nullptr};
      policy_flag        Policy{0};
      std::uint32_t      Number{0};
      bool               Continuous{false}; // its values are fractions, not counts
    };

    // The first types, by number.
    [[gnu::visibility("default")]] inline constinit dyn_type dyn_first_types[std::size_t{1} << dyn_type_bits]{};

    // The characters a number past 64 bits takes at most: hexadecimal, 0x and a sign.
    constexpr std::size_t text_size(const grid_number& n)
    {
      if (n.fits_rational())
        return 48;
      const big_rational b{n.big()};
      return static_cast<std::size_t>(b.Num.bit_width() + b.Den.bit_width()) / 4 + 48;
    }
    // What write puts into a text of at most size characters.
    template <class Write>
    std::string written(std::size_t size, Write write)
    {
      std::string out(size, '\0');
      text_out    t{out.data(), out.size()};
      write(t);
      out.resize(t.Size);
      return out;
    }
    inline std::string grid_text(const grid& g, policy_flag p, const dyn_meaning& m)
    {
      // (Six units or kinds with symbols and names of at most 63 characters, a prefix and an exponent.)
      std::string unit, kind, origin;
      if (m.Quantity)
      {
        unit = written(512 + text_size(m.Ref.unit().Scale.Ratio),
                       [&](text_out& t) { (void)write_unit_text(t, m.Ref.unit()); });
        std::size_t names{m.Ref.kind()->Name.size()};
        for (const kind_factor& f : m.Ref.derived().F)
          names += f.Kind != nullptr ? f.Kind->Name.size() : 0;
        kind = written(names + 64, [&](text_out& t) { write_kind_text(t, m.Ref); });
        if (m.Point)
          origin = has(m.Origin) ? std::string{m.Origin->Name} : "0";
      }
      return written(3 * (text_size(g.Lower) + text_size(g.Upper) + text_size(g.Notch)) + text_size(g.MaxDenominator)
                       + 128 + unit.size() + kind.size() + origin.size(),
                     [&](text_out& t) { write_id_text(t, g, p, unit, kind, origin); });
    }

    // n, held by the innermost run_time_numbers.
    inline grid_int held(const grid_int& n)
    {
      return n.fits_limb() ? n : grid_int::from_mag(n.magnitude(), n.negative());
    }
    inline grid_number held(const grid_number& n)
    {
      if (n.fits_rational())
        return n;
      const big_rational b{n.big()};
      big_rational       r;
      r.Num = held(b.Num);
      r.Den = held(b.Den);
      return grid_number{r};
    }
    inline dyn_meaning held(dyn_meaning m)
    {
      unit_value u{m.Ref.unit()};
      u.Scale.Ratio = held(u.Scale.Ratio);
      m.Ref         = m.Ref.with_unit(u);
      return m;
    }

    // floor(n / d) and the rest, 0 ≤ Rest < d.
    struct floor_result
    {
      grid_int Quot, Rest;
    };
    inline floor_result floor_div(const grid_int& n, const grid_int& d)
    {
      const auto r{grid_int::divmod(n, d)};
      return r.Remainder.negative() ? floor_result{grid_int::sub(r.Quotient, 1), grid_int::add(r.Remainder, d)}
                                    : floor_result{r.Quotient, r.Remainder};
    }
    inline floor_result floor_div(const grid_number& a, const grid_number& b) // (Rest in units of its own)
    {
      return floor_div(grid_int::mul(grid_numerator(a), grid_denominator(b)),
                       grid_int::mul(grid_denominator(a), grid_numerator(b)));
    }

    // Every type of the program, by its text. Never destroyed: a static dynid may outlive any object.
    // (Visible, so that shared libraries of one program use one table.)
    class [[gnu::visibility("default")]] dyn_types
    {
    public:
      static const dyn_type& of(const grid& g, policy_flag p, const dyn_meaning& m = {})
      {
        const run_time_numbers scratch;
        const std::string      text{grid_text(g, p, m)};
        dyn_types&        t{all()};
        const std::scoped_lock lock{t.Lock};
        if (const auto it{t.ByText.find(text)}; it != t.ByText.end())
          return *it->second;
        return t.add(g, p, m, text);
      }
      // The type numbered 0.
      static const dyn_type& zero()
      {
        (void)all();
        return dyn_first_types[0];
      }

    private:
      std::mutex                                            Lock;
      std::unordered_map<std::string_view, const dyn_type*> ByText;

      dyn_types() { add(grid{0}, 0, {}, "[0]"); }

      static dyn_types& all()
      {
        static dyn_types& t{*new dyn_types};
        return t;
      }

      const dyn_type& add(const grid& g, policy_flag p, const dyn_meaning& m, const std::string& text)
      {
        const run_time_numbers scratch;
        const grid_number      zero{g.Notch != 0 && g.anchored() ? grid_number{} : g.Lower};
        const bool             lattice{!continuous_grid(g) && g.Notch != 0};
        const auto             count = [&](const grid_number& limit)
        { return lattice ? floor_div(grid_number::sub(limit, zero), g.Notch).Quot : grid_int{}; };
        const grid_int         lo{count(g.Lower)}, hi{count(g.Upper)};
        const int              decimals{decimals_of(g)};

        // What the type keeps, and only that, stays until the program ends.
        run_time_numbers numbers;
        auto             d{std::make_unique<dyn_details>()};
        d->Grid.Lower          = held(g.Lower);
        d->Grid.Upper          = held(g.Upper);
        d->Grid.Notch          = held(g.Notch);
        d->Grid.MaxDenominator = held(g.MaxDenominator);
        d->Meaning             = held(m);
        d->Text                = text;
        d->Zero                = continuous_grid(g) ? grid_number{} : held(zero);
        d->Lo                  = held(lo);
        d->Hi                  = held(hi);
        d->Decimals            = decimals;
        const std::size_t n{ByText.size()};
        const dyn_type    t{d.get(), p, static_cast<std::uint32_t>(n), continuous_grid(g)};
        const dyn_type*   at;
        if (n < std::size(dyn_first_types))
          at = &(dyn_first_types[n] = t);
        else
          at = new dyn_type{t};
        ByText.emplace(d->Text, at);
        (void)d.release();
        numbers.keep();
        return *at;
      }

      // The decimals of a decimal lattice (io.hpp's fixed_decimals), 0 for any other grid.
      static int decimals_of(const grid& g)
      {
        if (g.Notch == 0)
          return 0;
        big::mag   q{grid_denominator(value_unit_of(g)).magnitude()};
        const auto strip = [&](std::uint64_t f)
        {
          for (int k = 0;; ++k)
          {
            const auto r{big::divmod(q, big::mag{f})};
            if (!r.Remainder.empty())
              return k;
            q = r.Quotient;
          }
        };
        const int two{strip(2)}, five{strip(5)};
        return five > 0 && q == big::mag{1} ? std::max(two, five) : 0;
      }
    };

    // (The type "[0]" before the table exists.)
    inline const dyn_details& details(const dyn_type& t)
    {
      return t.Details != nullptr ? *t.Details : *dyn_types::zero().Details;
    }

    // ---- The word ----

    // A dynid's 8 bytes: bit 0 set, the type's number and the value, or the address of a block that holds both.
    // A lattice's value is its count of notches from the origin, a continuous grid's a fraction in lowest terms.
    struct dyn_block
    {
      const dyn_type* Type;
      std::int64_t    Num; // the count, or the numerator …
      std::uint64_t   Den; // … and the denominator (1 for a count)
      std::uint32_t   NumLimbs, DenLimbs; // or their limbs, which follow; 0 and 0 where Num and Den hold them
      bool            Negative;

      std::uint64_t*       limbs() { return reinterpret_cast<std::uint64_t*>(this + 1); }
      const std::uint64_t* limbs() const { return reinterpret_cast<const std::uint64_t*>(this + 1); }
      std::size_t          size() const { return sizeof(dyn_block) + (NumLimbs + std::size_t{DenLimbs}) * 8; }
    };

    using dyn_word = std::uint64_t;

    constexpr bool   inline_word(dyn_word w) noexcept { return (w & 1) != 0; }
    inline dyn_block* block_of(dyn_word w) noexcept { return reinterpret_cast<dyn_block*>(w); }

    inline dyn_word copy_word(dyn_word w)
    {
      if (inline_word(w))
        return w;
      const std::size_t n{block_of(w)->size()};
      return reinterpret_cast<dyn_word>(__builtin_memcpy(::operator new(n), block_of(w), n));
    }
    inline void free_word(dyn_word w) noexcept
    {
      if (!inline_word(w))
        ::operator delete(block_of(w));
    }

    inline const dyn_type& type_of(dyn_word w) noexcept
    {
      return inline_word(w) ? dyn_first_types[(w >> 1) & ((dyn_word{1} << dyn_type_bits) - 1)] : *block_of(w)->Type;
    }

    // v's value bits, where they hold it.
    constexpr bool fits_signed(std::int64_t v, int bits) noexcept
    {
      return v >= -(std::int64_t{1} << (bits - 1)) && v < (std::int64_t{1} << (bits - 1));
    }
    constexpr dyn_word inline_value(std::uint32_t number, std::int64_t v) noexcept
    {
      return (static_cast<dyn_word>(v) << (1 + dyn_type_bits)) | (dyn_word{number} << 1) | 1;
    }
    constexpr bool inline_type(std::uint32_t number) noexcept { return number < (std::uint32_t{1} << dyn_type_bits); }

    inline dyn_word new_block(const dyn_type& t, std::int64_t num, std::uint64_t den)
    {
      return reinterpret_cast<dyn_word>(::new (::operator new(sizeof(dyn_block))) dyn_block{&t, num, den, 0, 0, false});
    }
    inline dyn_word count_word(const dyn_type& t, std::int64_t count)
    {
      if (inline_type(t.Number) && fits_signed(count, dyn_value_bits)) [[likely]]
        return inline_value(t.Number, count);
      return new_block(t, count, 1);
    }
    inline dyn_word fraction_word(const dyn_type& t, std::int64_t num, std::uint64_t den)
    {
      if (inline_type(t.Number) && fits_signed(num, dyn_value_bits - dyn_den_bits) && den < (1ull << dyn_den_bits))
        [[likely]]
        return inline_value(t.Number,
                            static_cast<std::int64_t>((static_cast<std::uint64_t>(num) << dyn_den_bits) | den));
      return new_block(t, num, den);
    }

    // A word's value, where 64 bits hold it.
    struct dyn_small
    {
      std::int64_t  Num;
      std::uint64_t Den;
      bool          Ok;
    };
    inline dyn_small small_of(dyn_word w, const dyn_type& t) noexcept
    {
      if (inline_word(w)) [[likely]]
      {
        const std::int64_t v{static_cast<std::int64_t>(w) >> (1 + dyn_type_bits)};
        if (!t.Continuous)
          return {v, 1, true};
        return {v >> dyn_den_bits, static_cast<std::uint64_t>(v) & ((1ull << dyn_den_bits) - 1), true};
      }
      const dyn_block& b{*block_of(w)};
      return {b.Num, b.Den, b.NumLimbs == 0};
    }

    // ---- Exact values ----

    inline grid_number exact_value(dyn_word w)
    {
      const dyn_type& t{type_of(w)};
      const dyn_small s{small_of(w, t)};
      grid_int        num{s.Num}, den{s.Den};
      if (!s.Ok)
      {
        const dyn_block& b{*block_of(w)};
        num = grid_int::from_mag(big::mag(b.limbs(), b.limbs() + b.NumLimbs), b.Negative);
        den = grid_int::from_mag(big::mag(b.limbs() + b.NumLimbs, b.limbs() + b.NumLimbs + b.DenLimbs), false);
      }
      if (t.Continuous)
        return grid_number{num, den};
      const dyn_details& d{details(t)};
      return grid_number::add(d.Zero, grid_number::mul(grid_number{num}, d.Grid.Notch));
    }

    // The word of v, a value of t.
    inline dyn_word exact_word(const dyn_type& t, const grid_number& v)
    {
      const dyn_details& d{details(t)};
      grid_int           num, den{1};
      if (t.Continuous)
      {
        num = grid_numerator(v);
        den = grid_denominator(v);
      }
      else if (d.Grid.Notch != 0)
        num = floor_div(grid_number::sub(v, d.Zero), d.Grid.Notch).Quot;
      if (num.fits<std::int64_t>() && den.fits_limb())
        return t.Continuous ? fraction_word(t, static_cast<std::int64_t>(num), den.Small)
                            : count_word(t, static_cast<std::int64_t>(num));
      const big::mag  n{num.magnitude()}, m{den.magnitude()};
      const dyn_block b{&t, 0, 1, static_cast<std::uint32_t>(n.size()), static_cast<std::uint32_t>(m.size()),
                        num.negative()};
      auto* const     p{::new (::operator new(b.size())) dyn_block{b}};
      std::ranges::copy(m, std::ranges::copy(n, p->limbs()).out);
      return reinterpret_cast<dyn_word>(p);
    }

    // x rounded onto the fractions with denominator at most max, as wide_value.hpp's round_to_denominator does.
    inline grid_number exact_to_denominator(const grid_number& x, const grid_int& max, round_mode m)
    {
      using I = grid_int;
      const bool neg{x.negative()};
      const I    n{abs(grid_numerator(x))}, d{grid_denominator(x)};
      if (d <= max)
        return x;
      I lp{I::quot(n, d)}, lq{1}, up{I::add(lp, 1)}, uq{1}; // the neighbours of |x|, by the Stern-Brocot tree
      for (;;)
      {
        const I mp{I::add(lp, up)}, mq{I::add(lq, uq)};
        if (max < mq)
          break;
        const bool below{I::mul(n, mq) < I::mul(mp, d)}; // (never equal: x's denominator passes max)
        I&         p{below ? up : lp};
        I&         q{below ? uq : lq};
        const I&   op{below ? lp : up};
        const I&   oq{below ? lq : uq};
        const I    a{abs(I::sub(I::mul(p, d), I::mul(n, q)))}, b{abs(I::sub(I::mul(op, d), I::mul(n, oq)))};
        I          k{I::quot(I::sub(a, 1), b)};
        if (const I most{I::quot(I::sub(max, q), oq)}; most < k)
          k = most;
        p = I::add(p, I::mul(k, op));
        q = I::add(q, I::mul(k, oq));
      }
      bool upper{false};
      switch (m)
      {
        case round_mode::floor:
          upper = neg;
          break;
        case round_mode::ceil:
          upper = !neg;
          break;
        case round_mode::trunc:
          break;
        default:
        {
          const I    below{I::mul(I::sub(I::mul(n, lq), I::mul(lp, d)), uq)};
          const I    above{I::mul(I::sub(I::mul(up, d), I::mul(n, uq)), lq)};
          const auto even = [](const I& v) { return (v.template truncate_to<std::uint64_t>() & 1) == 0; };
          if (below != above)
            upper = above < below;
          else
            upper = m == round_mode::nearest || even(up) || (!even(lp) && uq < lq);
        }
      }
      const grid_number r{upper ? grid_number{up, uq} : grid_number{lp, lq}};
      return neg ? grid_number::neg(r) : r;
    }

    // Whether a number rounds up to its next integer: it is rest/unit above the one below (0 < rest < unit),
    // which is odd or even.
    inline bool exact_rounds_up(round_mode m, bool negative, const grid_int& rest, const grid_int& unit, bool odd)
    {
      const grid_int        other{grid_int::sub(unit, rest)};
      const remainder_class c{m != round_mode::nearest && m != round_mode::half_even ? remainder_class::below_half
                              : rest < other                                         ? remainder_class::below_half
                              : other < rest                                         ? remainder_class::above_half
                                                                                     : remainder_class::half};
      return rounds_up(m, negative, c, odd);
    }

    // What a store of v into the type t gives under the flags p: rounded, then checked, clamped or folded, as an id's
    // store does (assign_exact.hpp). An unsafe type's value out of range is reported, not undefined.
    inline std::expected<grid_number, error> exact_store(const dyn_type& t, const grid_number& v, policy_flag p)
    {
      const dyn_details& d{details(t)};
      const grid&        g{d.Grid};
      const bool         rounds{has_flag(p, snap)};
      if (t.Continuous)
      {
        const grid_int max{grid_numerator(g.MaxDenominator)};
        const auto     onto = [&](const grid_number& x) -> std::expected<grid_number, error>
        {
          if (grid_denominator(x) <= max)
            return x;
          if (!rounds)
            return std::unexpected{error::rounding_error};
          return exact_to_denominator(x, max, rounding_of(p));
        };
        const grid_number x{rounds ? exact_to_denominator(v, max, rounding_of(p)) : v};
        if (g.Lower <= x && x <= g.Upper)
          return onto(x);
        if (has_flag(p, clamp))
          return x < g.Lower ? g.Lower : g.Upper;
        if (!has_flag(p, wrap))
          return std::unexpected{error::overflow};
        const grid_number span{grid_number::sub(g.Upper, g.Lower)};
        const grid_int    turns{floor_div(grid_number::sub(x, g.Lower), span).Quot};
        return onto(grid_number::sub(x, grid_number::mul(grid_number{turns}, span)));
      }
      if (g.Lower == g.Upper)
      {
        if (v == g.Lower || has_flag(p, clamp))
          return g.Lower;
        return std::unexpected{error::overflow};
      }
      // The slot from Lower, rounded in value space (rounds_up).
      const grid_number offset{grid_number::sub(v, g.Lower)};
      const grid_int    unit{grid_int::mul(grid_denominator(offset), grid_numerator(g.Notch))};
      auto [slot, rest] = floor_div(grid_int::mul(grid_numerator(offset), grid_denominator(g.Notch)), unit);
      const bool exact{rest.is_zero()};
      if (!exact && rounds)
      {
        const grid_int index{grid_int::add(slot, floor_div(g.Lower, g.Notch).Quot)};
        const bool     odd{(index.template truncate_to<std::uint64_t>() & 1) != 0};
        if (exact_rounds_up(rounding_of(p), v.negative(), rest, unit, odd))
          slot = grid_int::add(slot, 1);
      }
      const grid_int count{grid_int::sub(d.Hi, d.Lo)};
      const bool     low{exact || rounds ? slot.negative() : v < g.Lower};
      const bool     out{low || (exact || rounds ? count < slot : g.Upper < v)};
      if (out && has_flag(p, clamp))
        return low ? g.Lower : g.Upper;
      if (out && !has_flag(p, wrap))
        return std::unexpected{error::overflow};
      if (!exact && !rounds)
        return std::unexpected{error::rounding_error};
      if (out)
        slot = floor_div(slot, grid_int::add(count, 1)).Rest;
      return grid_number::add(g.Lower, grid_number::mul(grid_number{slot}, g.Notch));
    }

    // ---- Operators ----

    enum class dyn_op : unsigned char { add, sub, mul, div, mod };

    // The policy both operands share; a point with the default one does not count (introspection.hpp's result_flags).
    inline policy_flag result_policy(const dyn_type& a, const dyn_type& b)
    {
      const auto neutral = [](const dyn_type& t)
      { return t.Policy == 0 && !t.Continuous && details(t).Grid.Notch == 0; };
      return neutral(a) ? b.Policy : neutral(b) ? a.Policy : a.Policy == b.Policy ? a.Policy : policy_flag{0};
    }

    // The unit a remainder counts in: the gcd of the operands' value units, 1 on whole numbers.
    inline bool whole_numbers(const grid& g) { return g.Lower.is_integer() && g.Notch.is_integer(); }
    inline grid_number remainder_unit(const grid& a, const grid& b)
    {
      const auto unit = [](const grid& g) { return g.Lower == g.Upper ? abs(g.Lower) : value_unit_of(g); };
      return whole_numbers(a) && whole_numbers(b) ? grid_number{1} : gcd(unit(a), unit(b));
    }
    // The grid of a % b, of the dividend's sign with |r| ≤ min(|b| − unit, |a|) (division.hpp's modulo).
    inline grid remainder_grid(const grid& a, const grid& b)
    {
      const grid_number unit{remainder_unit(a, b)};
      const auto        lesser = [](const grid_number& x, const grid_number& y) { return x < y ? x : y; };
      const grid_number bl{abs(b.Lower)}, bh{abs(b.Upper)};
      const grid_number most{grid_number::sub(bl < bh ? bh : bl, unit)};
      grid_number       lo, hi;
      if (a.Upper > 0)
        hi = lesser(most, a.Upper);
      if (a.Lower < 0)
        lo = grid_number::neg(lesser(most, grid_number::neg(a.Lower)));
      // (On integers id's type for a remainder that can only be 0 is "[0..0]".)
      return lo == hi && !(whole_numbers(a) && whole_numbers(b)) ? grid{lo} : grid{q::interval{lo, hi}, unit};
    }

    // ---- What an operation makes of two types ----

    // The result's type, and each operand's value in the unit that the operation computes in: value·F + S.
    struct dyn_fit
    {
      error           Code{}; // why there is no result: then the rest is not set
      const dyn_type* Target{};
      grid_number     FA{1}, SA{}, FB{1}, SB{};
    };
    inline dyn_fit no_fit(error e)
    {
      dyn_fit f;
      f.Code = e;
      return f;
    }

    // The meaning of a type; null is a builtin integer's.
    inline dyn_meaning meaning_of(const dyn_type* t) { return t == nullptr ? dyn_meaning{} : details(*t).Meaning; }

    // The grid of value·f + s.
    inline grid grid_moved(const grid& g, const grid_number& f, const grid_number& s)
    {
      const grid scaled{f == 1 ? g : grid_product(g, grid{f})};
      return s.is_zero() ? scaled : grid_sum(scaled, grid{s});
    }

    // The number that takes a value in unit `from` to unit `to`; 0 for another dimension or a factor of π.
    inline grid_number unit_ratio(const unit_value& from, const unit_value& to)
    {
      if (from == to)
        return 1;
      if (!(dimension_of(from) == dimension_of(to)))
        return 0;
      const magnitude m{magnitude_of(from) / magnitude_of(to)};
      return m.Pi == 0 ? m.Ratio : grid_number{0};
    }
    // What takes a point's number, counted from origin a in unit u, to origin b, if one absolute origin holds both.
    inline std::expected<grid_number, error> origin_ratio(origin_ref a, origin_ref b, const unit_value& u)
    {
      if (!same(absolute_of(a), absolute_of(b)))
        return std::unexpected{error::incompatible_unit};
      const grid_number apart{grid_number::sub(offset_of(a), offset_of(b))};
      if (apart.is_zero())
        return apart;
      const magnitude m{magnitude_of(u)};
      if (m.Pi != 0)
        return std::unexpected{error::incompatible_unit};
      return grid_number::div(apart, m.Ratio);
    }
    // A dimensionless quantity that is a plain number (quantity.hpp's number_like): it meets numbers, in unit one.
    inline bool number_like_meaning(const dyn_meaning& m)
    {
      return m.Quantity && !m.Point && !unit_ratio(m.Ref.unit(), unit_value{}).is_zero()
          && (!has(m.Ref.kind()) || !kind_root(m.Ref.kind())->Distinct);
    }

    // a·b^sign, where a unit holds it: at most 6 factors, and exponents far below a dimension's ±127.
    inline bool unit_product(unit_value& a, const unit_value& b, int sign)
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
    inline bool small_exponents(const reference& r)
    {
      return std::ranges::all_of(r.derived().F, [](const kind_factor& f) { return std::abs(f.Exp) <= 60; });
    }

    // Two operands that add, subtract or compare: how each value comes into the common unit, and what the result means.
    struct dyn_sum
    {
      error       Code{};
      dyn_meaning Meaning;
      grid_number FA{1}, SA{}, FB{1}, SB{};
    };
    inline dyn_sum sum_of(dyn_meaning a, dyn_meaning b, dyn_op op, bool compare)
    {
      dyn_sum    r;
      const auto fail = [&]
      {
        r.Code = error::incompatible_unit;
        return r;
      };
      if (!a.Quantity && !b.Quantity)
        return r;
      const auto one = [] { return dyn_meaning{reference::generic(unit_value{}), &origin_def::none, true, false}; };
      if (!a.Quantity || !b.Quantity) // a number meets a quantity that is one
      {
        if (!number_like_meaning(a.Quantity ? a : b))
          return fail();
        (a.Quantity ? b : a) = one();
      }
      if (a.Point && b.Point) // the second counted from the first's origin
      {
        if (!compare && op != dyn_op::sub)
          return fail();
        const auto s{origin_ratio(b.Origin, a.Origin, b.Ref.unit())};
        if (!s)
          return fail();
        r.SB = *s;
      }
      else if (a.Point || b.Point) // the quantity in the point's unit
      {
        if (compare || op == dyn_op::mod || (op == dyn_op::sub && b.Point))
          return fail();
        dyn_meaning&       q{a.Point ? b : a};
        const dyn_meaning& p{a.Point ? a : b};
        const grid_number  f{unit_ratio(q.Ref.unit(), p.Ref.unit())};
        if (f.is_zero())
          return fail();
        (a.Point ? r.FB : r.FA) = f;
        q.Ref                   = q.Ref.with_unit(p.Ref.unit());
        r.Meaning.Point         = true;
        r.Meaning.Origin        = p.Origin;
      }
      if (unit_ratio(a.Ref.unit(), b.Ref.unit()).is_zero())
        return fail();
      const kind_result k{common_kind(a.Ref, b.Ref)};
      if (!k.Ok)
        return fail();
      const unit_value  u{common_unit(a.Ref.unit(), b.Ref.unit())};
      const grid_number fa{unit_ratio(a.Ref.unit(), u)}, fb{unit_ratio(b.Ref.unit(), u)};
      r.FA               = grid_number::mul(r.FA, fa);
      r.FB               = grid_number::mul(r.FB, fb);
      r.SB               = grid_number::mul(r.SB, fb);
      r.Meaning.Ref      = k.R.with_unit(u);
      r.Meaning.Quantity = true;
      return r;
    }

    // A value of a, as a store into b takes it: units of one dimension, a kind that converts, one absolute origin.
    // (any_kind: read out in a unit, whatever the kind.)
    inline dyn_sum conversion_of(const dyn_meaning& a, const dyn_meaning& b, bool any_kind = false)
    {
      dyn_sum    r;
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
        r.FA = unit_ratio(a.Ref.unit(), unit_value{});
        return r;
      }
      if (!a.Quantity || !b.Quantity || !(any_kind || kind_converts(a.Ref, b.Ref)))
        return fail();
      r.FA = unit_ratio(a.Ref.unit(), b.Ref.unit());
      if (r.FA.is_zero())
        return fail();
      if (a.Point)
      {
        const auto s{origin_ratio(a.Origin, b.Origin, b.Ref.unit())};
        if (!s)
          return fail();
        r.SA = *s;
      }
      return r;
    }

    // The meaning of a·b or a/b: the units multiply, the kinds too.
    inline std::expected<dyn_meaning, error> product_meaning(const dyn_meaning& a, const dyn_meaning& b, int sign)
    {
      if (!a.Quantity && !b.Quantity)
        return dyn_meaning{};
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
      dyn_meaning m;
      m.Ref      = kind_product(ra, b.Ref, sign, u);
      m.Quantity = true;
      return m;
    }

    // The type of a op b.
    inline dyn_fit result_fit(dyn_op op, const dyn_type& a, const dyn_type& b)
    {
      dyn_fit     f;
      dyn_meaning m;
      grid        x{details(a).Grid}, y{details(b).Grid}, g;
      if (op == dyn_op::mul || op == dyn_op::div)
      {
        const auto p{product_meaning(details(a).Meaning, details(b).Meaning, op == dyn_op::mul ? 1 : -1)};
        if (!p)
          return no_fit(p.error());
        m = *p;
      }
      else
      {
        const dyn_sum s{sum_of(details(a).Meaning, details(b).Meaning, op, false)};
        if (s.Code != error{})
          return no_fit(s.Code);
        m    = s.Meaning;
        f.FA = s.FA;
        f.SA = s.SA;
        f.FB = s.FB;
        f.SB = s.SB;
        x    = grid_moved(x, f.FA, f.SA);
        y    = grid_moved(y, f.FB, f.SB);
      }
      switch (op)
      {
        case dyn_op::add:
          g = grid_sum(x, y);
          break;
        case dyn_op::sub:
          g = grid_sum(x, grid_negated(y));
          break;
        case dyn_op::mul:
          g = grid_product(x, y);
          break;
        case dyn_op::div:
        {
          const auto q{grid_quotient(x, y)};
          if (!q)
            return no_fit(q.error());
          g = *q;
          break;
        }
        case dyn_op::mod:
          if (a.Continuous || b.Continuous)
            return no_fit(error::domain_error);
          if (y.Lower == 0 && y.Upper == 0)
            return no_fit(error::division_by_zero);
          g = remainder_grid(x, y);
          break;
      }
      if (!bounded_grid(g)) // a fraction past max_fraction_bits: no id has the grid either
        return no_fit(error::overflow);
      f.Target = &dyn_types::of(g, result_policy(a, b), m);
      return f;
    }
    // How a value of a (null: a builtin integer) comes into b's unit.
    inline dyn_fit conversion_fit(const dyn_type* a, const dyn_type& b, bool any_kind = false)
    {
      const dyn_sum s{conversion_of(meaning_of(a), details(b).Meaning, any_kind)};
      if (s.Code != error{})
        return no_fit(s.Code);
      dyn_fit f;
      f.Target = &b;
      f.FA     = s.FA;
      f.SA     = s.SA;
      return f;
    }
    // x op= b: b's value in x's unit, and x's type stays. Only a number scales.
    inline dyn_fit compound_fit(dyn_op op, const dyn_type& x, const dyn_type* b)
    {
      dyn_meaning       to{details(x).Meaning};
      const dyn_meaning by{meaning_of(b)};
      dyn_fit           f;
      f.Target = &x;
      if (op == dyn_op::mul || op == dyn_op::div)
        return by.Quantity || to.Point ? no_fit(error::incompatible_unit) : f;
      if (op == dyn_op::mod && (to.Point || (to.Quantity && !by.Quantity)))
        return no_fit(error::incompatible_unit);
      to.Point = false; // a point moves by a quantity
      if (!by.Quantity && to.Quantity)
      {
        if (!number_like_meaning(to))
          return no_fit(error::incompatible_unit);
        f.FB = unit_ratio(unit_value{}, to.Ref.unit());
        return f;
      }
      const dyn_sum s{conversion_of(by, to)};
      if (s.Code != error{} || by.Quantity != to.Quantity)
        return no_fit(error::incompatible_unit);
      if (op == dyn_op::mod && (x.Continuous || (b != nullptr && b->Continuous)))
        return no_fit(error::domain_error);
      f.FB = s.FA;
      return f;
    }
    inline dyn_fit comparison_fit(const dyn_type* a, const dyn_type* b)
    {
      const dyn_sum s{sum_of(meaning_of(a), meaning_of(b), dyn_op::sub, true)};
      if (s.Code != error{})
        return no_fit(s.Code);
      dyn_fit f;
      f.FA = s.FA;
      f.SA = s.SA;
      f.FB = s.FB;
      f.SB = s.SB;
      return f;
    }

    // a op b, exactly.
    // (The quotient of a remainder is rounded as p says, toward zero without a rounding flag.)
    inline std::expected<grid_number, error> exact_operation(dyn_op op, const grid_number& a, const grid_number& b,
                                                             policy_flag p = 0)
    {
      if ((op == dyn_op::div || op == dyn_op::mod) && b.is_zero())
        return std::unexpected{error::division_by_zero};
      switch (op)
      {
        case dyn_op::add:
          return grid_number::add(a, b);
        case dyn_op::sub:
          return grid_number::sub(a, b);
        case dyn_op::mul:
          return grid_number::mul(a, b);
        case dyn_op::div:
          return grid_number::div(a, b);
        default:
        {
          const grid_number q{grid_number::div(a, b)};
          auto [t, rest] = floor_div(grid_numerator(q), grid_denominator(q));
          const round_mode m{has_flag(p, snap) ? rounding_of(p) : round_mode::trunc};
          const bool       odd{(t.template truncate_to<std::uint64_t>() & 1) != 0};
          if (!rest.is_zero() && exact_rounds_up(m, q.negative(), rest, grid_denominator(q), odd))
            t = grid_int::add(t, 1);
          return grid_number::sub(a, grid_number::mul(grid_number{t}, b));
        }
      }
    }
    // The operands of a fit in its unit.
    inline grid_number moved(const grid_number& v, const grid_number& f, const grid_number& s)
    {
      const grid_number scaled{f == 1 ? v : grid_number::mul(v, f)};
      return s.is_zero() ? scaled : grid_number::add(scaled, s);
    }
    inline std::expected<dyn_word, error> exact_binary(dyn_op op, dyn_word a, dyn_word b, const dyn_fit& f)
    {
      if (f.Code != error{})
        return std::unexpected{f.Code};
      const run_time_numbers numbers;
      const auto v{exact_operation(op, moved(exact_value(a), f.FA, f.SA), moved(exact_value(b), f.FB, f.SB))};
      if (!v)
        return std::unexpected{v.error()};
      return exact_word(*f.Target, *v);
    }

    // ---- Texts ----

    // The type a text spells, with the units, kinds and origins of names.
    inline std::expected<const dyn_type*, error> read_type(std::string_view text, const name_sets& names)
    {
      const id_spec s{parse_id_text(text)};
      if (!s.Expected.empty())
        return std::unexpected{error::invalid_format};
      if (s.Unit.empty())
        return &dyn_types::of(s.Grid, s.Policy);
      const quantity_read q{read_quantity(s.Unit, s.Kind, s.Origin, &names)};
      if (!q.Ok || has_basis(dimension_of(q.Ref.unit()))) // (a dynid has no direction: basis vectors are a type's)
        return std::unexpected{error::unknown_unit};
      return &dyn_types::of(s.Grid, s.Policy, {q.Ref, q.Origin, true, !s.Origin.empty()});
    }
    // A number's text: a decimal, or a fraction of two.
    inline std::expected<grid_number, error> read_number(std::string_view text)
    {
      const auto [neg, first, slash] = split_fraction(text.data(), text.data() + text.size());
      const char* const last{text.data() + text.size()};
      const auto        read = [](const char* b, const char* e, grid_number& out)
      { return scan_exact(b, e, out, 100000) == parse_fail::none; };
      grid_number n, d{1};
      if (!read(first, slash, n) || (slash != last && !read(slash + 1, last, d)))
        return std::unexpected{error::invalid_format};
      if (d.is_zero())
        return std::unexpected{error::division_by_zero};
      n = d == 1 ? n : grid_number::div(n, d);
      return neg ? grid_number::neg(n) : n;
    }
    // A value's text for a type of meaning m, in its unit: "42.5 km/h", as parse<Q> reads one.
    inline std::expected<grid_number, error> read_value(std::string_view text, const dyn_meaning& m,
                                                        const name_sets& names)
    {
      if (!m.Quantity)
        return read_number(text);
      const quantity_text t{split_quantity_text(text)};
      const auto          v{read_number(t.Number)};
      if (!v)
        return v;
      if (t.Unit.empty())
        return m.Ref.unit() == unit_value{} ? v : std::unexpected{error::missing_unit};
      const quantity_read q{read_quantity(t.Unit, {}, {}, &names)};
      if (!q.Ok)
        return std::unexpected{error::unknown_unit};
      // A single unit's kind must add to the type's, along one line; a compound unit's is the type's.
      const unit_value& u{q.Ref.unit()};
      const kind_ref    k{q.Ref.kind()}, mine{m.Ref.kind()};
      if (u.size() == 1 && u.Atoms[0].Exp == 1 && u.Scale.is_one()
          && !(dimension_of(u) == dimension_of(m.Ref.unit()) && common_kind(q.Ref, m.Ref).Ok
               && (!has(k) || !has(mine) || is_within_kind_ancestor(k, mine) || is_within_kind_ancestor(mine, k))))
        return std::unexpected{error::incompatible_unit};
      const dyn_sum c{
        conversion_of({q.Ref, m.Point ? origin_of_unit(u) : origin_ref{&origin_def::none}, true, m.Point}, m, true)};
      if (c.Code != error{})
        return std::unexpected{c.Code};
      return moved(*v, c.FA, c.SA);
    }

    // ---- Static numbers ----

    // A static quantity or point that a dynid can be: no basis vector in its unit.
    template <class T>
    concept plain_quantity = quantity_or_point<T> && !has_basis(dimension_of(std::remove_cvref_t<T>::reference.unit()));
    // A num, or a quantity or point: what has a type to look up.
    template <class T>
    concept static_number = num_like<T> || plain_quantity<T>;

    // Its number as a num.
    template <static_number T>
    constexpr const auto& number_part(const T& v) noexcept
    {
      if constexpr (num_like<T>)
        return v;
      else if constexpr (point_like<T>)
        return value_of(v.quantity_from_origin());
      else
        return value_of(v);
    }
    template <static_number T>
    using number_part_t = std::remove_cvref_t<decltype(number_part(std::declval<const T&>()))>;

    template <static_number T>
    dyn_meaning static_meaning()
    {
      if constexpr (num_like<T>)
        return {};
      else if constexpr (point_like<T>)
        return {T::reference, T::origin, true, true};
      else
        return {T::reference, &origin_def::none, true, false};
    }

    // A number of any kind, exactly: an integer, a double, or a num, quantity or point in its own unit.
    template <class T>
    std::expected<grid_number, error> exact_source(const T& v)
    {
      if constexpr (std::floating_point<T>)
      {
        if (!is_finite(v))
          return std::unexpected{error::not_finite};
        return grid_number{v};
      }
      else if constexpr (std::integral<T>)
        return grid_number{v};
      else
      {
        const auto e{exact_of(number_part(v))};
        return grid_number{big_int{e.Num}, big_int{e.Den}};
      }
    }

    // The type of a num, quantity or point, looked up once.
    template <static_number T>
    const dyn_type& static_type()
    {
      using N = number_part_t<T>;
      static const dyn_type* const t{&dyn_types::of(grid_of<N>, value_policy<N>, static_meaning<T>())};
      return *t;
    }
    // A builtin number in the unit of a tag: whole counts of it, from the unit's own origin where the target is a point
    // (20 with si::degree_Celsius is 293.15 K).
    template <class Tag, bool Point>
    const dyn_type& counted_type()
    {
      static const dyn_type* const t{[]
      {
        constexpr reference r{reference_of(Tag{})};
        return &dyn_types::of(grid{std::numeric_limits<std::int64_t>::min(), std::numeric_limits<std::int64_t>::max()},
                              0, {r, Point ? origin_of_unit(r.unit()) : &origin_def::none, true, Point});
      }()};
      return *t;
    }

    // v, a value of T, as T.
    template <static_number T>
    T with_number(const number_part_t<T>& n)
    {
      if constexpr (num_like<T>)
        return n;
      else if constexpr (point_like<T>)
        return T{quantity_access::make<typename T::quantity_type>(n)};
      else
        return quantity_access::make<T>(n);
    }
    template <num_like T>
    T num_of_exact(const grid_number& v)
    {
      if constexpr (rational_storage<T>)
        return T::from_raw(to_rational(v), unsafe);
      else if constexpr (fraction_storage<T>)
        return T::from_raw(fraction_raw_of<raw_t<T>>(exact_of<exact_limbs<T>>(v)), unsafe);
      else
        return exact_result<T>(exact_of<exact_limbs<T>>(v));
    }

    // The num that an integer type reads through: every value of the type.
    template <class T>
    struct dynid_target
    {
      using type = T;
    };
    template <std::integral T>
    struct dynid_target<T>
    {
      using type = id<key{grid{std::numeric_limits<T>::min(), std::numeric_limits<T>::max()}}>;
    };

    // v as the nearest T, a tie to even (wide_value.hpp's nearest_float).
    template <std::floating_point T>
    T nearest_of(const grid_number& v)
    {
      const grid_int n{grid_numerator(v)}, d{grid_denominator(v)};
      if (n.bit_width() <= 256 && d.bit_width() <= 256)
        return nearest_float<T>(exact_of<5>(v));
      // The quotient's top bits, and a last one for the rest: rounding them is rounding v.
      const int  s{std::numeric_limits<T>::digits + 8 - (n.bit_width() - d.bit_width())};
      const auto q{grid_int::divmod(grid_int::shl(abs(n), std::max(s, 0)), grid_int::shl(d, std::max(-s, 0)))};
      const wide_sint<5> top{(static_cast<wide_sint<5>>(q.Quotient) << 1)
                             + wide_sint<5>{q.Remainder.is_zero() ? 0 : 1}};
      const int          e{-s - 1}; // |v| is top·2^e
      constexpr int      limit{std::numeric_limits<T>::max_exponent + 2 * std::numeric_limits<T>::digits};
      T                  r;
      if (e > limit)
        r = std::numeric_limits<T>::infinity();
      else if (e < -limit - 64)
        r = 0;
      else
      {
        constexpr std::size_t K{limbs_for_bits(limit + 256)};
        const wide_sint<K>    t(top), two{wide_sint<K>{1} << (e < 0 ? -e : e)};
        r = e < 0 ? nearest_float<T>(wide_rational<K>{t, two}) : nearest_float<T>(wide_rational<K>{t * two, 1});
      }
      return n.negative() ? -r : r;
    }

    // v's text: to_string of a num whose values print with `decimals`.
    inline std::string exact_text(const grid_number& v, int decimals)
    {
      const big_rational r{v.big()};
      const int          bits{std::max(r.Num.bit_width(), r.Den.bit_width())};
      const auto         text = [&]<std::size_t K>(std::integral_constant<std::size_t, K>)
      {
        return fraction_to_string(r.Num.negative(), static_cast<wide_uint<K>>(abs(r.Num)),
                                  static_cast<wide_uint<K>>(r.Den), decimals);
      };
      if (v.fits_rational())
        return fraction_to_string_u64(r.Num.negative(), r.Num.Small, r.Den.Small, decimals);
      return bits < 512  ? text(std::integral_constant<std::size_t, 8>{})
           : bits < 4096 ? text(std::integral_constant<std::size_t, 64>{})
                         : q::to_string(v);
    }

    // The value as text, with its unit.
    inline std::string exact_text(const grid_number& v, const dyn_details& d, text_encoding enc)
    {
      std::string s{exact_text(v, d.Decimals)};
      if (!d.Meaning.Quantity)
        return s;
      const unit_value& u{d.Meaning.Ref.unit()};
      const std::string symbol{unit_symbol(u, enc)};
      if (!symbol.empty() && (enc == text_encoding::ascii ? space_before_ascii(u) : space_before(u)))
        s += ' ';
      return s += symbol;
    }
  } // namespace LIBQ_DYNID_VERSION
} // namespace q::detail

#endif // LIBQ_ID_DETAIL_DYN_TYPE_HPP
