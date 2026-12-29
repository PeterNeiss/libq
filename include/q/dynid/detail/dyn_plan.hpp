// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Internal: include <q/dynid.hpp>, not this.
#ifndef LIBQ_DYNID_DETAIL_DYN_PLAN_HPP
#define LIBQ_DYNID_DETAIL_DYN_PLAN_HPP

#include <q/id/detail/config.hpp>

#include <q/dynid/detail/dyn_type.hpp>
#include <q/id/detail/limb_algorithms.hpp>

#include <bit>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <mutex>
#include <unordered_map>

// The fast path of dynid. An operation on two types is planned once: its result's type, and the integer factors that
// take the operands' counts to the result's. Every later one finds the plan in a small table of its thread and computes
// in 64 bits. Whatever does not fit - a factor, a value, an overflow on the way - takes the exact path of dyn_type.hpp,
// which gives the same results.
namespace q::detail
{
  inline namespace LIBQ_DYNID_VERSION
  {
    // What a plan is for: a arith_op with a result of its own type, or one of these.
    enum class dyn_task : std::uint8_t
    {
      result       = 1, // + arith_op: a op b
      compound     = 6, // + arith_op: a = a op b, in a's type
      store        = 11, // b = a
      compare      = 12,
      store_double = 13,
      to_double    = 14
    };

    // A plan's key: the task with its flags in 12 bits, and the numbers of both types. Never 0.
    inline constexpr int           dyn_number_bits = 26;
    // The number of a type that is none: a builtin integer, whose value is its count.
    inline constexpr std::uint32_t dyn_integer = (std::uint32_t{1} << dyn_number_bits) - 1;

    // (Bits 0 to 3 of the flags are free, 4 to 8 round, 32 and 33 clamp and wrap, 36 is unsafe.)
    constexpr std::uint64_t how(dyn_task t, arith_op op, policy_flag flags) noexcept
    {
      return (static_cast<std::uint64_t>(t) + static_cast<std::uint64_t>(op)) | (flags & 0x1f0) | (flags >> 32 & 3) << 9
           | (flags >> 36 & 1) << 11;
    }
    constexpr std::uint64_t how(dyn_task t, policy_flag flags = 0) noexcept { return how(t, arith_op::add, flags); }
    constexpr policy_flag flags_of_how(std::uint64_t h) noexcept
    {
      return (h & 0x1f0) | (h >> 9 & 3) << 32 | (h >> 11 & 1) << 36;
    }
    static_assert(flags_of_how(how(dyn_task::store, clamp | round_half_even)) == (clamp | round_half_even)
                  && flags_of_how(how(dyn_task::store, wrap | round_floor | unsafe)) == (wrap | round_floor | unsafe));

    enum class dyn_kind : std::uint8_t
    {
      exact,     // no plan: the exact path
      zero,      // the result is a point
      linear,    // (Both·a·b + A·a + B·b + C)/Div, rounded, as a count of the target
      fraction,  // (A·a + C)/Div op (B·b + D)/DivB, a continuous result
      quotient,  // (A·a + C)/(B·b + D), rounded, as a count
      remainder, // (A·a + C) % (B·b + D), as a count
      real       // from a double: a·A/Div; to one: (A·a + C)/Div
    };

    struct dyn_plan
    {
      std::uint64_t   Key;
      const dyn_fit*  Fit;        // for the exact path; null where nothing was planned
      const dyn_type* Target;
      dyn_word        Tag;        // the low bits of the target's inline words, or 0 where it has none
      dyn_kind        Kind;
      bool            Quick;      // for the short path: linear or real, into a type with inline words
      bool            Checked;    // the count may pass the limits
      bool            Anchored;   // the target's counts are of multiples of its notch, so they have the value's sign
      round_mode      Mode;
      policy_flag     Policy;     // the target's own flags with the call's
      std::int64_t    Both, A, B, C, Div, D, DivB;
      std::int64_t    Lo, Hi;     // the target's limits, or int64's where those pass it
      int             Shift;      // Div = 2^Shift, or −1 (A of a store from a double)
      double          Real;       // A of a store from a double
    };

    // Collects exact numbers and scales them by one factor to 64-bit integers.
    class dyn_factors
    {
    public:
      // Whether numbers·f are integers within 62 bits, with f the least that makes them integers. Then f too.
      static bool scaled(std::initializer_list<const grid_number*> in, std::initializer_list<std::int64_t*> out,
                         std::int64_t& f)
      {
        grid_int lcm{1};
        for (const grid_number* n : in)
        {
          const grid_int d{grid_denominator(*n)};
          lcm = grid_int::mul(lcm, grid_int::quot(d, gcd_of(lcm, d)));
        }
        if (lcm.bit_width() > 62)
          return false;
        auto to{out.begin()};
        for (const grid_number* n : in)
        {
          const grid_int v{grid_int::mul(grid_numerator(*n), grid_int::quot(lcm, grid_denominator(*n)))};
          if (v.bit_width() > 62)
            return false;
          **to++ = static_cast<std::int64_t>(v);
        }
        f = static_cast<std::int64_t>(lcm);
        return true;
      }

    private:
      static grid_int gcd_of(grid_int a, grid_int b)
      {
        while (!b.is_zero())
        {
          const auto r{grid_int::divmod(a, b)};
          a = b;
          b = r.Remainder;
        }
        return abs(a);
      }
    };

    // A lattice's values in the unit of an operation: From + count·Step. (On a continuous grid the value itself.)
    struct dyn_linear
    {
      grid_number From, Step;
      bool        Continuous;
    };
    inline dyn_linear linear_of(const dyn_type* t, const grid_number& f = 1, const grid_number& s = 0)
    {
      if (t == nullptr || t->Continuous)
        return {s, f, t != nullptr};
      return {moved(details(*t).Zero, f, s), grid_number::mul(details(*t).Grid.Notch, f), false};
    }

    // The fit of a task for the types a and b, null for a builtin integer.
    inline dyn_fit fit_of(dyn_task task, arith_op op, const dyn_type* a, const dyn_type* b)
    {
      switch (task)
      {
        case dyn_task::result:
          return result_fit(op, *a, *b);
        case dyn_task::compound:
          return compound_fit(op, *a, b);
        case dyn_task::compare:
          return comparison_fit(a, b);
        case dyn_task::to_double: // in b's unit, whatever the kinds; without one a plain number
          return b != nullptr ? conversion_fit(a, *b, true) : conversion_fit(a, dyn_types::zero());
        default:
          return conversion_fit(a, *b);
      }
    }

    inline void plan_target(dyn_plan& p, const dyn_type& t)
    {
      const dyn_details& d{details(t)};
      p.Target   = &t;
      p.Tag      = inline_type(t.Number) ? inline_value(t.Number, 0) : 0;
      p.Anchored = d.Zero.is_zero();
      p.Lo = d.Lo.fits<std::int64_t>() ? static_cast<std::int64_t>(d.Lo) : std::numeric_limits<std::int64_t>::min();
      p.Hi = d.Hi.fits<std::int64_t>() ? static_cast<std::int64_t>(d.Hi) : std::numeric_limits<std::int64_t>::max();
    }

    // The plan of `kind` for types a and b, null for an integer; the exact path where its numbers do not fit.
    inline dyn_plan make_plan(dyn_task task, arith_op op, policy_flag flags, const dyn_type* a, const dyn_type* b,
                              const dyn_fit& f)
    {
      using N = grid_number;
      const run_time_numbers numbers;
      dyn_plan               p{};
      p.Kind = dyn_kind::exact;
      if (f.Code != error{})
        return p;
      const dyn_linear x{linear_of(a, f.FA, f.SA)};
      const dyn_linear y{task == dyn_task::store || task >= dyn_task::store_double ? dyn_linear{}
                                                                                    : linear_of(b, f.FB, f.SB)};

      if (task == dyn_task::to_double)
      {
        if (dyn_factors::scaled({&x.From, &x.Step}, {&p.C, &p.A}, p.Div))
          p.Kind = dyn_kind::real;
        return p;
      }
      if (task == dyn_task::compare)
      {
        std::int64_t scale;
        if (!x.Continuous && !y.Continuous
            && dyn_factors::scaled({&x.From, &x.Step, &y.From, &y.Step}, {&p.C, &p.A, &p.D, &p.B}, scale))
          p.Kind = dyn_kind::linear;
        return p;
      }

      const dyn_type& target{*f.Target};
      plan_target(p, target);
      p.Checked = task != dyn_task::result;
      p.Policy  = override_flags(target.Policy, flags);
      p.Mode    = rounding_of(p.Policy);
      const dyn_linear to{linear_of(&target)};

      if (task == dyn_task::store_double)
      {
        const N inverse{to.Step.is_zero() ? N{} : N::div(f.FA, to.Step)};
        if (!to.Continuous && p.Anchored && !inverse.is_zero() && f.SA.is_zero()
            && dyn_factors::scaled({&inverse}, {&p.A}, p.Div))
        {
          p.Kind  = dyn_kind::real;
          p.Quick = p.Tag != 0 && p.Div == 1 && p.A <= std::int64_t{1} << 53;
          p.Real  = static_cast<double>(p.A);
          p.Shift = (p.A & (p.A - 1)) == 0 ? std::countr_zero(static_cast<std::uint64_t>(p.A)) : -1;
        }
        return p;
      }

      const bool lattices{!x.Continuous && !y.Continuous};
      if (to.Continuous)
      {
        if (task == dyn_task::result && op != arith_op::mod
            && dyn_factors::scaled({&x.From, &x.Step}, {&p.C, &p.A}, p.Div)
            && dyn_factors::scaled({&y.From, &y.Step}, {&p.D, &p.B}, p.DivB))
          p.Kind = dyn_kind::fraction;
        return p;
      }
      if (!lattices)
        return p;
      if (to.Step.is_zero())
      {
        if (task == dyn_task::result && op != arith_op::div && op != arith_op::mod)
          p.Kind = dyn_kind::zero;
        return p;
      }
      if (op == arith_op::mod && task != dyn_task::store)
      {
        // In whole units, which are the result's notches.
        if (task == dyn_task::result && p.Anchored
            && dyn_factors::scaled({&x.From, &x.Step, &y.From, &y.Step, &to.Step}, {&p.C, &p.A, &p.D, &p.B, &p.Both},
                                   p.Div)
            && p.Both == 1)
          p.Kind = dyn_kind::remainder;
        return p;
      }

      // value = both·ca·cb + va·ca + vb·cb + c, and the count is (value − From)/Step.
      N both, va{x.Step}, vb, c{x.From};
      if (task != dyn_task::store)
        switch (op)
        {
          case arith_op::add:
            vb = y.Step;
            c  = N::add(x.From, y.From);
            break;
          case arith_op::sub:
            vb = N::neg(y.Step);
            c  = N::sub(x.From, y.From);
            break;
          case arith_op::mul:
            both = N::mul(x.Step, y.Step);
            va   = N::mul(x.Step, y.From);
            vb   = N::mul(y.Step, x.From);
            c    = N::mul(x.From, y.From);
            break;
          default:
            if (!y.Step.is_zero())
            {
              // a/(b·Step), by one factor for all four.
              const N from{N::mul(y.From, to.Step)}, step{N::mul(y.Step, to.Step)};
              std::int64_t scale;
              if (p.Checked && p.Anchored
                  && dyn_factors::scaled({&x.From, &x.Step, &from, &step}, {&p.C, &p.A, &p.D, &p.B}, scale))
                p.Kind = dyn_kind::quotient;
              return p;
            }
            if (y.From.is_zero()) // (by the one value of a point)
              return p;
            va = N::div(x.Step, y.From);
            c  = N::div(x.From, y.From);
        }
      both = N::div(both, to.Step);
      va   = N::div(va, to.Step);
      vb   = N::div(vb, to.Step);
      c    = N::div(N::sub(c, to.From), to.Step);
      if (dyn_factors::scaled({&both, &va, &vb, &c}, {&p.Both, &p.A, &p.B, &p.C}, p.Div))
      {
        p.Kind  = dyn_kind::linear;
        p.Shift = (p.Div & (p.Div - 1)) == 0 ? std::countr_zero(static_cast<std::uint64_t>(p.Div)) : -1;
        p.Quick = p.Tag != 0;
      }
      return p;
    }

    inline arith_op op_of_how(std::uint64_t h) noexcept
    {
      return (h & 15) < 11 ? static_cast<arith_op>(((h & 15) - 1) % 5) : arith_op::add;
    }
    inline dyn_task task_of_how(std::uint64_t h) noexcept
    {
      return (h & 15) < 6 ? dyn_task::result : (h & 15) < 11 ? dyn_task::compound : static_cast<dyn_task>(h & 15);
    }

    // Every plan of the program. Never destroyed, as the types.
    class dyn_plans
    {
    public:
      static const dyn_plan* of(std::uint64_t key, const dyn_type* a, const dyn_type* b)
      {
        dyn_plans& all{table()};
        {
          const std::scoped_lock lock{all.Lock};
          if (const auto it{all.Plans.find(key)}; it != all.Plans.end())
            return it->second;
        }
        const std::uint64_t h{key >> (2 * dyn_number_bits)};
        const run_time_numbers scratch;
        dyn_fit                f{fit_of(task_of_how(h), op_of_how(h), a, b)};
        dyn_plan               p{make_plan(task_of_how(h), op_of_how(h), flags_of_how(h), a, b, f)};
        run_time_numbers       numbers; // the fit's stay, as the plan
        f.FA  = held(f.FA);
        f.SA  = held(f.SA);
        f.FB  = held(f.FB);
        f.SB  = held(f.SB);
        p.Key = key;
        p.Fit = new dyn_fit{f};
        auto* const            made{new dyn_plan{p}};
        const std::scoped_lock lock{all.Lock};
        const auto [it, added] = all.Plans.emplace(key, made);
        if (added)
          numbers.keep();
        else // (another thread was first)
        {
          delete made->Fit;
          delete made;
        }
        return it->second;
      }

    private:
      std::mutex                                         Lock;
      std::unordered_map<std::uint64_t, const dyn_plan*> Plans;

      static dyn_plans& table()
      {
        static dyn_plans& t{*new dyn_plans};
        return t;
      }
    };

    // This thread's plans, by key; at first all the one that is none.
    inline constexpr std::size_t dyn_slot_count = 512;
    inline constinit const dyn_plan dyn_no_plan{};
    struct dyn_slot_table
    {
      const dyn_plan* At[dyn_slot_count];
      constexpr dyn_slot_table() : At{}
      {
        for (const dyn_plan*& p : At)
          p = &dyn_no_plan;
      }
    };
    inline thread_local constinit dyn_slot_table dyn_slots{};

    [[gnu::cold]] [[gnu::noinline]] inline const dyn_plan& find_plan(const dyn_plan*& slot, std::uint64_t key,
                                                                      const dyn_type* a, const dyn_type* b)
    {
      if ((a != nullptr && a->Number >= dyn_integer) || (b != nullptr && b->Number >= dyn_integer))
        return dyn_no_plan; // past every number of a key: the exact path
      return *(slot = dyn_plans::of(key, a, b));
    }

    struct dyn_probe
    {
      const dyn_plan*& Slot;
      std::uint64_t    Key;
      bool             hit() const noexcept { return Slot->Key == Key; }
    };
    [[gnu::always_inline]] inline dyn_probe probe(std::uint32_t a, std::uint32_t b, std::uint64_t how_) noexcept
    {
      const std::size_t at{(a + std::size_t{b} * 33 + static_cast<std::size_t>(how_ * 0x9e37'79b1u >> 16))
                           % dyn_slot_count};
      return {dyn_slots.At[at], how_ << (2 * dyn_number_bits) | std::uint64_t{b} << dyn_number_bits | a};
    }

    // ---- Known texts ----

    // This thread's last texts and the word of a new dynid of each: 0, or the lower limit.
    // A longer text, or one whose word is a block, is read again.
    struct dyn_text
    {
      char             Text[47];
      std::uint8_t     Size;
      dyn_word         Word;
      const name_sets* Names; // the units it was read with
    };
    inline thread_local constinit dyn_text dyn_texts[64]{};

    [[gnu::always_inline]] inline dyn_text& text_slot(std::string_view t) noexcept
    {
      // (Any hash does: a wrong slot only reads the text again.)
      std::uint64_t h{t.size()};
      std::size_t   i{0};
      for (std::uint64_t w; i + 8 <= t.size(); i += 8)
      {
        __builtin_memcpy(&w, t.data() + i, 8);
        h = (h ^ w) * 0x9e37'79b9'7f4a'7c15u;
      }
      for (; i < t.size(); ++i)
        h = (h ^ static_cast<unsigned char>(t[i])) * 0x9e37'79b9'7f4a'7c15u;
      return dyn_texts[h >> 58];
    }
    // The word of the text t, or 0.
    inline dyn_word known_text(std::string_view t, const name_sets& names) noexcept
    {
      if (t.size() > sizeof(dyn_text::Text))
        return 0;
      const dyn_text& s{text_slot(t)};
      return s.Size == t.size() && s.Names == &names && __builtin_memcmp(s.Text, t.data(), t.size()) == 0 ? s.Word : 0;
    }
    inline void remember_text(std::string_view t, dyn_word w, const name_sets& names) noexcept
    {
      if (t.size() > sizeof(dyn_text::Text) || !inline_word(w))
        return;
      dyn_text& s{text_slot(t)};
      __builtin_memcpy(s.Text, t.data(), t.size());
      s.Size  = static_cast<std::uint8_t>(t.size());
      s.Word  = w;
      s.Names = &names;
    }

    // ---- Computing with a plan ----

    enum class dyn_status : std::uint8_t { ok, overflow, rounding, division_by_zero, exact };
    struct dyn_count
    {
      std::int64_t Count;
      dyn_status   Status;
    };

    // Whether q + rest/div rounds up to q + 1, 0 ≤ rest < div (rounds_up, without a branch on the values).
    template <class U>
    [[gnu::always_inline]] inline bool goes_up(round_mode m, std::int64_t q, U rest, U div) noexcept
    {
      const U    other{div - rest};
      const bool negative{q < 0};
      switch (m)
      {
        case round_mode::floor:
          return false;
        case round_mode::ceil:
          return rest != 0;
        case round_mode::nearest:
          return (rest > other) | ((rest == other) & !negative);
        case round_mode::half_even:
          return (rest > other) | ((rest == other) & ((q & 1) != 0));
        default: // toward zero
          return (rest != 0) & negative;
      }
    }

    // A rounded count within the limits of p's target, or what its policy makes of one past them.
    [[gnu::always_inline]] inline dyn_count limited(const dyn_plan& p, std::int64_t q) noexcept
    {
      if (has_flag(p.Policy, clamp))
      {
        q = q < p.Lo ? p.Lo : q;
        q = q > p.Hi ? p.Hi : q;
      }
      else if (q < p.Lo || q > p.Hi) [[unlikely]]
        return {0, has_flag(p.Policy, wrap) ? dyn_status::exact : dyn_status::overflow};
      return {q, dyn_status::ok};
    }

    // The count q + rest/div as p's target stores it.
    template <class U>
    [[gnu::always_inline]] inline dyn_count settle(const dyn_plan& p, std::int64_t q, U rest, U div) noexcept
    {
      if (div != 1)
      {
        if (!has_flag(p.Policy, snap)) [[unlikely]]
        {
          if (rest != 0) // off the notch, unless the value itself lies past a limit
          {
            const bool low{q < p.Lo}, out{low || q >= p.Hi};
            if (!out)
              return {0, dyn_status::rounding};
            if (has_flag(p.Policy, clamp))
              return {low ? p.Lo : p.Hi, dyn_status::ok};
            return {0, has_flag(p.Policy, wrap) ? dyn_status::rounding : dyn_status::overflow};
          }
        }
        else if (p.Anchored) [[likely]]
          q += goes_up(p.Mode, q, rest, div);
        else if (rest != 0)
          return {0, dyn_status::exact};
      }
      return limited(p, q);
    }
    [[gnu::always_inline]] inline dyn_count divided(const dyn_plan& p, std::int64_t n, std::int64_t div) noexcept
    {
      if (div == 1)
        return settle(p, n, std::uint64_t{0}, std::uint64_t{1});
      if (p.Shift >= 0 && div == p.Div)
        return settle(p, n >> p.Shift, static_cast<std::uint64_t>(n & (div - 1)), static_cast<std::uint64_t>(div));
      std::int64_t       q{n / div}, rest{n % div};
      const std::int64_t below{rest >> 63}; // −1 for a negative rest
      q    += below;
      rest += below & div;
      return settle(p, q, static_cast<std::uint64_t>(rest), static_cast<std::uint64_t>(div));
    }

    [[gnu::always_inline]] inline dyn_count linear(const dyn_plan& p, std::int64_t a, std::int64_t b) noexcept
    {
      std::int64_t x, y, n;
      bool         over{mul_overflow(p.A, a, &x)};
      over |= mul_overflow(p.B, b, &y);
      over |= add_overflow(x, y, &n);
      over |= add_overflow(n, p.C, &n);
      if (p.Both != 0)
      {
        over |= mul_overflow(p.Both, a, &x);
        over |= mul_overflow(x, b, &x);
        over |= add_overflow(n, x, &n);
      }
      if (over) [[unlikely]]
        return {0, dyn_status::exact};
      if (!p.Checked)
        return {n, dyn_status::ok};
      return divided(p, n, p.Div);
    }

    [[gnu::always_inline]] inline bool line(std::int64_t f, std::int64_t x, std::int64_t c, std::int64_t* out) noexcept
    {
      std::int64_t t;
      return !mul_overflow(f, x, &t) && !add_overflow(t, c, out);
    }

    // a/b as p's target stores it, for b ≠ 0.
    inline dyn_count quotient(const dyn_plan& p, std::int64_t a, std::int64_t b) noexcept
    {
      std::int64_t n, d;
      if (!line(p.A, a, p.C, &n) || !line(p.B, b, p.D, &d) || n == std::numeric_limits<std::int64_t>::min()
          || d == std::numeric_limits<std::int64_t>::min())
        return {0, dyn_status::exact};
      if (d == 0)
        return {0, dyn_status::division_by_zero};
      return d < 0 ? divided(p, -n, -d) : divided(p, n, d);
    }
    // The remainder of the quotient toward zero.
    inline dyn_count remainder(const dyn_plan& p, std::int64_t a, std::int64_t b) noexcept
    {
      std::int64_t n, d;
      if (!line(p.A, a, p.C, &n) || !line(p.B, b, p.D, &d))
        return {0, dyn_status::exact};
      if (d == 0)
        return {0, dyn_status::division_by_zero};
      return {d == -1 ? 0 : n % d, dyn_status::ok};
    }

    // A value as the operations take it: its type, and its count, or its fraction on a continuous grid.
    struct dyn_operand
    {
      std::uint32_t   Number;
      const dyn_type* Type; // null for an integer
      std::int64_t    Num;
      std::uint64_t   Den;
      bool            Ok;   // 64 bits hold it
    };
    // (Den of an inline fraction is still in Num: `fraction_of` takes it apart, so that a lattice reads no type.)
    [[gnu::always_inline]] inline dyn_operand word_operand(dyn_word w) noexcept
    {
      if (inline_word(w)) [[likely]]
      {
        const std::uint32_t n{static_cast<std::uint32_t>(w >> 1) & ((std::uint32_t{1} << dyn_type_bits) - 1)};
        return {n, &dyn_first_types[n], static_cast<std::int64_t>(w) >> (1 + dyn_type_bits), 0, true};
      }
      const dyn_block& b{*block_of(w)};
      return {b.Type->Number, b.Type, b.Num, b.Den, b.NumLimbs == 0};
    }
    [[gnu::always_inline]] inline dyn_operand fraction_of(dyn_operand x) noexcept
    {
      if (x.Den != 0)
        return x;
      if (x.Type != nullptr && x.Type->Continuous)
      {
        x.Den = static_cast<std::uint64_t>(x.Num) & ((1ull << dyn_den_bits) - 1);
        x.Num >>= dyn_den_bits;
      }
      else
        x.Den = 1;
      return x;
    }

    // A num whose values are int64 counts of its type.
    template <num_like T>
    inline constexpr bool counts_in_64 = []
    {
      if constexpr (point_grid<T>)
        return true;
      else if constexpr (!notched<T> || wide_valued<T> || !integer_storage<T>)
        return false;
      else if constexpr (!(max_index_of<T> < (std::uint64_t{1} << 62)))
        return false;
      else
        return !anchored<T> || abs(grid_numerator(lower_index_of<T>)).bit_width() < 62;
    }();
    // raw_lo's count.
    template <num_like T>
    inline constexpr std::int64_t count_lo =
      anchored<T> ? static_cast<std::int64_t>(grid_numerator(lower_index_of<T>)) : 0;
    template <num_like T>
    [[gnu::always_inline]] constexpr std::int64_t count_of_num(const T& v) noexcept
    {
      if constexpr (point_grid<T>)
        return 0;
      else
        return static_cast<std::int64_t>(v.raw()) - raw_lo<T> + count_lo<T>;
    }
    template <num_like T>
    [[gnu::always_inline]] constexpr T num_of_count(std::int64_t count) noexcept
    {
      if constexpr (point_grid<T>)
        return T::from_raw({}, unsafe);
      else
        return T::from_raw(static_cast<raw_t<T>>(count - count_lo<T> + raw_lo<T>), unsafe);
    }

    // A num, a quantity, a point or an integer. (A dynid's word has a function of its own: it is an integer too.)
    template <class T>
      requires std::integral<T> || static_number<T>
    [[gnu::always_inline]] inline dyn_operand operand_of(const T& v)
    {
      if constexpr (std::integral<T>)
        return {dyn_integer, nullptr, static_cast<std::int64_t>(v), 1, std::in_range<std::int64_t>(v)};
      else
      {
        const dyn_type& t{static_type<T>()};
        if constexpr (counts_in_64<number_part_t<T>>)
          return {t.Number, &t, count_of_num(number_part(v)), 1, true};
        else
          return {t.Number, &t, 0, 1, false};
      }
    }

    // A builtin number has no type; one counted in a named unit has that of its unit (counted_type).
    inline constexpr dyn_operand dyn_plain{dyn_integer, nullptr, 0, 1, true};

    [[gnu::always_inline]] inline const dyn_plan& plan_of(const dyn_operand& a, const dyn_operand& b,
                                                           std::uint64_t how_)
    {
      const dyn_probe p{probe(a.Number, b.Number, how_)};
      return p.hit() ? *p.Slot : find_plan(p.Slot, p.Key, a.Type, b.Type);
    }

    // The fit of an operation, for its exact path. (Its numbers live as long as the caller's run_time_numbers.)
    inline dyn_fit planned_fit(const dyn_operand& a, const dyn_operand& b, std::uint64_t how_)
    {
      const dyn_plan& p{plan_of(a, b, how_)};
      return p.Fit != nullptr ? *p.Fit : fit_of(task_of_how(how_), op_of_how(how_), a.Type, b.Type);
    }

    // The short path of the operations: operands without a block, a plan this thread has used, and one formula. The
    // result's word, or 0 for all the rest.
    [[gnu::always_inline]] inline dyn_word quick(const dyn_operand& a, const dyn_operand& b,
                                                 std::uint64_t how_) noexcept
    {
      const dyn_probe at{probe(a.Number, b.Number, how_)};
      const dyn_plan& p{*at.Slot};
      if (!at.hit() || !p.Quick) [[unlikely]]
        return 0;
      std::int64_t x, y, n;
      if (mul_overflow(p.A, a.Num, &x) || mul_overflow(p.B, b.Num, &y) || add_overflow(x, y, &n)
          || add_overflow(n, p.C, &n)) [[unlikely]]
        return 0;
      if (p.Both != 0)
        if (mul_overflow(p.Both, a.Num, &x) || mul_overflow(x, b.Num, &x) || add_overflow(n, x, &n)) [[unlikely]]
          return 0;
      if (p.Checked)
      {
        const dyn_count r{divided(p, n, p.Div)};
        if (r.Status != dyn_status::ok) [[unlikely]]
          return 0;
        n = r.Count;
      }
      const dyn_word w{static_cast<dyn_word>(n) << (1 + dyn_type_bits)};
      if (static_cast<std::int64_t>(w) >> (1 + dyn_type_bits) != n) [[unlikely]]
        return 0;
      return w | p.Tag;
    }

    // The same for a store of a double: n = v·A and its rounding error, both exact.
    [[gnu::always_inline]] inline dyn_word quick_double(const dyn_operand& unit, const dyn_operand& to, double v,
                                                        std::uint64_t how_) noexcept
    {
      const dyn_probe at{probe(unit.Number, to.Number, how_)};
      const dyn_plan& p{*at.Slot};
      if (!at.hit() || !p.Quick) [[unlikely]]
        return 0;
      const double n{v * p.Real}, size{n < 0 ? -n : n};
      if (!(size < 0x1p51) || (size < 0x1p-900 && v != 0)) [[unlikely]] // (not a number too)
        return 0;
      std::int64_t q{static_cast<std::int64_t>(n)};
      q -= n < static_cast<double>(q);
      const double rest{n - static_cast<double>(q)}; // exact
#if LIBQ_HAS_FMA
      const double e{__builtin_fma(v, p.Real, -n)};
#else
      constexpr double e{0};
      // Without the error a product is sure where it is exact (24 bits by 29), or clear of every boundary.
      if (p.Shift < 0 && !(static_cast<double>(static_cast<float>(v)) == v && p.A < 1 << 29))
      {
        const double middle{rest < 0.5 ? 0.5 - rest : rest - 0.5}, near{size * 0x1p-52};
        if (rest <= near || rest >= 1 - near || middle <= near)
          return 0;
      }
#endif
      // The value is q + rest + e. |e| is below the last place of rest, so both sums have the exact sign.
      const double over{rest + e}, past{(rest - 0.5) + e};
      if (!has_flag(p.Policy, snap))
      {
        if (over != 0)
          return 0;
      }
      else
        switch (p.Mode)
        {
          case round_mode::floor:
            q -= over < 0;
            break;
          case round_mode::ceil:
            q += over > 0;
            break;
          case round_mode::nearest:
            q += (past > 0) | ((past == 0) & (q >= 0));
            break;
          case round_mode::half_even:
            q += (past > 0) | ((past == 0) & ((q & 1) != 0));
            break;
          default: // toward zero
            q -= over < 0;
            q += (q < 0) & (over != 0);
        }
      const dyn_count r{limited(p, q)};
      const dyn_word  w{static_cast<dyn_word>(r.Count) << (1 + dyn_type_bits)};
      if (r.Status != dyn_status::ok || static_cast<std::int64_t>(w) >> (1 + dyn_type_bits) != r.Count) [[unlikely]]
        return 0;
      return w | p.Tag;
    }

    // (f·x + c)/div as num/den, for x a count or a fraction.
    [[gnu::always_inline]] inline bool line(std::int64_t f, const dyn_operand& x, std::int64_t c, std::int64_t div,
                                            std::int64_t* num, std::int64_t* den) noexcept
    {
      std::int64_t t, u;
      return std::in_range<std::int64_t>(x.Den) && !mul_overflow(f, x.Num, &t)
          && !mul_overflow(c, static_cast<std::int64_t>(x.Den), &u) && !add_overflow(t, u, num)
          && !mul_overflow(div, static_cast<std::int64_t>(x.Den), den);
    }

    // a op b with a continuous result: the word, or 0 for the exact path.
    inline dyn_word fraction_result(const dyn_plan& p, arith_op op, const dyn_operand& a, const dyn_operand& b)
    {
      std::int64_t n, m, d, e, t{0}, u{0}, num{0}, den{0}; // a = n/d, b = m/e
      if (!line(p.A, fraction_of(a), p.C, p.Div, &n, &d) || !line(p.B, fraction_of(b), p.D, p.DivB, &m, &e))
        return 0;
      bool over{false};
      switch (op)
      {
        case arith_op::add:
        case arith_op::sub:
          over |= mul_overflow(n, e, &t) || mul_overflow(m, d, &u) || mul_overflow(d, e, &den);
          over |= op == arith_op::add ? add_overflow(t, u, &num) : __builtin_sub_overflow(t, u, &num);
          break;
        case arith_op::mul:
          over |= mul_overflow(n, m, &num) || mul_overflow(d, e, &den);
          break;
        default:
          over |= mul_overflow(n, e, &num) || mul_overflow(m, d, &den);
      }
      if (over || num == std::numeric_limits<std::int64_t>::min() || den == std::numeric_limits<std::int64_t>::min()
          || den == 0)
        return 0;
      if (den < 0)
      {
        num = -num;
        den = -den;
      }
      const std::uint64_t g{
        limb::gcd(static_cast<std::uint64_t>(num < 0 ? -num : num), static_cast<std::uint64_t>(den))};
      if (g != 1)
      {
        num /= static_cast<std::int64_t>(g);
        den /= static_cast<std::int64_t>(g);
      }
      return fraction_word(*p.Target, num, static_cast<std::uint64_t>(den));
    }

    // a op b: the word, or 0 for the exact path.
    template <arith_op Op>
    [[gnu::always_inline]] inline dyn_word planned(const dyn_operand& a, const dyn_operand& b)
    {
      const dyn_plan& p{plan_of(a, b, how(dyn_task::result, Op, 0))};
      if (!a.Ok || !b.Ok) [[unlikely]]
        return 0;
      dyn_count r{0, dyn_status::exact};
      if (p.Kind == dyn_kind::linear) [[likely]]
        r = linear(p, a.Num, b.Num);
      else if (p.Kind == dyn_kind::fraction)
        return fraction_result(p, Op, a, b);
      else if (p.Kind == dyn_kind::remainder)
        r = remainder(p, a.Num, b.Num);
      else if (p.Kind == dyn_kind::zero)
        r.Status = dyn_status::ok;
      if (r.Status != dyn_status::ok) [[unlikely]]
        return 0;
      return count_word(*p.Target, r.Count);
    }

    // The count of a double on p's target: n·2^e·A/Div.
    inline dyn_count count_of_double(const dyn_plan& p, double v) noexcept
    {
#if LIBQ_HAS_INT128
      const std::uint64_t bits{std::bit_cast<std::uint64_t>(v)};
      const int           exponent{static_cast<int>(bits >> 52 & 0x7ff)};
      if (exponent == 0)
        return bits << 1 == 0 ? settle(p, 0, 0u, 1u) : dyn_count{0, dyn_status::exact};
      const std::int64_t m{static_cast<std::int64_t>((bits & ((1ull << 52) - 1)) | 1ull << 52)};
      const int          e{exponent - 1075};
      using W = native_int128;
      using U = std::make_unsigned_t<W>;
      const W n{static_cast<W>(v < 0 ? -m : m) * p.A}; // 115 bits
      if (e > 10 || e < -120)
        return {0, dyn_status::exact};
      W q, rest;
      U div{1};
      if (e >= 0)
      {
        q    = n * (W{1} << e);
        rest = 0;
      }
      else
      {
        q    = n >> -e;
        rest = n - q * (W{1} << -e);
        div  = U{1} << -e;
      }
      if (p.Div != 1)
      {
        // ⌊q/Div⌋, and the rest of both divisions.
        if (std::bit_width(static_cast<std::uint64_t>(p.Div)) - std::min(e, 0) > 126)
          return {0, dyn_status::exact};
        W whole{q / p.Div}, left{q % p.Div};
        if (left < 0)
        {
          left += p.Div;
          --whole;
        }
        rest += left * static_cast<W>(div);
        div *= static_cast<U>(p.Div);
        q = whole;
      }
      if (q != static_cast<std::int64_t>(q))
        return {0, dyn_status::exact};
      return settle(p, static_cast<std::int64_t>(q), static_cast<U>(rest), div);
#else
      (void)p;
      (void)v;
      return {0, dyn_status::exact};
#endif
    }
  } // namespace LIBQ_DYNID_VERSION
} // namespace q::detail

#endif // LIBQ_DYNID_DETAIL_DYN_PLAN_HPP
