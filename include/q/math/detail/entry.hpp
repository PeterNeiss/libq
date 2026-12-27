// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_MATH_DETAIL_ENTRY_HPP
#define LIBQ_MATH_DETAIL_ENTRY_HPP

#include <q/id/detail/config.hpp>

#include <q/math/detail/functions.hpp> // range_bounded, specialized below
#include <q/math/detail/tiers.hpp>     // the double and dd tiers, over math/detail/cores.hpp

#include <algorithm>
#include <cstddef>
#include <expected>
#include <initializer_list>
#include <optional>
#include <utility>

// The engine behind math.hpp, which states the guarantee. Domains are the mathematical ones;
// a result past Out's range goes through Out's policy.
//
// Each call takes the first tier that applies: a table for small inputs; the double kernels (math/detail/fp.hpp),
// then the double-double kernels (dd.hpp), which return a result only when their error bound decides the slot
// (tiers.hpp); and the integer path (cores.hpp), which decides every result.
namespace q::math::detail::entry
{
  namespace engine = ::q::math::detail::engine;
  using ::q::grid_number;
  using ::q::detail::wide_valued;

  // Unanchored grids. The engine counts from 0, so a lattice that does not pass through 0 ({{0.5, 10.5}, 1})
  // is computed through anchored grids:
  //   * an input is viewed exactly on its value unit gcd(Notch, Lower);
  //   * an output is computed rounded down and up on the grid of Out's points and half points
  //     (unit gcd(Notch/2, Lower)), one notch wider on each side. Where both agree, the value is that point;
  //     else it lies strictly between two neighbours there, where no rounding boundary of Out falls,
  //     so their midpoint rounds as the value does.
  // wrap would fold the wider grid differently, so it needs an anchored Out.
  namespace anchoring
  {
    using ::q::detail::anchored;

    template <num_like In>
    constexpr auto anchored_input(const In& x)
    {
      if constexpr (anchored<In>)
        return x;
      else
        return id<key{grid{grid_of<In>.interval(), grid_of<In>.value_unit()},
                      ::q::detail::value_policy<In>}>{x};
    }

    template <num_like Out>
    inline constexpr grid_number half_unit = gcd(notch_of<Out> / grid_number{2}, lower_of<Out>);

    template <num_like Out, policy_flag R, grid_number Unit = half_unit<Out>>
    using bracket_t =
      id<key{grid{{lower_of<Out> - notch_of<Out>, upper_of<Out> + notch_of<Out>}, Unit}, R | (policy_of<Out> & clamp)}>;

    // The same in int64, on a bracket 1024 times finer. Rounded down there, the value lies in [y, y + F).
    // Only when y itself is a rounding boundary of Out, at most one bracket point in 1024,
    // does rounding up decide whether the value is exactly y. Then Out's slot follows by one integer division.
    template <num_like Out>
    inline constexpr grid_number fine_unit = half_unit<Out> / grid_number{1024};

    template <num_like Out>
    inline constexpr bool integer_bracket = []
    {
      using ::q::detail::signed_value_bits, ::q::detail::units_lo, ::q::detail::units_hi;
      if constexpr (wide_valued<Out>)
        return false;
      else
      {
        using B = bracket_t<Out, round_floor, fine_unit<Out>>;
        return !wide_valued<B> && signed_value_bits({units_lo<B, fine_unit<Out>>, units_hi<B, fine_unit<Out>>}) < 60;
      }
    }();

    // Out's slot for a value `num/den` bracket units past Lower, `negative` its sign, or nothing past Out's range.
    template <num_like Out, std::int64_t den>
    constexpr std::optional<std::int64_t> bracket_slot(std::int64_t num, bool negative) noexcept
    {
      using namespace ::q::detail;
      constexpr round_mode m{rounding_for<Out, call_policy<none>>};
      const auto [q, r] = floor_divmod(num, den);
      const std::int64_t k{
        q + lattice_rounds_up<Out>(m, negative, q, static_cast<std::uint64_t>(r), static_cast<std::uint64_t>(den))};
      if (k < 0 || std::cmp_greater(k, max_index_of<Out>))
        return std::nullopt;
      return k;
    }

    // The exact value v through Out's policy: Out, or an expected where the store may fail (Checked).
    template <num_like Out, bool Checked, class V>
    constexpr auto store_bracket(const V& v)
    {
      if constexpr (Checked)
        return ::q::detail::try_store<Out, policy_of<Out>>(
          [&](Out& out, auto&& policy) { out = engine::store_exact<Out>(v, policy); });
      else
        return engine::store_exact<Out>(v, make_policy<policy_of<Out>>());
    }

    // fn.operator()<O>(xs...) for an anchored O: Out's result, or its error.
    template <num_like Out, typename Fn, num_like... Ins>
    constexpr auto via_anchored(const Fn& fn, const Ins&... xs)
    {
      static_assert(anchored<Out> || !has_flag(policy_of<Out>, wrap),
                    "q::math: wrap onto a grid that does not pass through 0 is not supported - "
                    "use clamp, or an anchored output grid");
      using ::q::detail::expected_like;
      if constexpr (anchored<Out>)
        return fn.template operator()<Out>(anchored_input(xs)...);
      else if constexpr (integer_bracket<Out>)
      {
        using namespace ::q::detail;
        constexpr grid_number  F{fine_unit<Out>};
        constexpr std::int64_t c{static_cast<std::int64_t>(exact_quotient(lower_of<Out>, F))}; // Lower in F
        constexpr std::int64_t s{static_cast<std::int64_t>(exact_quotient(notch_of<Out>, F))}; // Notch in F (even)
        using Lo = bracket_t<Out, round_floor, F>;
        using Hi = bracket_t<Out, round_ceil, F>;
        using R  = decltype(fn.template operator()<Lo>(anchored_input(xs)...));
        constexpr bool checked{expected_like<R>};
        using Res = std::conditional_t<checked, std::expected<Out, error>, Out>;
        const R    lo{fn.template operator()<Lo>(anchored_input(xs)...)};
        const auto unwrap = [](const auto& r) -> const auto&
        {
          if constexpr (expected_like<R>)
            return *r;
          else
            return r;
        };
        if constexpr (checked)
          if (!lo)
            return Res{std::unexpected{lo.error()}};
        const std::int64_t j{value_in_units<std::int64_t, F>(unwrap(lo))}; // y = j·F
        const std::int64_t t{j - c};                                        // y − Lower, in F
        // The value lies inside (y, y + F): 2t + 1 half units of F.
        std::optional<std::int64_t> k;
        if (t % (s / 2) != 0) [[likely]]
          k = bracket_slot<Out, 2 * s>(2 * t + 1, j < 0);
        else // y is a boundary of Out: is the value exactly y?
        {
          const auto hi{fn.template operator()<Hi>(anchored_input(xs)...)};
          if constexpr (checked)
            if (!hi)
              return Res{std::unexpected{hi.error()}};
          k = value_in_units<std::int64_t, F>(unwrap(hi)) == j ? bracket_slot<Out, s>(t, j < 0)
                                                               : bracket_slot<Out, 2 * s>(2 * t + 1, j < 0);
        }
        if (k) [[likely]]
          return Res{Out::from_raw(raw_of_slot<Out>(*k), unsafe)};
        // Past Out's range: the bracket's midpoint through Out's policy. It rounds as the value does, on the same side.
        const auto v{exact_of(unwrap(lo))
                     + wide_rational<exact_min_limbs>{wide_sint<exact_min_limbs>{1}, wide_sint<exact_min_limbs>{2}}
                         * exact_of<exact_min_limbs>(F)};
        return store_bracket<Out, checked>(v);
      }
      else
      {
        const auto lo{fn.template operator()<bracket_t<Out, round_floor>>(anchored_input(xs)...)};
        const auto hi{fn.template operator()<bracket_t<Out, round_ceil>>(anchored_input(xs)...)};
        auto       mid = [](const auto& a, const auto& b)
        {
          using ::q::detail::exact_of;
          const auto s{exact_of(a) + exact_of(b)};
          return decltype(s){s.Num, s.Den + s.Den};
        };
        if constexpr (expected_like<decltype(lo)>)
        {
          using R = std::expected<Out, error>;
          if (!lo)
            return R{std::unexpected{lo.error()}};
          if (!hi)
            return R{std::unexpected{hi.error()}};
          return store_bracket<Out, true>(mid(*lo, *hi));
        }
        else
          return store_bracket<Out, false>(mid(lo, hi));
      }
    }

    // A core's result on any Out: the engine's where Out passes through 0, else by its brackets.
    template <num_like Out, typename Core>
    constexpr auto evaluate(const Core& core)
    {
      return via_anchored<Out>([&]<num_like O>() { return engine::evaluate<O, engine::start_bits<O>>(core); });
    }
    template <num_like Out, typename Core>
    constexpr auto evaluate_checked(const Core& core)
    {
      return via_anchored<Out>([&]<num_like O>() { return engine::evaluate_checked<O, engine::start_bits<O>>(core); });
    }

    // Whether a call needs via_anchored.
    template <num_like Out, num_like... Ins>
    inline constexpr bool unanchored_call = !anchored<Out> || (!anchored<Ins> || ...);
  } // namespace anchoring

  // Where a function has a rational result for a simple reason: f(At) = Value. Under a directed mode such a result lies on
  // the boundary that the fast tiers look at, so they do not decide it, and the exact path costs a few hundred cycles.
  // (Under a mode to the nearest it is half a notch from the next boundary, and decided like any other.)
  struct known_result
  {
    int At, Value;
  };
  inline constexpr known_result zero_at_zero{0, 0}, one_at_zero{0, 1}, zero_at_one{1, 0};

  // Base^k at a whole k, or, for the logarithm, k at Base^k.
  struct known_powers
  {
    int  Base;
    bool Log;
  };

  template <num_like Out>
  inline constexpr bool directed_mode =
    engine::out_rounding<Out> != round_mode::nearest && engine::out_rounding<Out> != round_mode::half_even;

  // A grid whose value indices and notch p/q fit an int64, with a bit to spare.
  template <num_like T>
  inline constexpr bool int64_grid = []
  {
    if constexpr (engine::notched<T> && engine::anchored<T> && !wide_valued<T>)
      return engine::index_bits<T> <= 62 && grid_numerator(notch_of<T>).bit_width() <= 62
          && grid_denominator(notch_of<T>).bit_width() <= 62;
    else
      return false;
  }();

  // Whether x is At and Out holds Value: a constant then, on the way to the slower tiers.
  template <num_like Out, known_result Known, num_like In>
  [[gnu::always_inline]] inline bool known_attempt([[maybe_unused]] const In& x, [[maybe_unused]] Out& out) noexcept
  {
    if constexpr (directed_mode<Out> && engine::notched<In> && grid_of<In>.representable(Known.At)
                  && grid_of<Out>.representable(Known.Value))
    {
      constexpr In  at    {std::cw<Known.At>};
      constexpr Out result{std::cw<Known.Value>};
      if (!(x.raw() == at.raw()))
        return false;
      out = Out::from_raw(result.raw(), unsafe);
      return true;
    }
    else
      return false;
  }

  // k where u = Base^k, or -1.
  template <int Base>
  constexpr int exponent_of(std::uint64_t u) noexcept
  {
    if constexpr (Base == 2)
      return std::has_single_bit(u) ? std::countr_zero(u) : -1;
    else
    {
      int k{0};
      for (; u % Base == 0; ++k)
        u /= Base;
      return u == 1 ? k : -1;
    }
  }
  // Out at num/den, where that is a point of it.
  template <num_like Out>
  constexpr bool store_point(std::int64_t num, std::int64_t den, Out& out) noexcept
  {
    constexpr auto q{static_cast<std::int64_t>(grid_denominator(notch_of<Out>))};
    constexpr auto p{static_cast<std::int64_t>(grid_numerator(notch_of<Out>))};
    constexpr auto least{static_cast<std::int64_t>(engine::slot_base<Out>)};
    constexpr auto most {static_cast<std::int64_t>(engine::slot_base<Out> + grid_of<Out>.step_count())};
    std::int64_t   j;
    if (q % den != 0 || __builtin_mul_overflow(num, q / den, &j) || j % p != 0 || j / p < least || j / p > most)
      return false;
    out = engine::from_value_index<Out>(j / p);
    return true;
  }

  // The same for a power, x = i·p/q.
  template <num_like Out, known_powers Known, num_like In>
  [[gnu::always_inline]] inline bool known_attempt([[maybe_unused]] const In& x, [[maybe_unused]] Out& out) noexcept
  {
    if constexpr (directed_mode<Out> && int64_grid<Out> && int64_grid<In>)
    {
      constexpr auto     p{static_cast<std::uint64_t>(grid_numerator(notch_of<In>))};
      constexpr auto     q{static_cast<std::uint64_t>(grid_denominator(notch_of<In>))};
      const std::int64_t i{engine::value_index<std::int64_t>(x)};
      if constexpr (!Known.Log)
      {
        static_assert(Known.Base == 2);
        if (i % static_cast<std::int64_t>(q) != 0)
          return false;
        const std::int64_t k{i / static_cast<std::int64_t>(q)}, n{k < 0 ? -k : k};
        if (n > 62 / static_cast<std::int64_t>(p))
          return false;
        const std::int64_t v{std::int64_t{1} << (static_cast<std::uint64_t>(n) * p)};
        return k < 0 ? store_point<Out>(1, v, out) : store_point<Out>(v, 1, out);
      }
      else
      {
        std::uint64_t u;
        if (__builtin_mul_overflow(static_cast<std::uint64_t>(i), p, &u))
          return false;
        if (u % q == 0) // a whole number
        {
          const int k{exponent_of<Known.Base>(u / q)};
          return k >= 0 && store_point<Out>(k, 1, out);
        }
        if constexpr (q % Known.Base == 0)
          if (u <= q / Known.Base && q % u == 0)
          {
            const int k{exponent_of<Known.Base>(q / u)};
            return k >= 0 && store_point<Out>(-k, 1, out);
          }
        return false;
      }
    }
    else
      return false;
  }

  // The root of a cube, for outputs that the double tier serves (the dd tier looks for one itself). As known_hypot and
  // known_pow, which take two inputs, under any rounding mode (tiers.hpp).
  struct known_cube
  {
  };
  template <num_like Out, known_cube, num_like In>
  [[gnu::always_inline]] inline bool known_attempt([[maybe_unused]] const In& x, [[maybe_unused]] Out& out) noexcept
  {
#ifndef LIBQ_MATH_NO_FP
    if constexpr (engine::fp_tier<Out, engine::fp_cbrt, In>)
      return engine::store_double(engine::double_cbrt(engine::exact_double(x)), out);
#endif
    return false;
  }

  template <num_like Out, num_like InX, num_like InY>
  [[gnu::always_inline]] inline bool known_hypot([[maybe_unused]] const InX& x, [[maybe_unused]] const InY& y,
                                                 [[maybe_unused]] Out& out) noexcept
  {
#ifndef LIBQ_MATH_NO_FP
    if constexpr (engine::fp_tier<Out, engine::fp_hypot, InX, InY>)
      return engine::store_double(engine::double_hypot(engine::exact_double(x), engine::exact_double(y)), out);
#endif
    return false;
  }
  template <num_like Out, num_like InE>
  [[gnu::always_inline]] inline bool known_pow([[maybe_unused]] double b, [[maybe_unused]] const InE& e,
                                               [[maybe_unused]] Out& out) noexcept
  {
#ifndef LIBQ_MATH_NO_FP
    if constexpr (engine::fp_tier<Out, engine::fp_pow, InE>)
      return engine::store_double(engine::double_pow(b, engine::exact_double(e)), out);
#endif
    return false;
  }

  // The tiers at run time: the double kernel (when FP), the double-double kernel (when DD), the integer path.
  // A fast tier stores a decided result and returns true; what runs after the first is cold.
  // Constant evaluation and math::driver.IntegerOnly take the integer path.
  template <num_like Out, bool FP, bool DD, typename N, typename F, typename D, typename I>
  [[gnu::always_inline]] constexpr auto
  tiers([[maybe_unused]] const N& known, [[maybe_unused]] const F& fp, [[maybe_unused]] const D& dd,
        const I& integer_path) -> decltype(integer_path())
  {
#if LIBQ_MATH_INSTRUMENT
    const auto integer = [&]
    {
      engine::note<engine::probe::integer_run>();
      return integer_path();
    };
#else
    const I& integer{integer_path};
#endif
    if constexpr (FP || DD)
      if !consteval
      {
        if (!engine::integer_only())
        {
          if constexpr (FP)
          {
            if (Out r; fp(r))
              return r;
            return engine::cold_call(
              [=]() -> decltype(integer())
              {
                if (Out r; known(r))
                  return r;
                if constexpr (DD)
                  if (Out r; dd(r))
                    return r;
                return integer();
              });
          }
          else
          {
            // (known first: a compare beside kernels of 20 to 90 cycles, and it saves the full kernel's try.)
            if (Out r; known(r) || dd(r))
              return r;
            return engine::cold_call(integer);
          }
        }
      }
    return integer();
  }

  // A rounding function's body after the table: the tiers, with the fast attempts as expressions in r
  // (nothing of them without an FPU). FP and DD in parentheses.
#ifndef LIBQ_MATH_NO_FP
  #define LIBQ_ENGINE_TIERS(Out, FP, DD, known_call, fp_call, dd_call, ...)                 \
    return ::q::math::detail::entry::tiers<Out, FP, DD>(                                    \
      [=]([[maybe_unused]] auto& r) -> bool { return known_call; }, /* `false` for some */  \
      [=](auto& r) -> bool { return fp_call; }, [=](auto& r) -> bool { return dd_call; },   \
      [=] { return __VA_ARGS__; });
#else
  #define LIBQ_ENGINE_TIERS(Out, FP, DD, known_call, fp_call, dd_call, ...)           \
    ::q::math::detail::engine::note<::q::math::detail::engine::probe::integer_run>(); \
    return __VA_ARGS__;
#endif

  // The tiers of a one-input kernel fn, where ok holds.
#define LIBQ_ENGINE_KERNEL_TIERS(Out, In, fn, known, x, ok, ...)                                                        \
  LIBQ_ENGINE_TIERS(Out,                                                                                               \
                    (engine::fp_tier<Out, engine::fp_##fn, In> && (ok)),                                               \
                    (engine::dd_tier<Out, In> && (ok)),                                                                \
                    (known_attempt<Out, known>(x, r)),                                                                 \
                    (engine::fp_attempt<Out, engine::fp_##fn>(x, r)),                                                  \
                    (engine::dd_attempt<Out, engine::fp_##fn,                                                          \
                                        results::inside_v<results::fn, Out, engine::fp_##fn, In>>(x, r)),              \
                    __VA_ARGS__)

  // The table tier's lookup, inside an eval: In has few slots and every result lies in Out's range.
#define LIBQ_ENGINE_TABLE(Out, In, x)                                                      \
  if constexpr (engine::table_input<In> && engine::table_output<Out>)                      \
  {                                                                                        \
    using table = engine::result_table<Out, In, engine::start_bits<Out>,                   \
                                       [](In v) { return core{engine::exact_input(v)}; }>; \
    if constexpr (table::Table.Valid)                                                      \
      return Out::from_raw(table::Table.Raw[engine::offset_of(x)], unsafe);                \
  }

  // A transcendental rounds, so Out's policy needs a rounding mode.
  template <num_like Out>
  consteval void require_rounding() noexcept
  {
    static_assert(has_flag(policy_of<Out>, q::detail::snap) || !engine::notched<Out>,
                  "q::math: the result is rounded onto Out's grid - Out must permit rounding "
                  "(declare it with round_half_away, round_floor, ...)");
  }

  // π as atan2(0, −1), for atan2's deduced range.
  inline constexpr engine::atan2_core<1> pi_core{engine::exact_of<1>(0), engine::exact_of<1>(-1)};

  // tan's domain: an input interval strictly inside one branch (kπ − π/2, kπ + π/2), decided at compile time
  // with π bounded to 2^-200. tan near a pole passes any bound, so an interval that holds one is rejected.
  // Gap bounds the distance from the nearer pole below: |tan| < 1/Gap on In.
  namespace tan_branch
  {
    // π below and above on 2^-200, written out: computed here they cost every translation unit 1.7 s.
    // math_engine.test.cpp checks them against the engine's bounds.
    inline constexpr grid_number pi_lo = 0x3.243f6a8885a308d313198a2e03707344a4093822299f31d008p0_g;
    inline constexpr grid_number pi_hi = 0x3.243f6a8885a308d313198a2e03707344a4093822299f31d009p0_g;

    // A bound on m·π: below (up false) or above.
    consteval grid_number pi_times(const grid_number& m, bool up) { return (m < 0) != up ? m * pi_hi : m * pi_lo; }

    struct result
    {
      bool        Ok;
      grid_number Gap;
    };

    template <num_like In>
    consteval result of()
    {
      using ::q::detail::grid_round, ::q::detail::round_mode;
      const grid_number lo{lower_of<In>}, hi{upper_of<In>}, half{grid_number{1} / grid_number{2}};
      const grid_number k{grid_round<round_mode::floor>((lo + hi) / (grid_number{2} * pi_lo) + half)};
      const grid_number below{pi_times(k - half, true)}, above{pi_times(k + half, false)};
      if (!(below < lo && hi < above))
        return {false, grid_number{0}};
      return {true, std::min(lo - below, above - hi)};
    }

    // A magnitude bound 2^kmax on tan over In's branch: |tan| < 1/Gap.
    template <num_like In>
    consteval int kmax_of()
    {
      using ::q::detail::grid_round, ::q::detail::round_mode;
      const grid_number inv{grid_number{1} / of<In>().Gap};
      return bit_width_of(::q::detail::grid_numerator(grid_round<round_mode::ceil>(inv))) + 1;
    }
  } // namespace tan_branch

  template <num_like In>
  inline constexpr bool tan_domain = tan_branch::of<In>().Ok;
  template <num_like In>
  inline constexpr int tan_kmax = tan_branch::kmax_of<In>();

  // Base^x for a compile-time integer Base ≥ 2. One past int64 skips the fast tiers, whose ln Base is a 64-bit table.
  template <auto Base>
  inline constexpr bool grid_base = std::same_as<decltype(Base), grid_number>;
  template <auto Base>
  inline constexpr bool base_ok = []
  {
    if constexpr (std::integral<decltype(Base)>)
      return Base >= 2;
    else if constexpr (grid_base<Base>)
      return Base >= 2 && ::q::detail::grid_denominator(Base) == ::q::detail::grid_int{1};
    else
      return false;
  }();

  // pow over a non-negative base grid: 0^y is 0 for y > 0 and 1 for y = 0. Its one run-time error is the pole 0^y with
  // y < 0, possible only when the base grid holds 0 and the exponent grid negatives: then the result is an expected.
  template <num_like InB, num_like InE>
  inline constexpr bool pow_pole = lower_of<InB> == 0 && lower_of<InE> < 0;

  // Each one-input function's integer core over In, for its deduced output (results::) and its eval.
  // KMax bounds the integer part of the reduced argument: from In for a deduced output, from Out for a named one.
  namespace cores
  {
    template <num_like In, int KMax>
    using exp = engine::exp_core<engine::input_limbs<In>, engine::in_mag<In>, KMax>;
    template <num_like In, int KMax>
    using exp2 = engine::exp2_core<engine::input_limbs<In>, engine::in_mag<In>, KMax>;
    template <num_like In, int KMax>
    using sinh = engine::hyp_core<engine::input_limbs<In>, engine::in_mag<In>, engine::hyp::sinh, KMax>;
    template <num_like In, int KMax>
    using cosh = engine::hyp_core<engine::input_limbs<In>, engine::in_mag<In>, engine::hyp::cosh, KMax>;
    template <num_like In, int KMax>
    using tan = engine::trig_core<engine::input_limbs<In>, engine::in_mag<In>, engine::trig::tan, KMax>;
    template <num_like In>
    using sin = engine::trig_core<engine::input_limbs<In>, engine::in_mag<In>, engine::trig::sin, 1>;
    template <num_like In>
    using cos = engine::trig_core<engine::input_limbs<In>, engine::in_mag<In>, engine::trig::cos, 1>;
    template <num_like In>
    using tanh = engine::hyp_core<engine::input_limbs<In>, engine::in_mag<In>, engine::hyp::tanh, 1>;
    template <num_like In>
    using log = engine::log_core<engine::input_limbs<In>, engine::input_bits<In>>;
    template <num_like In>
    using log2 = engine::logb_core<engine::input_limbs<In>, 2, engine::input_bits<In>>;
    template <num_like In>
    using log10 = engine::logb_core<engine::input_limbs<In>, 10, engine::input_bits<In>>;
    template <num_like In>
    using sqrt = engine::sqrt_core<engine::input_limbs<In>, engine::input_bits<In>>;
    template <num_like In>
    using cbrt = engine::cbrt_core<engine::input_limbs<In>, engine::input_bits<In>>;
    template <num_like In>
    using atan = engine::atan_core<engine::input_limbs<In>, engine::input_den_bits<In>>;
    template <num_like In>
    using asin = engine::asin_core<engine::input_limbs<In>, engine::input_bits<In>>;
    template <num_like In>
    using acos = engine::acos_core<engine::input_limbs<In>, engine::input_bits<In>>;
    template <num_like In, engine::ahyp F>
    using ahyp = engine::ahyp_core<engine::input_limbs<In>, engine::in_mag<In>, F, engine::input_bits<In>,
                                   engine::input_den_bits<In>>;
  } // namespace cores

  // Deduced outputs on notch N: the function's range over In, rounded outward to N, with In's policy
  // (to nearest unless it names a mode). sin and cos give [-1, 1], tan its range over In's branch, atan2 [-π, π].
  namespace results
  {
    template <grid_number N, num_like In>
    using exp = engine::increasing_t<In, N, cores::exp<In, engine::exp_kmax<In>>>;
    template <grid_number N, num_like In>
    using exp2 = engine::increasing_t<In, N, cores::exp2<In, engine::exp_kmax<In>>>;
    template <grid_number N, num_like In>
    using log = engine::increasing_t<In, N, cores::log<In>>;
    template <grid_number N, num_like In>
    using log2 = engine::increasing_t<In, N, cores::log2<In>>;
    template <grid_number N, num_like In>
    using log10 = engine::increasing_t<In, N, cores::log10<In>>;
    template <grid_number N, num_like In>
    using sqrt = engine::increasing_t<In, N, cores::sqrt<In>>;
    template <grid_number N, num_like In>
    using cbrt = engine::increasing_t<In, N, cores::cbrt<In>>;
    template <grid_number N, num_like In>
    using atan = engine::increasing_t<In, N, cores::atan<In>>;
    template <grid_number N, num_like In>
    using asin = engine::increasing_t<In, N, cores::asin<In>>;
    template <grid_number N, num_like In>
    using acos = engine::decreasing_t<In, N, cores::acos<In>>;
    template <grid_number N, num_like In>
    using sinh = engine::increasing_t<In, N, cores::sinh<In, engine::exp_kmax<In>>>;
    template <grid_number N, num_like In>
    using tanh = engine::increasing_t<In, N, cores::tanh<In>>;
    template <grid_number N, num_like In>
    using asinh = engine::increasing_t<In, N, cores::ahyp<In, engine::ahyp::asinh>>;
    template <grid_number N, num_like In>
    using acosh = engine::increasing_t<In, N, cores::ahyp<In, engine::ahyp::acosh>>;
    template <grid_number N, num_like In>
    using atanh = engine::increasing_t<In, N, cores::ahyp<In, engine::ahyp::atanh>>;
    template <grid_number N, num_like In>
    using sin = id<key{grid{{-1, 1}, N}, engine::result_policy<In>}>;
    template <grid_number N, num_like In>
    using cos = sin<N, In>;
    // tan is increasing on its branch (tan_domain).
    template <grid_number N, num_like In>
    using tan = engine::increasing_t<In, N, cores::tan<In, tan_kmax<In>>>;

    // Whether Out holds every value of a function over In, so that a fast tier need not look: [-Most, Most], or the
    // deduced output on Out's notch, as Out itself is without a name. (Asked for the quick kernels only.)
    template <template <grid_number, num_like> class Result, num_like Out, typename K, num_like In>
    inline constexpr bool inside_v = []
    {
#ifndef LIBQ_MATH_NO_FP
      if constexpr (engine::most_in_range<Out, K>)
        return true;
      else if constexpr (engine::quick_first<Out, K, In>)
      {
        using all = Result<notch_of<Out>, In>;
        return lower_of<Out> <= lower_of<all> && upper_of<all> <= upper_of<Out>;
      }
      else
#endif
        return false;
    }();

    // cosh is even: its least value is 1 when In spans 0, else at the end nearer 0.
    template <num_like In>
    using cosh_core = cores::cosh<In, engine::exp_kmax<In>>;
    template <grid_number N, num_like In>
    inline constexpr grid_number cosh_lo =
        (lower_of<In> <= 0 && upper_of<In> >= 0) ? grid_number{1}
      : (lower_of<In> > 0)                       ? engine::bound_at<In, N, cosh_core<In>, false, false>
                                                 : engine::bound_at<In, N, cosh_core<In>, true, false>;
    template <grid_number N, num_like In>
    inline constexpr grid_number cosh_hi = std::max(engine::bound_at<In, N, cosh_core<In>, true, true>,
                                                    engine::bound_at<In, N, cosh_core<In>, false, true>);
    template <grid_number N, num_like In>
    using cosh = engine::result_grid_t<In, N, cosh_lo<N, In>, cosh_hi<N, In>>;

    // pow_base: pow_core with the base bound.
    template <auto Base, std::size_t E, int Mag, int KMax>
    struct pow_base_core : engine::pow_core<engine::base_limbs<Base>, E, Mag, KMax>
    {
      constexpr pow_base_core(::q::detail::wide_rational<E> x)
        : engine::pow_core<engine::base_limbs<Base>, E, Mag, KMax>{engine::exact_base<Base>(), x} {}
    };
    template <auto Base, num_like In>
    inline constexpr int pow_base_kmax = []
    {
      static_assert(engine::pow_base_bounded<Base, In>,
                    "q::math::pow_base: the deduced output needs |x|·bit_width(Base) below 2^31 - name "
                    "the output: pow_base<B, C>(x)");
      return static_cast<int>(engine::max_abs_int<In>) * engine::base_bits<Base> + 2;
    }();
    template <grid_number N, auto Base, num_like In>
    using pow_base = engine::increasing_t<
      In, N, pow_base_core<Base, engine::input_limbs<In>, engine::in_mag<In>, pow_base_kmax<Base, In>>>;

    // atan2: [−π, π] rounded outward on N (π = atan2(0, −1)).
    template <grid_number N>
    inline constexpr grid_number pi_up = engine::lattice_bound<N, true>(pi_core);
    template <grid_number N, num_like InY, num_like InX>
    using atan2 = id<key{grid{{-pi_up<N>, pi_up<N>}, N}, engine::result_policy<InY>}>;

    // hypot: [0, hypot of the largest magnitudes] on N.
    template <num_like InX, num_like InY>
    inline constexpr std::size_t hypot_limbs = ::q::detail::limbs_for_bits(engine::hypot_bits<InX, InY>);
    // (A consteval function, not an immediately invoked lambda: GCC 16 takes the address of such a lambda's invoker.)
    template <grid_number N, num_like InX, num_like InY>
    consteval grid_number hypot_upper()
    {
      using F = ::q::detail::wide_rational<hypot_limbs<InX, InY>>;
      const F a{::q::detail::exact_of<hypot_limbs<InX, InY>>(::q::detail::abs_bound<InX>)};
      const F b{::q::detail::exact_of<hypot_limbs<InX, InY>>(::q::detail::abs_bound<InY>)};
      return engine::lattice_bound<N, true>(
        engine::sqrt_core<hypot_limbs<InX, InY>, engine::hypot_bits<InX, InY>>{a * a + b * b});
    }
    template <grid_number N, num_like InX, num_like InY>
    inline constexpr grid_number hypot_hi = hypot_upper<N, InX, InY>();
    template <grid_number N, num_like InX, num_like InY>
    using hypot = id<key{grid{{0, hypot_hi<N, InX, InY>}, N}, engine::result_policy<InX>}>;

    // pow: b^e is monotone in each argument for b > 0, so the extremes are at the corners of the input rectangle.
    template <num_like InB, num_like InE>
    using pow_core = engine::pow_core<engine::input_limbs<InB>,
                                      engine::input_limbs<InE>,
                                      engine::in_mag<InE>,
                                      engine::pow_kmax<InB, InE>,
                                      engine::input_bits<InB>,
                                      engine::input_bits<InE>>;
    template <grid_number N, num_like InB, num_like InE, bool BUp, bool EUp, bool Up>
    inline constexpr grid_number pow_corner = engine::lattice_bound<N, Up>(
      pow_core<InB, InE>{engine::grid_input<InB>(BUp ? upper_of<InB> : lower_of<InB>),
                         engine::grid_input<InE>(EUp ? upper_of<InE> : lower_of<InE>)});
    // The least (Up: greatest) bound over the four corners.
    template <grid_number N, num_like InB, num_like InE, bool Up>
    inline constexpr grid_number pow_extreme = []
    {
      static_assert(lower_of<InB> > 0,
                    "q::math::pow: the deduced output needs a base grid above 0 - name the output: "
                    "pow<C>(b, e)");
      const std::initializer_list<grid_number> c{pow_corner<N, InB, InE, false, false, Up>,
                                                 pow_corner<N, InB, InE, false, true, Up>,
                                                 pow_corner<N, InB, InE, true, false, Up>,
                                                 pow_corner<N, InB, InE, true, true, Up>};
      return Up ? std::max(c) : std::min(c);
    }();
    template <grid_number N, num_like InB, num_like InE>
    using pow =
      id<key{grid{{pow_extreme<N, InB, InE, false>, pow_extreme<N, InB, InE, true>}, N}, engine::result_policy<InB>}>;
  } // namespace results

  // What every rounding function has in common, by arity; then each tag (math/detail/functions.hpp):
  // its domain, deduced output and evaluation.
  template <std::size_t Arity>
  struct rounding_fn
  {
    static constexpr bool rounds = true;
    template <class... In>
    static constexpr bool takes = sizeof...(In) == Arity && (num_like<In> && ...);
    template <class... In>
    static constexpr bool domain = true;
    // The arguments' notch: the gcd of their value units (0 when one has none).
    template <class... In>
    static constexpr grid_number notch = []
    {
      if constexpr (Arity == 1)
        return notch_of<In...[0]>;
      else
        return engine::gcd_notch<In...[0], In...[1]>;
    }();
  };

  // One-input functions: the domain (`true` for none), the double kernel's argument range
  // (fp_ok), and the integer core.
#define LIBQ_ENGINE_UNARY(fn, known, domain_v, msg, fp_ok, ...)                                                  \
  struct fn##_fn : rounding_fn<1>                                                                                \
  {                                                                                                              \
    template <class... In>                                                                                       \
    static constexpr bool domain = []                                                                            \
    {                                                                                                            \
      using In0 [[maybe_unused]] = In...[0];                                                                     \
      return domain_v;                                                                                           \
    }();                                                                                                         \
    template <grid_number N, num_like In>                                                                        \
    using result_on = results::fn<N, In>;                                                                        \
    template <num_like Out, num_like In>                                                                         \
    [[nodiscard]] static constexpr Out eval(In x)                                                                \
    {                                                                                                            \
      static_assert(domain<In>, "q::math::" #fn ": " msg);                                                       \
      require_rounding<Out>();                                                                                   \
      if constexpr (anchoring::unanchored_call<Out, In>)                                                         \
        return anchoring::via_anchored<Out>([]<num_like O>(auto v) { return fn##_fn::eval<O>(v); }, x);          \
      else                                                                                                       \
      {                                                                                                          \
        using core = __VA_ARGS__;                                                                                \
        LIBQ_ENGINE_TABLE(Out, In, x)                                                                            \
        LIBQ_ENGINE_KERNEL_TIERS(Out, In, fn, known, x, (fp_ok),                                                 \
                                   engine::evaluate<Out, engine::start_bits<Out>>(core{engine::exact_input(x)})) \
      }                                                                                                          \
    }                                                                                                            \
  };

  LIBQ_ENGINE_UNARY(exp, one_at_zero, true, "", engine::in_max<In> <= 700, cores::exp<In, engine::exp_out_kmax<Out, In>>)
  LIBQ_ENGINE_UNARY(exp2, (known_powers{2, false}), true, "", engine::in_max<In> <= 1000, cores::exp2<In, engine::exp_out_kmax<Out, In>>)
  LIBQ_ENGINE_UNARY(sin, zero_at_zero, true, "", engine::in_max<In> <= 0x1p20, cores::sin<In>)
  LIBQ_ENGINE_UNARY(cos, one_at_zero, true, "", engine::in_max<In> <= 0x1p20, cores::cos<In>)
  LIBQ_ENGINE_UNARY(atan, zero_at_zero, true, "", true, cores::atan<In>)
  LIBQ_ENGINE_UNARY(sinh, zero_at_zero, true, "", engine::in_max<In> <= 700, cores::sinh<In, engine::exp_out_kmax<Out, In>>)
  LIBQ_ENGINE_UNARY(cosh, one_at_zero, true, "", engine::in_max<In> <= 700, cores::cosh<In, engine::exp_out_kmax<Out, In>>)
  LIBQ_ENGINE_UNARY(tanh, zero_at_zero, true, "", engine::in_max<In> <= 300, cores::tanh<In>)
  LIBQ_ENGINE_UNARY(asinh, zero_at_zero, true, "", engine::in_max<In> <= 0x1p500, cores::ahyp<In, engine::ahyp::asinh>)
  LIBQ_ENGINE_UNARY(cbrt, known_cube{}, true, "", true, cores::cbrt<In>)
  LIBQ_ENGINE_UNARY(log, zero_at_one, (lower_of<In0> > 0), "input must be strictly positive", true, cores::log<In>)
  LIBQ_ENGINE_UNARY(log2, (known_powers{2, true}), (lower_of<In0> > 0), "input must be strictly positive", true, cores::log2<In>)
  LIBQ_ENGINE_UNARY(log10, (known_powers{10, true}), (lower_of<In0> > 0), "input must be strictly positive", true, cores::log10<In>)
  LIBQ_ENGINE_UNARY(asin, zero_at_zero, (lower_of<In0> >= -1 && upper_of<In0> <= 1), "input must be in [-1, 1]", true,
                      cores::asin<In>)
  LIBQ_ENGINE_UNARY(acos, zero_at_one, (lower_of<In0> >= -1 && upper_of<In0> <= 1), "input must be in [-1, 1]", true,
                      cores::acos<In>)
  LIBQ_ENGINE_UNARY(acosh, zero_at_one, (lower_of<In0> >= 1), "input must be at least 1", engine::in_max<In> <= 0x1p500,
                      cores::ahyp<In, engine::ahyp::acosh>)
  LIBQ_ENGINE_UNARY(atanh, zero_at_zero, (lower_of<In0> > -1 && upper_of<In0> < 1), "input must be in (-1, 1)",
                      (engine::near_pole_ok<Out, In>), cores::ahyp<In, engine::ahyp::atanh>)
#undef LIBQ_ENGINE_UNARY

#ifndef LIBQ_MATH_NO_FP
  template <num_like Out, num_like In>
  [[gnu::always_inline]] inline bool sqrt_known(const In& x, Out& out) noexcept
  {
    if constexpr (engine::exact_sqrt<Out, In>::exists)
      return engine::exact_sqrt<Out, In>::attempt(x, out);
    else
      return known_attempt<Out, zero_at_zero>(x, out);
  }
  template <num_like Out, num_like In>
  [[gnu::always_inline]] inline bool sqrt_pair([[maybe_unused]] const In& x, [[maybe_unused]] Out& out)
  {
    if constexpr (engine::exact_sqrt<Out, In>::exists)
      return false; // decided, or past Out's end
    else
      return engine::dd_attempt<Out, engine::fp_sqrt, results::inside_v<results::sqrt, Out, engine::fp_sqrt, In>>(x, out);
  }
#endif

  // sqrt: a grid that reaches below 0 is rejected.
  struct sqrt_fn : rounding_fn<1>
  {
    template <class... In>
    static constexpr bool domain = lower_of<In...[0]> >= 0;
    template <grid_number N, num_like In>
    using result_on = results::sqrt<N, In>;
    template <num_like Out, num_like In>
    [[nodiscard]] static constexpr Out eval(In x)
    {
      static_assert(domain<In>,
                    "q::math::sqrt: input must be non-negative - take abs(x), or store x into a "
                    "non-negative grid first");
      require_rounding<Out>();
      if constexpr (anchoring::unanchored_call<Out, In>)
        return anchoring::via_anchored<Out>([]<num_like O>(auto v) { return sqrt_fn::eval<O>(v); }, x);
      else
      {
        // The integers decide every input, and cost no more than the double tier.
        LIBQ_ENGINE_TIERS(Out,
                            (engine::fp_tier<Out, engine::fp_sqrt, In> && !engine::exact_sqrt<Out, In>::exists),
                            (engine::exact_sqrt<Out, In>::exists || engine::dd_tier<Out, In>),
                            (sqrt_known<Out>(x, r)),
                            (engine::fp_attempt<Out, engine::fp_sqrt>(x, r)),
                            (sqrt_pair<Out>(x, r)),
                            engine::evaluate<Out, engine::start_bits<Out>>(cores::sqrt<In>{engine::exact_input(x)}))
      }
    }
  };

  // tan on one branch. A result past Out is a store, which Out's policy reports or clamps.
  struct tan_fn : rounding_fn<1>
  {
    template <class... In>
    static constexpr bool domain = tan_domain<In...[0]>;
    template <grid_number N, num_like In>
    using result_on = results::tan<N, In>;
    template <num_like Out, num_like In>
    [[nodiscard]] static constexpr Out eval(In x)
    {
      static_assert(tan_domain<In>,
                    "q::math::tan: the input interval holds a pole (an odd multiple of pi/2) - narrow "
                    "it to one branch, such as (-pi/2, pi/2)");
      require_rounding<Out>();
      static_assert(!has_flag(policy_of<Out>, wrap),
                    "q::math::tan: wrap is not supported - tan has no bound near its poles, so "
                    "the folded value cannot be computed; take an Out with clamp or the default policy");
      if constexpr (anchoring::unanchored_call<Out, In>)
        return anchoring::via_anchored<Out>([]<num_like O>(auto v) { return tan_fn::eval<O>(v); }, x);
      else
      {
        using core = cores::tan<In, engine::out_kmax<Out>>;
        LIBQ_ENGINE_TIERS(Out,
                            (engine::fp_tier<Out, engine::fp_tan, In> && engine::in_max<In> <= 0x1p20
                             && engine::near_pole_ok<Out, In>),
                            (engine::dd_tier<Out, In> && engine::in_max<In> <= 0x1p20),
                            (known_attempt<Out, zero_at_zero>(x, r)),
                            (engine::fp_attempt_tan<Out>(x, r)),
                            (engine::dd_attempt_tan<Out>(x, r)),
                            engine::evaluate<Out, engine::start_bits<Out>>(core{engine::exact_input(x)}))
      }
    }
  };

  struct atan2_fn : rounding_fn<2>
  {
    template <grid_number N, num_like InY, num_like InX>
    using result_on = results::atan2<N, InY, InX>;
    template <num_like Out, num_like InY, num_like InX>
    [[nodiscard]] static constexpr Out eval(InY y, InX x)
    {
      require_rounding<Out>();
      if constexpr (anchoring::unanchored_call<Out, InY, InX>)
        return anchoring::via_anchored<Out>(
          []<num_like O>(auto a, auto b) { return atan2_fn::eval<O>(a, b); }, y, x);
      else
      {
        constexpr std::size_t E{std::max(engine::input_limbs<InY>, engine::input_limbs<InX>)};
        constexpr int         Near{engine::input_den_bits<InY> + engine::in_mag<InX>};
        using F = ::q::detail::wide_rational<E>;
        LIBQ_ENGINE_TIERS(Out,
                            (engine::fp_tier<Out, engine::fp_atan2, InY, InX> && engine::in_max<InY> <= 0x1p500
                             && engine::in_max<InX> <= 0x1p500),
                            (engine::dd_tier<Out, InY, InX>),
                            false,
                            (engine::fp_attempt_atan2<Out>(y, x, r)),
                            (engine::dd_attempt_atan2<Out>(y, x, r)),
                            engine::evaluate<Out, engine::start_bits<Out>>(
                              engine::atan2_core<E, Near>{F{engine::exact_input(y)}, F{engine::exact_input(x)}}))
      }
    }
  };

  struct hypot_fn : rounding_fn<2>
  {
    template <grid_number N, num_like InX, num_like InY>
    using result_on = results::hypot<N, InX, InY>;
    template <num_like Out, num_like InX, num_like InY>
    [[nodiscard]] static constexpr Out eval(InX x, InY y)
    {
      require_rounding<Out>();
      if constexpr (anchoring::unanchored_call<Out, InX, InY>)
        return anchoring::via_anchored<Out>(
          []<num_like O>(auto a, auto b) { return hypot_fn::eval<O>(a, b); }, x, y);
      else
      {
        constexpr int         Bits{engine::hypot_bits<InX, InY>};
        constexpr std::size_t E   {::q::detail::limbs_for_bits(Bits)};
        using F = ::q::detail::wide_rational<E>;
        LIBQ_ENGINE_TIERS(Out,
                            (engine::fp_tier<Out, engine::fp_hypot, InX, InY> && engine::in_max<InX> <= 0x1p500
                             && engine::in_max<InY> <= 0x1p500),
                            (engine::dd_tier<Out, InX, InY>),
                            (known_hypot<Out>(x, y, r)),
                            (engine::fp_attempt_hypot<Out>(x, y, r)),
                            (engine::dd_attempt_hypot<Out>(x, y, r)),
                            engine::evaluate<Out, engine::start_bits<Out>>(
                              engine::sqrt_core<E, Bits, engine::hypot_near<InX, InY>>{
                                F{engine::exact_input(x)} * F{engine::exact_input(x)}
                                + F{engine::exact_input(y)} * F{engine::exact_input(y)}}))
      }
    }
  };

  // A result past Out is a store, which its policy reports or clamps. The deduced output takes the base's notch.
  struct pow_fn : rounding_fn<2>
  {
    template <class... In>
    static constexpr bool domain = lower_of<In...[0]> >= 0;
    template <class InB, class InE>
    static constexpr grid_number notch = ::q::detail::notched<InE> ? notch_of<InB> : grid_number{0};
    template <grid_number N, num_like InB, num_like InE>
    using result_on = results::pow<N, InB, InE>;
    template <num_like Out, num_like InB, num_like InE>
    [[nodiscard]] static constexpr auto eval(InB base, InE exp)
      -> std::conditional_t<pow_pole<InB, InE>, std::expected<Out, error>, Out>
    {
      static_assert(lower_of<InB> >= 0,
                    "q::math::pow: the base must be non-negative - pown<E>(x) takes a negative base "
                    "with an integer exponent");
      require_rounding<Out>();
      if constexpr (anchoring::unanchored_call<Out, InB, InE>)
        return anchoring::via_anchored<Out>(
          []<num_like O>(auto a, auto b) { return pow_fn::eval<O>(a, b); }, base, exp);
      else
      {
        using R = std::conditional_t<pow_pole<InB, InE>, std::expected<Out, error>, Out>;
        const auto integer = [=]() -> R
        {
          const auto b{engine::exact_input(base)};
          if (b.Num.is_zero())
          {
            const auto e{engine::exact_input(exp)};
            if constexpr (pow_pole<InB, InE>)
            {
              if (e.Num.negative())
                return std::unexpected(error::division_by_zero);
              return Out::try_make(e.Num.is_zero() ? 1 : 0); // Out's policy: range, clamp
            }
            else
              return q::detail::stored<Out>(e.Num.is_zero() ? 1 : 0);
          }
          constexpr int KMax{engine::pow_out_kmax<Out, InB, InE>};
          using core = engine::pow_core<engine::input_limbs<InB>,
                                        engine::input_limbs<InE>,
                                        engine::in_mag<InE>,
                                        KMax,
                                        engine::input_bits<InB>,
                                        engine::input_bits<InE>,
                                        0,
                                        engine::pow_exact_limbs<Out, KMax>>;
          if constexpr (pow_pole<InB, InE>)
            return engine::evaluate_checked<Out, engine::start_bits<Out>>(core{b, engine::exact_input(exp)});
          else
            return engine::evaluate<Out, engine::start_bits<Out>>(core{b, engine::exact_input(exp)});
        };
        LIBQ_ENGINE_TIERS(Out,
                            (engine::fp_tier<Out, engine::fp_pow, InB, InE>
                             && (engine::fp_exact_input<InB> || engine::in_max<InE> <= 0x1p40)),
                            (engine::dd_tier<Out, InB, InE> && engine::in_max<InE> <= 0x1p62),
                            (known_pow<Out>(engine::exact_double(base), exp, r)),
                            (engine::fp_attempt_pow<Out>(base, exp, r)),
                            (engine::dd_attempt_pow<Out>(base, exp, r)),
                            integer())
      }
    }
  };

  // Base^x.
  template <auto Base>
  struct pow_base_fn : rounding_fn<1>
  {
    template <class... In>
    static constexpr bool domain = base_ok<Base>;
    template <grid_number N, num_like In>
    using result_on = results::pow_base<N, Base, In>;
    template <num_like Out, num_like In>
    [[nodiscard]] static constexpr Out eval(In x)
    {
      static_assert(base_ok<Base>, "q::math::pow_base: Base must be an integer of at least 2");
      require_rounding<Out>();
      if constexpr (grid_base<Base> && ::q::detail::fits_int64(interval{Base, Base}))
        return pow_base_fn<static_cast<std::int64_t>(::q::detail::grid_numerator(Base))>::template eval<Out>(x);
      else if constexpr (std::integral<decltype(Base)>
                         && !::q::detail::fits_int64(interval{grid_number{Base}, grid_number{Base}}))
        return pow_base_fn<grid_number{Base}>::template eval<Out>(x); // a builtin past int64: the grid path
      else if constexpr (anchoring::unanchored_call<Out, In>)
        return anchoring::via_anchored<Out>([]<num_like O>(auto v) { return pow_base_fn::eval<O>(v); }, x);
      else
      {
        constexpr int KMax{engine::pow_base_out_kmax<Out, In, Base>};
        using core = engine::pow_core<engine::base_limbs<Base>,
                                      engine::input_limbs<In>,
                                      engine::in_mag<In>,
                                      KMax,
                                      grid_base<Base> ? engine::base_bits<Base> + 2 : 66,
                                      engine::input_bits<In>,
                                      Base,
                                      engine::pow_exact_limbs<Out, KMax>>;
        LIBQ_ENGINE_TIERS(
          Out,
          (!grid_base<Base> && engine::fp_tier<Out, engine::fp_pow_base, In> && engine::in_max<In> <= 1000),
          (!grid_base<Base> && engine::dd_tier<Out, In> && engine::in_max<In> <= 700),
          (known_pow<Out>(static_cast<double>(Base), x, r)),
          (engine::fp_attempt_pow_base<Out, Base>(x, r)),
          (engine::dd_attempt_pow_base<Out, Base>(x, r)),
          engine::evaluate<Out, engine::start_bits<Out>>(core{engine::exact_base<Base>(), engine::exact_input(x)}))
      }
    }
  };
} // namespace q::math::detail::entry

namespace q::math::detail
{
  // The grids over which a deduced output (and so a checked named one) exists.
  template <class In>
  inline constexpr bool range_bounded<entry::exp_fn, In> = engine::exp_bounded<In>;
  template <class In>
  inline constexpr bool range_bounded<entry::exp2_fn, In> = engine::exp_bounded<In>;
  template <class In>
  inline constexpr bool range_bounded<entry::sinh_fn, In> = engine::exp_bounded<In>;
  template <class In>
  inline constexpr bool range_bounded<entry::cosh_fn, In> = engine::exp_bounded<In>;
  template <class InB, class InE>
  inline constexpr bool range_bounded<entry::pow_fn, InB, InE> = engine::pow_bounded<InB, InE>;
  template <auto Base, class In>
  inline constexpr bool range_bounded<entry::pow_base_fn<Base>, In> = engine::pow_base_bounded<Base, In>;
} // namespace q::math::detail

#undef LIBQ_ENGINE_TIERS
#undef LIBQ_ENGINE_KERNEL_TIERS
#undef LIBQ_ENGINE_TABLE

#endif // LIBQ_MATH_DETAIL_ENTRY_HPP
