// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Levels, the logarithm of a ratio as a quantity (ISO 80000-3): a power level and a field level in dB and B, a
// logarithmic frequency range in octaves, semitones and cents, the reference levels whose references relate exactly
// (dBW and dBm; dBV, dBmV and dBµV; dB SPL), and the conversions to and from linear values, each rounded once.
// Not part of <q/units.hpp>.
#ifndef LIBQ_UNITS_LEVELS_HPP
#define LIBQ_UNITS_LEVELS_HPP

#include <q/id/detail/config.hpp>

#include <q/units.hpp>
#include <q/units/math.hpp>

// Left out, as they do not convert exactly (libq converts by exact ratios only): the neper (1 Np = 20/ln 10 dB),
// the decade (1 dec = log₂ 10 oct) and dBu (its reference is √0.6 V).
namespace q::units
{
  namespace isq
  {
    // A level is no plain number (L / (20 dB) is one). A power level is 10·lg of a power ratio, a field level 20·lg
    // of a field quantity's ratio (a voltage, a sound pressure): both in dB, so neither is distinct from the level.
    // They do not convert into each other; their sum is a plain level, which no conversion to linear takes.
    inline constexpr kind_def level_def{"level", isq::dimensionless, {.distinct = true}};
    inline constexpr auto     level = defined_by<level_def>;
    inline constexpr kind_def power_level_def{"power_level", isq::level};
    inline constexpr auto     power_level = defined_by<power_level_def>;
    inline constexpr kind_def field_level_def{"field_level", isq::level};
    inline constexpr auto     field_level = defined_by<field_level_def>;
    // log₂ of a frequency ratio.
    inline constexpr kind_def logarithmic_frequency_range_def{"logarithmic_frequency_range", isq::dimensionless,
                                                              {.distinct = true}};
    inline constexpr auto     logarithmic_frequency_range = defined_by<logarithmic_frequency_range_def>;
  } // namespace isq

  inline constexpr unit_def decibel_def{"dB", isq::level};
  inline constexpr auto     decibel = defined_by<decibel_def>;
  inline constexpr unit_def bel_def{"B", detail::mag<10>, isq::level};
  inline constexpr auto     bel = defined_by<bel_def>;

  inline constexpr unit_def octave_def{"oct", isq::logarithmic_frequency_range};
  inline constexpr auto     octave = defined_by<octave_def>;
  inline constexpr unit_def semitone_def{"st", detail::mag<1_g / 12_g>, isq::logarithmic_frequency_range};
  inline constexpr auto     semitone = defined_by<semitone_def>;
  inline constexpr unit_def cent_def{"cent", detail::mag<1_g / 1200_g>, isq::logarithmic_frequency_range};
  inline constexpr auto     cent = defined_by<cent_def>;

  // Reference levels: points on a level, as ℃ is on temperature. Each absolute origin is the level of one reference
  // quantity (level_reference below); the others sit a whole number of dB from it, so they convert exactly.
  inline constexpr origin_def one_watt_def{"one_watt", isq::power_level};
  inline constexpr auto       one_watt = defined_by<one_watt_def>;
  inline constexpr origin_def one_milliwatt_def{"one_milliwatt", &one_watt_def, -30_g};
  inline constexpr auto       one_milliwatt = defined_by<one_milliwatt_def>;
  inline constexpr origin_def one_volt_def{"one_volt", isq::field_level};
  inline constexpr auto       one_volt = defined_by<one_volt_def>;
  inline constexpr origin_def one_millivolt_def{"one_millivolt", &one_volt_def, -60_g};
  inline constexpr auto       one_millivolt = defined_by<one_millivolt_def>;
  inline constexpr origin_def one_microvolt_def{"one_microvolt", &one_volt_def, -120_g};
  inline constexpr auto       one_microvolt = defined_by<one_microvolt_def>;
  inline constexpr origin_def twenty_micropascal_def{"twenty_micropascal", isq::field_level};
  inline constexpr auto       twenty_micropascal = defined_by<twenty_micropascal_def>;

  inline constexpr unit_def dBW_def{"dBW", isq::power_level, {.origin = one_watt}};
  inline constexpr auto     dBW = defined_by<dBW_def>;
  inline constexpr unit_def dBm_def{"dBm", isq::power_level, {.origin = one_milliwatt}};
  inline constexpr auto     dBm = defined_by<dBm_def>;
  inline constexpr unit_def dBV_def{"dBV", isq::field_level, {.origin = one_volt}};
  inline constexpr auto     dBV = defined_by<dBV_def>;
  inline constexpr unit_def dBmV_def{"dBmV", isq::field_level, {.origin = one_millivolt}};
  inline constexpr auto     dBmV = defined_by<dBmV_def>;
  inline constexpr unit_def dBuV_def{"dBµV", isq::field_level, {.ascii = "dBuV", .origin = one_microvolt}};
  inline constexpr auto     dBuV = defined_by<dBuV_def>;
  inline constexpr unit_def dBSPL_def{"dBSPL", isq::field_level, {.origin = twenty_micropascal}};
  inline constexpr auto     dBSPL = defined_by<dBSPL_def>;

  // The quantity 0 dB of an absolute reference level stands for, and its value in the coherent unit
  // (a specialization per absolute origin: one of your own adds one).
  template <origin_ref O>
  struct level_reference;
  template <>
  struct level_reference<&one_watt_def>
  {
    static constexpr auto        quantity = 1_q * si::watt;
    static constexpr grid_number coherent{1};
  };
  template <>
  struct level_reference<&one_volt_def>
  {
    static constexpr auto        quantity = 1_q * si::volt;
    static constexpr grid_number coherent{1};
  };
  template <>
  struct level_reference<&twenty_micropascal_def>
  {
    static constexpr auto        quantity = "1/50000"_q * si::pascal;
    static constexpr grid_number coherent{1_g / 50000_g};
  };
} // namespace q::units

namespace q::detail
{
  // L = k·lg r: k = 10 for a power level, 20 for a field level (the level's kind or an ancestor of it).
  template <reference R>
  consteval int level_factor()
  {
    for (kind_ref k{R.kind()}; has(k); k = k->Parent)
      if (k->Name == units::isq::power_level_def.Name)
        return 10;
      else if (k->Name == units::isq::field_level_def.Name)
        return 20;
    return 0;
  }
  // A level to_linear and to_level take: a power or a field level ([dB]{power_level}, [dB]{field_level}; a plain
  // level has no k), or a reference level whose absolute origin has a level_reference.
  template <class L>
  concept convertible_level =
    (is_quantity_v<L> && level_factor<L::reference>() != 0)
    || (is_quantity_point_v<L> && level_factor<L::quantity_type::reference>() != 0
        && requires { units::level_reference<absolute_of(L::origin)>::quantity; });
  // How many steps of lg one unit of the level is: k / m, the unit being m dB (1 for dB, 10 for B), a whole number.
  template <reference R>
  consteval int level_steps()
  {
    constexpr int         k{level_factor<R>()};
    constexpr grid_number s{grid_number{k} / magnitude_of(R.unit()).Ratio};
    static_assert(grid_denominator(s) == 1, "levels: the level's unit is no whole number of lg steps");
    return static_cast<int>(static_cast<std::int64_t>(grid_numerator(s)));
  }
  // A level type's values as lg r: Rep's grid scaled by C and shifted by Shift, under the call's flags F over Rep's.
  template <num_like Rep, policy_flag F, grid_number C, grid_number Shift = grid_number{0}>
  using level_lg_t =
    id<key{grid{{lower_of<Rep> * C + Shift, upper_of<Rep> * C + Shift}, notch_of<Rep> * C}, store_flags_of<Rep, F>}>;
  // A level type's quantity: the type itself, or a point's quantity type.
  template <class T>
  struct level_quantity
  {
    using type = T;
  };
  template <class T>
    requires is_quantity_point_v<T>
  struct level_quantity<T>
  {
    using type = typename T::quantity_type;
  };
  // f of a math result, or of its value when it is an expected (passed on).
  template <class R, class F>
  constexpr auto level_then(R&& r, F f)
  {
    if constexpr (expected_like<std::remove_cvref_t<R>>)
      return std::forward<R>(r).transform(f);
    else
      return f(std::forward<R>(r));
  }
} // namespace q::detail

namespace q::math::detail::engine
{
  // lg(10^x + 10^y) = max(x, y) + lg(1 + 10^−d), d = |x − y|: the level of two incoherent sources over 10 dB
  // (units::power_sum). Never rational for rational x and y: 10^D + 1 = 10^W would make 10^(1/q) a root of
  // t^n − t^m − 1, which its minimal polynomial t^q − 10 does not divide; so no exact results.
  // Near max(x, y) for a large d, lg(1 + 10^−d) ≈ 10^−d / ln 10 takes 3.32·d bits to tell from it.
  template <std::size_t E, int Mag>
  struct lg_sum_core
  {
    wide_rational<E> X, Y;
    static constexpr int deep_extra = std::max(deep_scaled(Mag + 1, 3322), 2 * fraction_bits<E>);
    template <int W>
    constexpr auto run() const
    {
      constexpr int S{W + 16};
      using I = fixed_t<S + Mag + 16>;
      constexpr std::size_t K{limbs_of<I>};
      using F = wide_rational<2 * E + 1>;
      const F  x{X}, y{Y};
      const bool x_larger{!(x < y)};
      const F  m{x_larger ? x : y};
      const F  d{x_larger ? x + F{-y.Num, y.Den} : y + F{-x.Num, x.Den}};
      // −d·ln 10 at scale S, within ⌊d⌋ + 3 units (to_q's ½, ln 10's unit times d, the product's 1).
      const I             t {-mul_q(to_q<S, K>(d), static_cast<I>(ln10_q<S>), S)};
      const std::uint64_t dt{static_cast<std::uint64_t>(static_cast<std::int64_t>(
                               rounded_div<round_mode::floor>(d.Num, d.Den)))
                             + 3};
      // 10^−d in (0, 1] at scale S; 1 + it; ln of that as an exact fraction, plus its error (d ln u = du / u, u ≥ 1).
      const fixed_approx<K> e {rescale(exp_fixed<S>(t, dt, 1), S)};
      const I               one{I{1} << S};
      const fixed_approx<K> l {log_exact<S, K, S + 2>(wide_rational<K>{one + e.Value, one})};
      // × log10 e (< 1, within a unit, and l < ln 2), the larger exactly at scale S (½).
      const I lg{mul_q(l.Value, static_cast<I>(log10e_q<S>), S)};
      return approx<K>{to_q<S, K>(m) + lg, S, l.Error + e.Error + 3};
    }
  };
} // namespace q::math::detail::engine

namespace q::units
{
  // to_linear<Out>(L): the ratio a level stands for, 10^(L / k) with k = 10 dB for a power level and 20 dB for a
  // field level, rounded once onto Out (a num). A reference level (dBm, dBV, dBSPL) gives its quantity, the reference
  // times that ratio, rounded once onto Out (a quantity of the reference's dimension).
  // Out where the grids prove that it fits, else a std::expected<Out, error>, as math::pow_base;
  // to_linear<Out>(L, clamp) puts flags over Out's own (clamp: always Out).
  template <class Out, q::detail::convertible_level L, class... Pol>
    requires q::detail::optional_flags<Pol...>
  [[nodiscard]] constexpr auto to_linear(const L& level, const Pol&...)
  {
    constexpr policy_flag F{q::detail::flags_of<Pol...>};
    if constexpr (q::detail::is_quantity_point_v<L>)
    {
      using Q   = typename L::quantity_type;
      using Ref = level_reference<q::detail::absolute_of(L::origin)>;
      using Rep = typename Out::rep;
      constexpr int         s{q::detail::level_steps<Q::reference>()};
      constexpr grid_number c{magnitude_of(Out::reference.unit()).Ratio / Ref::coherent};
      using R = q::detail::level_lg_t<Rep, F, c>;
      // The level from the absolute origin (0 dBm is −30 dBW), over k: exact.
      const auto x{level.point_for(origin_t<q::detail::absolute_of(L::origin)>{}).quantity_from_origin()
                   / (std::cw<s> * q::detail::reference_type<Q::reference>{})};
      return q::detail::level_then(math::pow_base<10, R>(x), [](const R& r) { return Out{r * Ref::quantity}; });
    }
    else
    {
      constexpr int s{q::detail::level_steps<L::reference>()};
      using R = q::detail::level_lg_t<Out, F, grid_number{1}>;
      const auto x{level / (std::cw<s> * q::detail::reference_type<L::reference>{})}; // L / k: exact
      return q::detail::level_then(math::pow_base<10, R>(x), [](const R& r) { return Out{r}; });
    }
  }

  // power_sum<Out>(a, b): the level of two incoherent sources, whose powers add,
  // 10·lg(10^(a / 10 dB) + 10^(b / 10 dB)), rounded once onto Out. a and b are power or field levels, or reference
  // levels of Out's reference (taken from Out's origin). The sum lies at most 10·lg 2 ≈ 3.01 dB above the larger one:
  // Out where its grid holds that range, else a std::expected<Out, error>; power_sum<Out>(a, b, clamp) puts flags
  // over Out's own (clamp: always Out).
  template <q::detail::convertible_level Out, class A, class B, class... Pol>
    requires q::detail::optional_flags<Pol...>
  [[nodiscard]] constexpr auto power_sum(const A& a, const B& b, const Pol&...)
  {
    constexpr policy_flag F{q::detail::flags_of<Pol...>};
    constexpr bool point{q::detail::is_quantity_point_v<Out>};
    using Q = typename q::detail::level_quantity<Out>::type;
    // The levels over 10 dB, in lg (from Out's origin for reference levels): exact.
    constexpr grid_number m{magnitude_of(Q::reference.unit()).Ratio};
    static_assert(q::detail::grid_denominator(grid_number{10} / m) == 1,
                  "levels: the level's unit is no whole lg step");
    constexpr int s{static_cast<int>(static_cast<std::int64_t>(q::detail::grid_numerator(grid_number{10} / m)))};
    const auto over = [](const auto& l)
    {
      if constexpr (point)
        return (l.point_for(origin_t<Out::origin>{}).quantity_from_origin()
                / (std::cw<s> * q::detail::reference_type<Q::reference>{}))
          .numerical_value_in(one);
      else
        return (l / (std::cw<s> * q::detail::reference_type<Q::reference>{})).numerical_value_in(one);
    };
    const auto x{over(a)};
    const auto y{over(b)};
    using X = std::remove_cvref_t<decltype(x)>;
    using Y = std::remove_cvref_t<decltype(y)>;
    using R = q::detail::level_lg_t<typename Q::rep, F, m / grid_number{10}>;
    namespace engine = math::detail::engine;
    constexpr std::size_t E{std::max(engine::input_limbs<X>, engine::input_limbs<Y>)};
    using G = q::detail::wide_rational<E>;
    const engine::lg_sum_core<E, std::max(engine::in_mag<X>, engine::in_mag<Y>) + 1> core{
      G{engine::exact_input(x)}, G{engine::exact_input(y)}};
    const auto out = [](const R& r) { return Out{r * std::cw<s>, q::detail::reference_type<Q::reference>{}}; };
    // Proven: R holds [max of the lower ends, max of the upper ends + lg 2] (lg 2 < 0.30103).
    constexpr grid_number lo{lower_of<X> < lower_of<Y> ? lower_of<Y> : lower_of<X>};
    constexpr grid_number hi{(upper_of<X> < upper_of<Y> ? upper_of<Y> : upper_of<X>) + 30103_g / 100000_g};
    if constexpr (has_flag(policy_of<R>, clamp) || (lower_of<R> <= lo && hi <= upper_of<R>))
      return out(math::detail::entry::anchoring::evaluate<R>(core));
    else
      return math::detail::entry::anchoring::evaluate_checked<R>(core).transform(out);
  }

  // to_level<Out>(x): the level k·lg x of a ratio x (a num), rounded once onto Out (a power or field level).
  // Into a reference level, x is a quantity of the reference's dimension: k·lg(x / reference).
  // Out where the grids prove that it fits, else a std::expected<Out, error>, as math::log10;
  // to_level<Out>(x, clamp) puts flags over Out's own (clamp: always Out).
  template <q::detail::convertible_level Out, class X, class... Pol>
    requires q::detail::optional_flags<Pol...>
  [[nodiscard]] constexpr auto to_level(const X& x, const Pol&...)
  {
    constexpr policy_flag F{q::detail::flags_of<Pol...>};
    if constexpr (q::detail::is_quantity_point_v<Out>)
    {
      using Q   = typename Out::quantity_type;
      using Ref = level_reference<q::detail::absolute_of(Out::origin)>;
      using Rep = typename Q::rep;
      constexpr int         s{q::detail::level_steps<Q::reference>()};
      // lg(x / reference) = L / s + offset / k, the offset being Out's origin's from the absolute one.
      constexpr grid_number shift{q::detail::offset_of(Out::origin)
                                  / grid_number{q::detail::level_factor<Q::reference>()}};
      static_assert(q::detail::grid_denominator(shift) == 1,
                    "levels: the origin is no whole number of lg steps from its reference");
      constexpr int sh{static_cast<int>(static_cast<std::int64_t>(q::detail::grid_numerator(shift)))};
      using R = q::detail::level_lg_t<Rep, F, grid_number{1} / grid_number{s}, shift>;
      return q::detail::level_then(math::log10<R>(x / Ref::quantity), [](const R& r) {
        return Out{(r - std::cw<sh>) * std::cw<s>, q::detail::reference_type<Q::reference>{}};
      });
    }
    else
    {
      constexpr int s{q::detail::level_steps<Out::reference>()};
      using R = q::detail::level_lg_t<typename Out::rep, F, grid_number{1} / grid_number{s}>;
      return q::detail::level_then(math::log10<R>(x), [](const R& r) {
        return Out{r * std::cw<s>, q::detail::reference_type<Out::reference>{}};
      });
    }
  }
} // namespace q::units

#endif // LIBQ_UNITS_LEVELS_HPP
