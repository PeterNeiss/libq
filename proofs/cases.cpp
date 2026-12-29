// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Results of the library's own functions on random inputs, one case per line, for Check.lean to compute again with the
// definitions that the proofs are about. check.sh builds and runs it. Doubles print as their bits.
#include <q/math.hpp>
#include <q/units/geoalg.hpp>
#include <q/units/levels.hpp>
#include <q/units/math.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <utility>

using namespace q;
using namespace q::detail;
namespace engine = q::math::detail::engine;
namespace fpk    = q::math::detail::fp;
namespace ddk    = q::math::detail::dd;
namespace gaexp  = q::detail::gaexp;

// Angle units with a factor of π besides the degree, for tan across π (in q::units, where a unit's text finds them).
namespace q::units::proof_units
{
  inline constexpr auto turn = q::unit<"tr", 360_q * si::degree>;
  inline constexpr auto gon  = q::unit<"gon", 0.9_q * si::degree>;
  inline constexpr auto gturn = q::unit<"Gtr", 2'000'000'000_q * pi * si::radian>; // 10⁹ turns: Down = 30
  // Vectors and planes of a geometric algebra, for exp.
  inline constexpr auto ga_e1 = q::basis_vector<"e₁", q::geometric<+1>, {.ascii = "e1"}>;
  inline constexpr auto ga_e2 = q::basis_vector<"e₂", q::geometric<+1>, {.ascii = "e2"}>;
  inline constexpr auto ga_e3 = q::basis_vector<"e₃", q::geometric<+1>, {.ascii = "e3"}>;
  inline constexpr auto ga_i  = q::unit<"i", ga_e1 * ga_e2>;
  inline constexpr auto ga_j  = q::unit<"j", ga_e3 * ga_e1>;
  inline constexpr auto ga_k  = q::unit<"k", ga_e2 * ga_e3>;
} // namespace q::units::proof_units

std::mt19937_64 rng;

double unit01() { return std::ldexp(static_cast<double>(rng() >> 11), -53); } // in [0, 1)
int    below(int n) { return static_cast<int>(rng() % static_cast<std::uint64_t>(n)); }

void put(double d) { std::cout << ' ' << std::bit_cast<std::uint64_t>(d); }
void put(std::int64_t n) { std::cout << ' ' << n; }
template <std::size_t K>
void put(const wide_sint<K>& v)
{
  const wide_uint<K> m{v.negative() ? -v : v};
  std::cout << (v.negative() ? " -0x" : " 0x") << std::hex;
  for (std::size_t i = K; i-- > 0;)
    for (int s = 60; s >= 0; s -= 4)
      std::cout << ((m.Word[i] >> s) & 15);
  std::cout << std::dec;
}
// A decided index, or -.
template <class Out>
void put(bool decided, const Out& r)
{
  if (decided)
    put(value_index<std::int64_t>(r));
  else
    std::cout << " -";
}

// K: a constant by name. M: a fit by name and length, its coefficients from the constant term up and its error.
void constant(const char* name, double v)
{
  std::cout << "K " << name;
  put(v);
  std::cout << '\n';
}
template <std::size_t N>
void fit(const char* name, const fpk::minimax::fit<N>& f)
{
  std::cout << "M " << name << ' ' << N;
  for (std::size_t i = N; i-- > 0;)
    put(f.C[i]);
  put(f.Err);
  std::cout << '\n';
}
void constants()
{
  constant("two_over_pi", fpk::two_over_pi), constant("pi_half", fpk::pi_half), constant("half_pi_lo", fpk::half_pi_lo);
  constant("log2e", fpk::log2e), constant("ln2_hi", fpk::ln2_hi), constant("ln2_lo", fpk::ln2_lo);
  constant("sqrt_half", fpk::sqrt_half);
  []<int... I>(std::integer_sequence<int, I...>) { (fit("exp", fpk::minimax::exp_fit<4 + I>), ...); }(
    std::make_integer_sequence<int, fpk::minimax::exp_max - 3>{});
  []<int... I>(std::integer_sequence<int, I...>) { (fit("atanh", fpk::minimax::atanh_fit<2 + I>), ...); }(
    std::make_integer_sequence<int, fpk::minimax::atanh_max - 1>{});
}

// The output: its mode, notch p/q, first and last index, and policy (0 clamp, 1 wrap, 2 report).
template <class Out>
void output(const auto& tag)
{
  using I = wide_sint<4>;
  std::cout << tag;
  put(static_cast<std::int64_t>(engine::out_rounding<Out>));
  put(static_cast<I>(grid_numerator(notch_of<Out>)));
  put(static_cast<I>(grid_denominator(notch_of<Out>)));
  put(static_cast<I>(slot_base<Out>));
  put(static_cast<I>(slot_base<Out> + grid_of<Out>.step_count()));
  put(std::int64_t{has_flag(policy_of<Out>, clamp) ? 0 : has_flag(policy_of<Out>, wrap) ? 1 : 2});
}

// I: fast_index, decide_fast and decide of a K-limb approx.
template <class Out, std::size_t K>
void integers(int n)
{
  constexpr auto       f{engine::fast_notch<Out>};
  constexpr round_mode M{engine::out_rounding<Out>};
  static_assert(engine::fast_slots<Out, K>);
  while (n-- > 0)
  {
    wide_sint<K> y;
    for (auto& w : y.Word)
      w = rng();
    y = y >> (2 + below(64 * static_cast<int>(K) - 3));
    if (rng() % 2) // few low bits: often on an edge between two slots
    {
      const int z{below(64 * static_cast<int>(K) - 1)};
      y = (y >> z) << z;
    }
    const int           scale{f.Shift + 1 + below(64 * static_cast<int>(K) + 70)};
    const std::uint64_t e{std::max<std::uint64_t>(rng() >> (2 + below(62)), 1)};
    output<Out>('I');
    put(static_cast<std::int64_t>(K));
    put(static_cast<wide_sint<2>>(wide_uint<1>{f.Q}));
    put(std::int64_t{f.Shift});
    put(y);
    put(std::int64_t{scale});
    put(static_cast<std::int64_t>(e));
    put(engine::fast_index<Out, M>(y, scale));
    if (wide_sint<K + 2> j{}; engine::decide_fast<Out, M>(y, e, scale, j))
      put(j);
    else
      std::cout << " -";
    if (const auto d = engine::decide<Out>(engine::approx<K>{y, scale, e}); d.Decided)
      put(d.Index);
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// A value near Out's range, half of the time on or next to a rounding boundary.
template <class Out>
double value()
{
  const double lo{static_cast<double>(lower_of<Out>)}, hi{static_cast<double>(upper_of<Out>)};
  const double notch{static_cast<double>(notch_of<Out>)}, v{lo + (hi - lo) * (1.1 * unit01() - 0.05)};
  if (rng() % 2)
    return v;
  return std::nearbyint(v / notch * 2) * notch / 2 + std::ldexp(notch * (below(3) - 1), -below(50));
}

// F: fp_decide. D: dd_decide, with the constants it derives from Out.
template <class Out>
void doubles(int n)
{
  while (n-- > 0)
  {
    const double v{value<Out>()};
    const double bound{std::fabs(v) * 0x1p-52 + std::ldexp(static_cast<double>(notch_of<Out>), -1 - below(50))};
    Out          r{};
    const bool   decided{engine::fp_decide<Out>(v, bound, r)};
    output<Out>('F');
    put(v);
    put(bound);
    put(decided, r);
    std::cout << '\n';
  }
}
template <class Out>
void double_doubles(int n)
{
  constexpr ddk::dd s{ddk::div(engine::notch_q_dd<Out>, engine::notch_p_dd<Out>)};
  constexpr double  lo{static_cast<double>(static_cast<std::int64_t>(slot_base<Out>)) - 1024};
  constexpr double  hi{static_cast<double>(static_cast<std::int64_t>(slot_base<Out> + grid_of<Out>.step_count())) + 1024};
  constexpr double  most{std::max(-lo, hi)};
  constexpr double  margin{(engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52};
  while (n-- > 0)
  {
    const double notch{static_cast<double>(notch_of<Out>)};
    double       h{value<Out>()}, l{std::ldexp(h * (2 * unit01() - 1), -54 - below(8))};
    double       bound{std::ldexp(notch, -1 - below(60))};
    if (rng() % 2) // about the margin away from a boundary, where the margin alone decides
    {
      h     = std::nearbyint(h / notch * 2) * notch / 2;
      l     = (2 * unit01() - 1) * 3 * margin * notch;
      bound = std::ldexp(notch, -70);
    }
    if (rng() % 8 == 0) // past an end by some thousand notches, with a bound that may reach back
    {
      h     = (rng() % 2 ? lo - 4096 * unit01() : hi + 4096 * unit01()) * notch;
      l     = 0;
      bound = std::ldexp(notch, below(14));
    }
    const ddk::dd v{ddk::fast_two_sum(h, l)};
    Out           r{};
    const bool    decided{engine::dd_decide<Out>(v, bound, r)};
    const ddk::dd t{engine::dyadic_notch<Out> ? ddk::dd{v.Hi * s.Hi, v.Lo * s.Hi} : ddk::mul(v, s)};
    output<Out>('D');
    for (const double d : {lo, hi, margin, 1.5 * s.Hi, bound, t.Hi, t.Lo})
      put(d);
    put(decided, r);
    put(v.Hi), put(v.Lo);
    std::cout << '\n';
  }
}

// parts  dd_decide_parts onto Out, with a low part of at most 2^-14 of the value, as a kernel's:
//        the limit, the parts, whether it answers, and the slot.
template <class Out>
void parts_decisions(int n)
{
  static_assert(engine::decides_parts<Out>);
  constexpr double s{ddk::div(engine::notch_q_dd<Out>, engine::notch_p_dd<Out>).Hi};
  while (n-- > 0)
  {
    ddk::quick_parts v{value<Out>(), 0, (2 * unit01() - 1) * std::ldexp(1.0, -14 - below(12)), 0};
    if (rng() % 8 == 0) // past an end, or past the indices it reads
      v.P *= std::ldexp(1.0, below(70));
    v.A    = v.P * std::ldexp(2 * unit01() - 1, -below(8));
    v.Rest = v.P * std::ldexp(2 * unit01() - 1, -40 - below(20));
    if (rng() % 2) // next to a boundary, by about the limit's distance
    {
      const double notch{1 / s}, side{std::nearbyint(v.P / notch * 2) * notch / 2};
      v = {side, 0x1p-20 * side, (2 * unit01() - 1) * 0x1p-20, 0};
      v.Rest = -v.A * v.E + (2 * unit01() - 1) * std::ldexp(notch, -30 - below(16));
    }
    const double limit{0.5 - std::ldexp(1 + unit01(), -2 - below(40))};
    Out          r{};
    const bool   decided{engine::dd_decide_parts<Out, false>(v, limit, r)};
    output<Out>("parts");
    for (const double d : {limit, v.P, v.A, v.E, v.Rest})
      put(d);
    put(decided, r);
    std::cout << '\n';
  }
}

template <policy_flag M>
void decisions(int n)
{
  using A = id<key{grid{{-1, 1}, per<16>}, M}>;
  using B = id<key{grid{{-100, 300}, rational{1, 1000}}, M}>;
  using C = id<key{grid{{0, 21}, rational{3, 7}}, M | clamp}>;
  using D = id<key{grid{{-8, 8}, rational{1, 10}}, M | wrap}>;
  using E = id<key{grid{{-4, 4}, per<(std::int64_t{1} << 40)>}, M}>;
  using F = id<key{grid{{-1, 1}, per<(std::int64_t{1} << 50)>}, M | clamp}>;
  using G = id<key{grid{{-100, 300}, rational{1, 1'000'000'000'000'000}}, M}>;
  integers<A, 1>(n), integers<B, 2>(n), integers<C, 1>(n), integers<D, 3>(n), integers<E, 2>(n);
  doubles<A>(n), doubles<B>(n), doubles<C>(n), doubles<D>(n), doubles<E>(n);
  double_doubles<E>(n), double_doubles<F>(n), double_doubles<G>(n);
  parts_decisions<E>(n), parts_decisions<F>(n), parts_decisions<id<key{grid{{-1000, 8}, 2}, M | clamp}>>(n);
  parts_decisions<id<key{grid{{-4, 4}, per<(std::int64_t{1} << 60)>}, M | wrap}>>(n);
}

// T: the double tier's sin (shift 0) and cos (1) at the target T, with its sizes, constants and bound.
template <int T>
void trig(int n)
{
  using K = fpk::trig_k<T>;
  while (n-- > 0)
  {
    double x{(2 * unit01() - 1) * std::ldexp(1.0, 20 - below(40))};
    if (rng() % 4 == 0) // next to a quadrant's edge
      x = std::nearbyint(x) * fpk::pi_half / 2;
    if (!(std::fabs(x) <= 0x1p20))
      continue;
    const bool   cos{rng() % 2 != 0};
    double       bound;
    const double v{cos ? K::cos(x, bound) : K::sin(x, bound)};
    std::cout << 'T';
    put(std::int64_t{K::NS});
    put(std::int64_t{K::NC});
    put(K::Rel);
    put(K::AbsX);
    put(std::int64_t{cos});
    put(x);
    put(v);
    put(bound);
    std::cout << '\n';
  }
}

// X: input_double of index j on a notch whose values are no doubles.
template <class In>
void inputs(int n)
{
  static_assert(engine::small_index<In> && !engine::fp_exact_input<In>);
  while (n-- > 0)
  {
    const In x{In::from_raw(raw_from_offset<In>(rng() % (static_cast<std::uint64_t>(grid_of<In>.step_count()) + 1)), unsafe)};
    std::cout << 'X';
    put(static_cast<std::int64_t>(grid_numerator(notch_of<In>)));
    put(static_cast<std::int64_t>(grid_denominator(notch_of<In>)));
    put(value_index<std::int64_t>(x));
    put(engine::input_double(x));
    std::cout << '\n';
  }
}

// C: trig_core at precision W of x = num/den, |x| < 2^Mag.
template <int Mag, int... W>
void cores(int n)
{
  while (n-- > 0)
  {
    const auto          den{static_cast<std::int64_t>(rng() >> (1 + below(62))) + 1};
    const double        x{(2 * unit01() - 1) * std::ldexp(1.0, Mag - below(12))};
    const auto          num{static_cast<std::int64_t>(std::fmax(-0x1p62, std::fmin(0x1p62, x * static_cast<double>(den))))};
    const wide_rational<1> v{wide_sint<1>{num}, wide_sint<1>{den}};
    const auto one = [&]<engine::trig Fn, int P>()
    {
      const auto a{engine::trig_core<1, Mag, Fn, 1>{v}.template run<P>()};
      std::cout << 'C';
      for (const std::int64_t i : {std::int64_t{Mag}, std::int64_t{Fn == engine::trig::cos}, num, den, std::int64_t{P}})
        put(i);
      put(a.Value);
      put(std::int64_t{a.Scale});
      put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    (one.template operator()<engine::trig::sin, W>(), ...);
    (one.template operator()<engine::trig::cos, W>(), ...);
  }
}

// R: the integer path's result for sin or cos of x onto Out, with its precisions: the start, the cap and the deep step.
template <class Out, class In, engine::trig Fn>
void results(int n)
{
  using core = engine::trig_core<engine::input_limbs<In>, engine::in_mag<In>, Fn, 1>;
  constexpr int W{engine::start_bits<Out>};
  while (n-- > 0)
  {
    const In x{In::from_raw(raw_from_offset<In>(rng() % (static_cast<std::uint64_t>(grid_of<In>.step_count()) + 1)), unsafe)};
    const auto v{engine::exact_input(x)};
    output<Out>('R');
    for (const std::int64_t i : {std::int64_t{Fn == engine::trig::cos}, std::int64_t{engine::in_mag<In>},
                                 static_cast<std::int64_t>(engine::input_limbs<In>), static_cast<std::int64_t>(v.Num),
                                 static_cast<std::int64_t>(v.Den), std::int64_t{W}, std::int64_t{engine::precision_cap(W)},
                                 std::int64_t{engine::deep_bits<core, W>}})
      put(i);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{v})));
    std::cout << '\n';
  }
}
template <class Out>
void results(int n)
{
  using I = id<"[-4..4] 1/1024">;
  using J = id<"[-1000000..1000000] 1/1000">;
  results<Out, I, engine::trig::sin>(n), results<Out, I, engine::trig::cos>(n);
  results<Out, J, engine::trig::sin>(n), results<Out, J, engine::trig::cos>(n);
}

// E: the double tier's exp at the target T, with its size, constant and bound.
template <int T>
void exps(int n)
{
  using K = fpk::exp_k<T>;
  while (n-- > 0)
  {
    const double x{(2 * unit01() - 1) * std::ldexp(700.0, -below(30))};
    double       bound;
    const double v{K::exp(x, bound)};
    std::cout << 'E';
    put(std::int64_t{K::N});
    put(K::Rel);
    put(x);
    put(v);
    put(bound);
    std::cout << '\n';
  }
}

// e: the double tier's exp2, as E. l: its log2 (0) and log10 (1).
template <int T>
void exps_logs_base(int n)
{
  using K = fpk::exp_k<T>;
  using L = fpk::log_k<T>;
  while (n-- > 0)
  {
    const double x{(2 * unit01() - 1) * std::ldexp(1000.0, -below(30))}, y{std::ldexp(1 + unit01(), 64 - below(128))};
    const bool   ten{rng() % 2 != 0};
    double       bound, bound_l;
    const double v{K::exp2(x, bound)}, l{ten ? L::log10(y, bound_l) : L::log2(y, bound_l)};
    std::cout << 'e';
    put(std::int64_t{K::N}), put(K::Rel2), put(x), put(v), put(bound);
    std::cout << "\nl";
    put(std::int64_t{ten}), put(std::int64_t{L::N}), put(ten ? L::Rel10 : L::Rel2), put(y), put(l), put(bound_l);
    std::cout << '\n';
  }
}

// c: the double tier's sinh (0 the plain form, 1 the sharp one), cosh (2) and tanh (3), with Rel and Abs of the bound and
// the bound.
template <int T>
void hyperbolics(int n)
{
  using K = fpk::exp_k<T>;
  constexpr bool plain{T <= fpk::plain_bits};
  while (n-- > 0)
  {
    const double x{(2 * unit01() - 1) * std::ldexp(700.0, -below(30))};
    double       bound;
    const auto   line = [&](std::int64_t fn, double v, double rel, double abs)
    {
      std::cout << 'c';
      put(fn), put(std::int64_t{K::N}), put(std::int64_t{K::NSh}), put(rel), put(abs), put(x), put(v), put(bound);
      std::cout << '\n';
    };
    const double s{K::sinh(x, bound)};
    line(plain ? 0 : 1, s, plain ? K::SinhPlainRel : K::SinhRel, plain ? K::SinhPlainAbs : 0);
    line(2, K::cosh(x, bound), K::CoshRel, 0);
    if (std::fabs(x) <= 300)
      line(3, K::tanh(x, bound), K::TanhRel, K::TanhAbs);
  }
}

// A fraction below 2^mag, half of the time where e^x passes 2^kmax: there the cores' shifts are least, and past it their
// stand-in begins.
std::pair<std::int64_t, std::int64_t> growing_argument(int mag, int kmax)
{
  const auto   den{static_cast<std::int64_t>(rng() >> (13 + below(50))) + 1};
  const double x{rng() % 2 ? (2 * unit01() - 1) * std::ldexp(1.0, mag - below(22))
                           : (rng() % 2 ? 1 : -1) * (kmax + 3 * unit01()) * fpk::ln2_full};
  return {static_cast<std::int64_t>(x * static_cast<double>(den)), den};
}

// h: hyp_core (0 sinh, 1 cosh, 2 tanh) at precision W of x = num/den, |x| < 2^Mag.
template <int Mag, int KMax, int... W>
void hyp_cores(int n)
{
  while (n-- > 0)
  {
    const auto [num, den] = growing_argument(Mag, KMax);
    const auto one = [&]<engine::hyp Fn, int P>()
    {
      const auto a{engine::hyp_core<1, Mag, Fn, KMax>{{wide_sint<1>{num}, wide_sint<1>{den}}}.template run<P>()};
      std::cout << 'h';
      for (const std::int64_t i : {std::int64_t{Fn == engine::hyp::cosh} + 2 * std::int64_t{Fn == engine::hyp::tanh},
                                   std::int64_t{KMax}, num, den, std::int64_t{P}})
        put(i);
      put(a.Value);
      put(std::int64_t{a.Scale});
      put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    (one.template operator()<engine::hyp::sinh, W>(), ...);
    (one.template operator()<engine::hyp::cosh, W>(), ...);
    (one.template operator()<engine::hyp::tanh, W>(), ...);
  }
}

// j: the integer path's result for sinh, cosh or tanh of x onto Out.
template <engine::hyp Fn, class Out, class In>
void hyp_results(int n)
{
  constexpr int KMax{Fn == engine::hyp::tanh ? 1 : engine::exp_out_kmax<Out, In>}, W{engine::start_bits<Out>};
  using core = engine::hyp_core<engine::input_limbs<In>, engine::in_mag<In>, Fn, KMax>;
  while (n-- > 0)
  {
    const In x{In::from_raw(raw_from_offset<In>(rng() % (static_cast<std::uint64_t>(grid_of<In>.step_count()) + 1)), unsafe)};
    const auto v{engine::exact_input(x)};
    output<Out>('j');
    for (const std::int64_t i : {std::int64_t{Fn == engine::hyp::cosh} + 2 * std::int64_t{Fn == engine::hyp::tanh}, std::int64_t{KMax},
                                 std::int64_t{engine::in_mag<In>}, static_cast<std::int64_t>(engine::input_limbs<In>),
                                 static_cast<std::int64_t>(v.Num), static_cast<std::int64_t>(v.Den), std::int64_t{W},
                                 std::int64_t{engine::deep_bits<core, W>}})
      put(i);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{v})));
    std::cout << '\n';
  }
}

// G: exp_core at precision W of x = num/den, |x| < 2^Mag.
// g: exp2_core.
template <int Mag, int KMax, int... W>
void exp_cores(int n)
{
  while (n-- > 0)
  {
    const auto [num, den] = growing_argument(Mag, KMax);
    const auto one = [&]<int P>()
    {
      const auto line = [&](char tag, std::int64_t num, const auto& a)
      {
        std::cout << tag;
        for (const std::int64_t i : {std::int64_t{KMax}, num, den, std::int64_t{P}})
          put(i);
        put(a.Value);
        put(std::int64_t{a.Scale});
        put(static_cast<std::int64_t>(a.Error));
        std::cout << '\n';
      };
      line('G', num, engine::exp_core<1, Mag, KMax>{{wide_sint<1>{num}, wide_sint<1>{den}}}.template run<P>());
      const std::int64_t whole{rng() % 4 ? num : num / den * den}; // an integer now and then
      line('g', whole, engine::exp2_core<1, Mag, KMax>{{wide_sint<1>{whole}, wide_sint<1>{den}}}.template run<P>());
    };
    (one.template operator()<W>(), ...);
  }
}

// H: the integer path's result for exp of x onto Out.
template <class Out, class In>
void exp_results(int n)
{
  constexpr int KMax{engine::exp_out_kmax<Out, In>}, W{engine::start_bits<Out>};
  using core = engine::exp_core<engine::input_limbs<In>, engine::in_mag<In>, KMax>;
  while (n-- > 0)
  {
    const In x{In::from_raw(raw_from_offset<In>(rng() % (static_cast<std::uint64_t>(grid_of<In>.step_count()) + 1)), unsafe)};
    const auto v{engine::exact_input(x)};
    output<Out>('H');
    for (const std::int64_t i : {std::int64_t{KMax}, std::int64_t{engine::in_mag<In>},
                                 static_cast<std::int64_t>(engine::input_limbs<In>), static_cast<std::int64_t>(v.Num),
                                 static_cast<std::int64_t>(v.Den), std::int64_t{W}, std::int64_t{engine::deep_bits<core, W>}})
      put(i);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{v})));
    std::cout << '\n';
  }
}

// L: the double tier's log at the target T, as E.
template <int T>
void logs(int n)
{
  using K = fpk::log_k<T>;
  while (n-- > 0)
  {
    double x{std::ldexp(1 + unit01(), 64 - below(128))};
    if (rng() % 3 == 0) // near 1
      x = 1 + (2 * unit01() - 1) * std::ldexp(1.0, -below(52));
    if (!(x > 0))
      continue;
    double       bound;
    const double v{K::log(x, bound)};
    std::cout << 'L';
    put(std::int64_t{K::N});
    put(K::Rel);
    put(x);
    put(v);
    put(bound);
    std::cout << '\n';
  }
}

// U: log_core at precision W of x = num/den with Bits bits.
template <int Bits, int... W>
void log_cores(int n)
{
  while (n-- > 0)
  {
    const auto den{static_cast<std::int64_t>(rng() >> (2 + below(60))) + 1};
    const auto num{rng() % 3 == 0 ? den + below(5) : static_cast<std::int64_t>(rng() >> (2 + below(60))) + 1};
    const auto one = [&]<int P>()
    {
      const auto line = [&](const char* tag, const auto& a)
      {
        std::cout << tag;
        for (const std::int64_t i : {std::int64_t{Bits}, num, den, std::int64_t{P}})
          put(i);
        put(a.Value);
        put(std::int64_t{a.Scale});
        put(static_cast<std::int64_t>(a.Error));
      };
      const wide_rational<1> x{wide_sint<1>{num}, wide_sint<1>{den}};
      line("U", engine::log_core<1, Bits>{x}.template run<P>());
      line("\nu 0", engine::logb_core<1, 2, Bits>{x}.template run<P>());
      line("\nu 1", engine::logb_core<1, 10, Bits>{x}.template run<P>());
      std::cout << '\n';
    };
    (one.template operator()<W>(), ...);
  }
}

// lg_sum: lg_sum_core at precision W of x and y, fractions from -70 to 71, two in three within 1 of each other.
template <int... W>
void level_sums(int n)
{
  const auto fraction = [](std::int64_t whole)
  {
    const std::int64_t den{1 + below(1 << 20)};
    return wide_rational<1>{wide_sint<1>{whole * den + below(static_cast<int>(den))}, wide_sint<1>{den}};
  };
  while (n-- > 0)
  {
    const std::int64_t whole{below(141) - 70};
    const auto         x{fraction(whole)}, y{fraction(below(3) == 0 ? below(141) - 70 : whole)};
    const auto one = [&]<int P>()
    {
      const auto a{engine::lg_sum_core<1, 8>{x, y}.template run<P>()};
      std::cout << "lg_sum";
      put(std::int64_t{P}), put(x.Num), put(x.Den), put(y.Num), put(y.Den);
      put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    (one.template operator()<W>(), ...);
  }
}

// w: exact_log: whether num/den is a power of 2 or of 10, and which.
void exact_logs(int n)
{
  while (n-- > 0)
  {
    const bool   ten{rng() % 2 != 0};
    std::int64_t num{1}, den{1};
    for (int k = below(ten ? 17 : 55); k-- > 0;)
      (n % 2 ? num : den) *= ten ? 10 : 2;
    const int common{1 + below(50)}; // not reduced
    num *= common, den *= common;
    if (rng() % 3 == 0)
      num += below(3);
    const auto k{engine::exact_log(wide_rational<1>{wide_sint<1>{num}, wide_sint<1>{den}}, ten ? 10 : 2)};
    std::cout << 'w';
    put(std::int64_t{ten}), put(num), put(den);
    if (k)
      put(std::int64_t{*k});
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// V: the integer path's result for log of v, an input of Bits bits, onto Out.
template <class Out, int Bits, std::size_t E>
void log_result(const wide_rational<E>& v)
{
  constexpr int W{engine::start_bits<Out>};
  using core = engine::log_core<E, Bits>;
  output<Out>('V');
  put(std::int64_t{Bits});
  put(v.Num);
  put(v.Den);
  put(std::int64_t{W});
  put(std::int64_t{engine::deep_bits<core, W>});
  put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{v})));
  std::cout << '\n';
}
template <class Out, class In>
void log_results(int n)
{
  while (n-- > 0)
    log_result<Out, engine::input_bits<In>>(engine::exact_input(
      In::from_raw(raw_from_offset<In>(rng() % (static_cast<std::uint64_t>(grid_of<In>.step_count()) + 1)), unsafe)));
}
// 1 + j/2^100 for a small j: the deep step decides these.
template <class Out>
void log_results_near_one(int n)
{
  for (int j = -n; j <= n; ++j)
    if (j != 0)
      log_result<Out, 103>(wide_rational<2>{(wide_sint<2>{1} << 100) + wide_sint<2>{j}, wide_sint<2>{1} << 100});
}

// B: every constant and table entry of the double-double tier, by name and index.
void entry(const char* name, std::int64_t i, ddk::dd v)
{
  std::cout << "B " << name;
  put(i);
  put(v.Hi);
  put(v.Lo);
  std::cout << '\n';
}
void tables()
{
  using C = ddk::consts<ddk::dd>;
  constant("inv_pi_by_128", ddk::inv_pi_by_128), constant("inv_ln2_by_4096", ddk::inv_ln2_by_4096);
  constant("pi_0", C::PiBy128[0]), constant("pi_1", C::PiBy128[1]), constant("pi_2", C::PiBy128[2]);
  constant("pi_3", C::PiBy128[3]), constant("ln2_0", C::Ln2By4096[0]), constant("ln2_1", C::Ln2By4096[1]);
  constant("ln2_2", C::Ln2By4096[2]);
  entry("ln2", 0, C::Ln2);
  entry("inv", 2, C::F2), entry("inv", 6, C::F3), entry("inv", 24, C::F4), entry("inv", 120, C::F5);
  entry("inv", 3, C::I3), entry("inv", 5, C::I5), entry("inv", 7, C::I7);
  for (std::size_t j = 0; j < 64; ++j)
    entry("exp", static_cast<std::int64_t>(j), C::Exp2By64[j]), entry("exp'", static_cast<std::int64_t>(j), C::Exp2By4096[j]);
  for (std::size_t j = 0; j < C::Sin.size(); ++j)
    entry("sin", static_cast<std::int64_t>(j), C::Sin[j]);
  for (std::size_t j = 0; j < C::Log.size(); ++j)
    entry("log", static_cast<std::int64_t>(j) + 96, C::Log[j]);
  for (std::size_t i = 0; i < C::QuickAtan.size(); ++i)
  {
    const auto& e{C::QuickAtan[i]};
    entry("quick_atan", static_cast<std::int64_t>(i), ddk::dd{e.Hi, e.Lo});
    entry("quick_atan_point", static_cast<std::int64_t>(i), ddk::dd{e.C, 0});
  }
  for (std::size_t i = 0; i < C::QuickLog.size(); ++i)
  {
    const auto& e{C::QuickLog[i]};
    entry("quick_log", static_cast<std::int64_t>(i), ddk::dd{e.Hi, e.Lo});
    entry("quick_log_factor", static_cast<std::int64_t>(i), ddk::dd{e.R, 0});
  }
  for (std::size_t i = 0; i < C::QuickAsinStep.size(); ++i)
    entry("quick_asin_step", static_cast<std::int64_t>(i), ddk::dd{static_cast<double>(C::QuickAsinStep[i]), 0});
  entry("quick_log_ln2", 0, ddk::dd{C::Ln2Hi, C::Ln2Lo});
  entry("quick_exp2_ln2", 0, ddk::dd{C::Ln2.Hi, 0});
}

// A: the double-double operations on operands of any size.
double operand() { return (2 * unit01() - 1) * std::ldexp(1.0, 30 - below(60)); }
ddk::dd dd_operand()
{
  const double h{rng() % 8 ? operand() : 0.0};
  return ddk::fast_two_sum(h, h * (2 * unit01() - 1) * std::ldexp(1.0, -53 - below(20)));
}
void operations(int n)
{
  while (n-- > 0)
  {
    const ddk::dd x{dd_operand()};
    ddk::dd       y{dd_operand()};
    if (rng() % 4 == 0) // cancelling
      y = {-x.Hi, operand() * 0x1p-100 * x.Hi};
    const auto one = [&](const char* name, ddk::dd v)
    {
      std::cout << "A " << name;
      for (const double d : {x.Hi, x.Lo, y.Hi, y.Lo, v.Hi, v.Lo})
        put(d);
      std::cout << '\n';
    };
    one("two_sum", ddk::two_sum(x.Hi, y.Hi)), one("fast_two_sum", ddk::fast_two_sum(x.Hi, y.Hi));
    one("two_prod", ddk::two_prod(x.Hi, y.Hi)), one("add", ddk::add(x, y)), one("add_one", ddk::add(x, y.Hi));
    one("add_big", ddk::add_dominant(x, y)), one("add_big_one", ddk::add_dominant(x, y.Hi)), one("mul", ddk::mul(x, y));
    one("mul_one", ddk::mul(x, y.Hi)), one("sqr", ddk::sqr(x));
    if (y.Hi != 0)
      one("div", ddk::div(x, y));
  }
}

// S: sin and cos of the double-double kernels (0 lean, 1 full), with the bound's constants and the bound.
template <class Set>
void dd_trig(std::int64_t set, double abs, int n)
{
  while (n-- > 0)
  {
    double x{(2 * unit01() - 1) * std::ldexp(1.0, 20 - below(40))};
    if (rng() % 4 == 0) // next to a step of the reduction
      x = std::nearbyint(x) * (fpk::pi_double / 128);
    if (!(std::fabs(x) <= 0x1p20))
      continue;
    const ddk::dd a{ddk::fast_two_sum(x, x * (2 * unit01() - 1) * std::ldexp(1.0, -53 - below(20)))};
    const bool    cos{rng() % 2 != 0};
    double        bound;
    const ddk::dd v{cos ? Set::cos(a, bound) : Set::sin(a, bound)};
    std::cout << 'S';
    put(set);
    put(std::int64_t{cos});
    for (const double d : {a.Hi, a.Lo, v.Hi, v.Lo, abs, ddk::trig_reduce_err, bound})
      put(d);
    std::cout << '\n';
  }
}

// quick  the quick kernels of a double: sin (0), cos (1), exp (2), atan (3), log (4), exp2 (5), log2 (6), log10 (7)
// tan (8), asinh (9), acosh (10), atanh (11), asin (12) and acos (13): x, the parts, their pair, and the bound's constants.
// The code takes x as k·2^-j. quick_pow: x, e, the parts, and e·ln x rounded.
void quick_kernels(int n)
{
  while (n-- > 0)
  {
    const int  fn {below(14)};
    const bool log{fn == 4 || fn == 6 || fn == 7};
    double     x  {(2 * unit01() - 1) * std::ldexp(1.0, (fn == 3 ? 45 : fn == 2 || fn == 5 ? 9 : 20) - below(60))};
    if (rng() % 4 == 0) // next to a step of the reduction
      x = fn == 2   ? std::nearbyint(x * 5909) * (fpk::ln2_full / 4096)
        : fn == 5 ? (std::nearbyint(x * 4096) + 0.5) / 4096 * (1 + 0x1p-52 * (below(3) - 1))
        : fn == 3 ? std::ldexp(32 + below(32), below(16) - 13) * (1 + 0x1p-52 * (below(3) - 1))
        : log     ? std::ldexp(352 + below(352), below(40) - 28) * (1 + 0x1p-52 * (below(3) - 1))
                  : std::nearbyint(x) * (fpk::pi_double / 128);
    if (n % 100 == 0)
      x = log ? 1.0 : n % 200 == 0 ? 0.0 : fn == 2 ? -700 : fn == 5 ? 1000 : fn == 3 ? -0x1p45 : 0x1p20;
    if (log)
      x = x == 0 ? 1.0 : std::fabs(x);
    if (!(std::fabs(x) <= (fn == 2 ? 700 : fn == 5 ? 1000 : fn == 3 ? 0x1p45 : 0x1p20)))
      continue;
    if (fn == 9)
      x = (rng() % 2 ? 1 : -1) * std::ldexp(1 + unit01(), 60 - below(130));
    else if (fn == 10)
      x = 1 + std::ldexp(1 + unit01(), (rng() % 2 ? 60 : 4) - below(56));
    else if (fn == 11)
      x = (rng() % 2 ? 1 : -1) * (rng() % 2 ? std::ldexp(1 + unit01(), -1 - below(60)) : 1 - std::ldexp(1 + unit01(), -1 - below(50)));
    else if (fn >= 12)
      x = (rng() % 2 ? 1 : -1) * (rng() % 2 ? std::ldexp(1 + unit01(), -1 - below(60)) : 1 - std::ldexp(1 + unit01(), -1 - below(50)));
    if (fn >= 9 && n % 50 == 0)
      x = fn == 10 || n % 100 == 0 ? fn == 11 ? 0.0 : 1.0 : fn >= 12 ? -1.0 : 0.0;
    using C = ddk::consts<ddk::dd>;
    const double           scale{std::ldexp(1.0, -below(60))}, k{x / scale};
    const ddk::quick_parts v{fn == 0   ? ddk::quick_sincos<false, ddk::dd>(k, scale)
                             : fn == 1 ? ddk::quick_sincos<true, ddk::dd>(k, scale)
                             : fn == 2 ? ddk::quick_exp_value<ddk::dd>(k, scale)
                             : fn == 3 ? ddk::quick_atan_value<ddk::dd>(k, scale)
                             : fn == 4 ? ddk::quick_log_value<ddk::dd>(k, scale)
                             : fn == 5 ? ddk::quick_exp2_value<ddk::dd>(k, scale)
                             : fn == 6 ? ddk::quick_logb_value<ddk::dd>(k, scale, C::Log2e)
                             : fn == 7 ? ddk::quick_logb_value<ddk::dd>(k, scale, C::Log10e)
                             : fn == 8 ? ddk::quick_tan_value<ddk::dd>(k, scale)
                             : fn == 9 ? ddk::quick_ahyp_value<false, ddk::dd>(k, scale)
                             : fn == 10 ? ddk::quick_ahyp_value<true, ddk::dd>(k, scale)
                             : fn == 11 ? ddk::quick_atanh_value<ddk::dd>(k, scale)
                             : fn == 12 ? ddk::quick_arc_value<false, ddk::dd>(k, scale)
                                        : ddk::quick_arc_value<true, ddk::dd>(k, scale)};
    constexpr double bounds[]{ddk::quick_trig::Abs, ddk::quick_trig::Abs, ddk::quick_exp::Rel,
                              ddk::quick_atan::Abs, ddk::quick_log::Abs,  ddk::quick_exp::Rel,
                              ddk::quick_logb::Abs2, ddk::quick_logb::Abs10, ddk::quick_tan::Abs,
                              ddk::quick_ahyp::Abs, ddk::quick_ahyp::Abs,  ddk::quick_ahyp::Abs,
                              ddk::quick_asin::Abs, ddk::quick_asin::Abs};
    std::cout << "quick";
    put(std::int64_t{fn});
    for (const double d : {x, v.P, v.A, v.E, v.Rest, v.value().Hi, v.value().Lo,
                           bounds[fn],
                           fn < 2 ? ddk::quick_trig::Per : fn == 8 ? ddk::quick_tan::Per : 0.0})
      put(d);
    std::cout << '\n';
  }
}

// ga_quick  the quick pass of a multivector's exp, of N blades: N, whether there is a scalar part, a, three inputs,
// then λ² (0 for one blade), e^a's high part, and the parts of the scalar and of every blade.
template <bool HasA, std::size_t N>
void ga_quick(int n)
{
  while (n-- > 0)
  {
    const double          a{HasA ? (2 * unit01() - 1) * std::ldexp(1.0, 6 - below(30)) : 0.0};
    std::array<double, 3> all{};
    std::array<double, N> y{};
    const int             top{9 - below(40)};
    for (std::size_t j = 0; j < N; ++j)
      all[j] = y[j] = below(8) == 0 ? 0.0 : (2 * unit01() - 1) * std::ldexp(1.0, top - below(below(4) == 0 ? 60 : 4));
    const ddk::dd z{N > 1 ? gaexp::quick_squares(y) : ddk::dd{0, 0}};
    if (N > 1 && z.Hi == 0)
      continue;
    const auto    v{gaexp::quick_values_of<HasA, N, ddk::dd>(a, y, z)};
    const ddk::dd w{v.Sin.value()};
    const auto    parts = [](const ddk::quick_parts& p) { put(p.P), put(p.A), put(p.E), put(p.Rest); };
    std::cout << "ga_quick";
    put(static_cast<std::int64_t>(N)), put(std::int64_t{HasA}), put(a);
    for (const double d : all)
      put(d);
    put(z.Hi), put(z.Lo), put(v.E.Hi), parts(v.Cos);
    for (std::size_t j = 0; j < N; ++j)
      parts(N == 1 ? v.Sin : gaexp::quick_blade(y[j], v.IL, w));
    std::cout << '\n';
  }
}
// ga_fp  shared_values, exp's double tier for a multivector, to T bits: the sizes and the errors stated for them,
// whether there is a scalar part, a and its input error, whether z comes from the indices, z; the parts; the ten values.
template <int T, bool HasA, bool Exact, bool ZExact, auto Sq>
void ga_fp(int n)
{
  constexpr std::size_t N  {Sq.size()};
  constexpr bool        Neg{std::ranges::count(Sq, -1) > 0};
  constexpr bool        Pos{std::ranges::count(Sq, 1) > 0};
  using tk = fpk::trig_k<T>;
  using ek = fpk::exp_k<T>;
  while (n-- > 0)
  {
    const auto            r{[] { return Exact || below(4) == 0 ? 0.0 : 0x1p-50; }};
    const double          a{HasA ? (2 * unit01() - 1) * std::ldexp(700.0, -below(below(2) == 0 ? 3 : 30)) : 0.0};
    const double          ra{HasA ? r() : 0.0};
    std::array<double, N> y{}, ry{};
    const int             top{below(3) == 0 ? 0 : Pos ? 8 : 18};
    double                z{0};
    for (std::size_t j = 0; j < N; ++j)
    {
      y[j] = (2 * unit01() - 1) * std::ldexp(1.0, top - below(below(4) == 0 ? 40 : 4));
      if (ZExact)
        y[j] = std::nearbyint(y[j] * 0x1p5) * 0x1p-5;
      if (below(8) == 0)
        y[j] = 0;
      ry[j]  = r();
      z     -= Sq[j] * y[j] * y[j]; // exact for ZExact
    }
    const auto v{gaexp::shared_values<T, HasA, Exact, Neg, Pos, N, Sq, ZExact>(a, ra, y, ry, z)};
    std::cout << "ga_fp";
    put(std::int64_t{ek::N}), put(std::int64_t{tk::NS}), put(std::int64_t{tk::NC});
    put(std::int64_t{gaexp::s_terms<T>}), put(std::int64_t{gaexp::c_terms<T>});
    put(ek::Rel), put(tk::Rel), put(tk::AbsX), put(gaexp::c_small_err<T>), put(gaexp::s_small_err<T>);
    put(std::int64_t{HasA}), put(a), put(ra), put(std::int64_t{ZExact}), put(z), put(static_cast<std::int64_t>(N));
    for (std::size_t j = 0; j < N; ++j)
      put(std::int64_t{Sq[j]}), put(y[j]), put(ry[j]);
    for (const double d : {v.E, v.bE, v.C, v.bC, v.S, v.bS, v.SY, v.bSY, v.Cmax, v.Smax})
      put(d);
    std::cout << '\n';
  }
}

// ga_bounds  what the code takes for the bounds, for λ ≤ Lam.
template <bool HasA, std::size_t N, double Lam>
void ga_bounds()
{
  using B = gaexp::quick_bounds<HasA, N, Lam>;
  std::cout << "ga_bounds";
  put(static_cast<std::int64_t>(N)), put(std::int64_t{HasA}), put(Lam), put(B::Scalar), put(B::Blade);
  std::cout << '\n';
}

// ga_pass  fp_pass, the parts that exp's double tier decides: the output, then as ga_fp the sizes and the inputs; for
// each part of the output the index of its blade (-1: the scalar part), its sign, and its index or -.
template <class Domain, class CoDomain, class Out>
void ga_pass(int n, auto make)
{
  using F  = gaexp::facts<Domain, CoDomain>;
  using TF = gaexp::tier_facts<F>;
  constexpr int T{std::min(std::max(gaexp::part_fp_bits<Out> + 10, 24), fpk::full_bits)};
  using tk = fpk::trig_k<T>;
  using ek = fpk::exp_k<T>;
  static_assert(TF::fp_ok && gaexp::part_fp<Out>);
  while (n-- > 0)
  {
    const Domain     x(make());
    const auto&      px{gaexp::parts_view(x)};
    gaexp::state<F>  st{};
    gaexp::fp_pass<F>(px, st);
    output<Out>("ga_pass");
    put(std::int64_t{ek::N}), put(std::int64_t{tk::NS}), put(std::int64_t{tk::NC});
    put(std::int64_t{gaexp::s_terms<T>}), put(std::int64_t{gaexp::c_terms<T>});
    put(ek::Rel), put(tk::Rel), put(tk::AbsX), put(gaexp::c_small_err<T>), put(gaexp::s_small_err<T>);
    put(std::int64_t{F::has_scalar});
    if constexpr (F::has_scalar)
      put(engine::input_double(gaexp::anum<F>(px))),
        put(engine::input_rel<std::remove_cvref_t<decltype(gaexp::anum<F>(px))>>);
    else
      put(0.0), put(0.0);
    put(std::int64_t{TF::int_z}), put(gaexp::exact_z<F>(px)), put(static_cast<std::int64_t>(F::N));
    gaexp::for_index<F::N>(
      [&]<std::size_t J>()
      {
        put(std::int64_t{F::sq[J]});
        put(F::dsign[J] * engine::input_double(gaexp::ynum<F, J>(px)));
        put(engine::input_rel<std::remove_cvref_t<decltype(gaexp::ynum<F, J>(px))>>);
      });
    put(static_cast<std::int64_t>(F::NC));
    gaexp::for_index<F::NC>(
      [&]<std::size_t P>()
      {
        const bool scalar{F::src[P].Kind == gaexp::part_source::scalar};
        put(scalar ? std::int64_t{-1} : static_cast<std::int64_t>(F::src[P].Blade)), put(std::int64_t{F::osign[P]});
        put(st.Done[P], std::get<P>(st.Out));
      });
    std::cout << '\n';
  }
}
// ga_pair  shared_dd_values, exp's pair tier for a multivector: the set and its constants, whether there is a scalar
// part, its pair and input error, whether the inputs are doubles, whether z comes from the indices, z; the parts;
// whether the tier takes the call, and its values.
template <class Set, bool HasA, bool Exact, bool ZExact, auto Sq>
void ga_pair(int n)
{
  constexpr std::size_t N   {Sq.size()};
  constexpr bool        Neg {std::ranges::count(Sq, -1) > 0};
  constexpr bool        Pos {std::ranges::count(Sq, 1) > 0};
  constexpr bool        Full{std::same_as<Set, ddk::full>};
  const auto pair = [](double hi)
  {
    return Exact ? ddk::dd{hi, 0} : fpk::fast_two_sum(hi, hi * std::ldexp(2 * unit01() - 1, -53));
  };
  while (n-- > 0)
  {
    const auto             r{[] { return Exact || below(4) == 0 ? 0.0 : 0x1p-100; }};
    const ddk::dd          a{HasA ? pair((2 * unit01() - 1) * std::ldexp(700.0, -below(below(2) == 0 ? 3 : 30)))
                           : ddk::dd{0, 0}};
    const double           ra{HasA ? r() : 0.0};
    std::array<ddk::dd, N> y{};
    std::array<double, N>  ry{};
    const int              top{below(3) == 0 ? 0 : Pos ? 8 : 18};
    double                 z{0};
    for (std::size_t j = 0; j < N; ++j)
    {
      double t{(2 * unit01() - 1) * std::ldexp(1.0, top - below(below(4) == 0 ? 40 : 4))};
      if (ZExact)
        t = std::nearbyint(t * 0x1p5) * 0x1p-5;
      y[j]   = below(8) == 0 ? ddk::dd{0, 0} : pair(t);
      ry[j]  = r();
      z     -= Sq[j] * y[j].Hi * y[j].Hi; // exact for ZExact
    }
    if constexpr (Neg && Pos && !ZExact)
      if (below(2) == 0) // two squares that nearly cancel: z is not far above its bound
      {
        const auto    m {std::ranges::find(Sq, -1) - Sq.begin()}, p{std::ranges::find(Sq, 1) - Sq.begin()};
        const ddk::dd ym{y[m]};
        y    = {};
        y[m] = ym;
        y[p] = Exact ? ddk::dd{ym.Hi * (1 + 0x1p-50), 0}
                     : fpk::fast_two_sum(ym.Hi, ym.Lo + ym.Hi * std::ldexp(1.0, -60 - below(45)));
      }
    const auto v{gaexp::shared_dd_values<Set, HasA, Exact, Neg, Pos, N, Sq, ZExact>(a, ra, y, ry, z)};
    std::cout << "ga_pair";
    put(std::int64_t{Full});
    put(Full ? ddk::full_exp::Rel : ddk::lean_exp::Rel), put(Full ? ddk::full_exp::RelX : 0.0);
    put(Full ? ddk::full_trig::Abs : ddk::lean_trig::Abs), put(ddk::trig_reduce_err);
    put(std::int64_t{HasA}), put(a.Hi), put(a.Lo), put(ra), put(std::int64_t{Exact}), put(std::int64_t{ZExact}), put(z);
    put(static_cast<std::int64_t>(N));
    for (std::size_t j = 0; j < N; ++j)
      put(std::int64_t{Sq[j]}), put(y[j].Hi), put(y[j].Lo), put(ry[j]);
    put(std::int64_t{v.Ok});
    for (const double d : {v.E.Hi, v.E.Lo, v.C.Hi, v.C.Lo, v.W.Hi, v.W.Lo, v.IL.Hi, v.IL.Lo,
                           v.bE, v.bC, v.bW, v.rL, v.Cmax, v.Wmax})
      put(d);
    std::cout << '\n';
  }
}
template <class Set>
void ga_pairs(int n)
{
  using one = std::array<signed char, 1>;
  using two = std::array<signed char, 2>;
  ga_pair<Set, true, false, false, one{-1}>(n), ga_pair<Set, false, true, false, one{-1}>(n);
  ga_pair<Set, true, false, false, one{1}>(n), ga_pair<Set, false, true, false, one{1}>(n);
  ga_pair<Set, true, false, false, one{0}>(n);
  ga_pair<Set, true, false, false, two{-1, -1}>(n), ga_pair<Set, true, true, true, two{-1, -1}>(n);
  ga_pair<Set, true, false, false, two{1, 1}>(n);
  ga_pair<Set, false, false, false, std::array<signed char, 4>{-1, 1, 0, -1}>(n);
  ga_pair<Set, true, true, false, std::array<signed char, 3>{1, 0, -1}>(n);
}

// ga_pair_pass  dd_pass, the parts that exp's pair tier decides with a set of kernels: the output and the decision's
// constants, then the set and the inputs as ga_pair has them, then the parts of the output as ga_pass has them.
template <class Set, class Domain, class CoDomain, class Out>
void ga_pair_pass(int n, auto make)
{
  using F  = gaexp::facts<Domain, CoDomain>;
  using TF = gaexp::tier_facts<F>;
  constexpr bool Full{std::same_as<Set, ddk::full>};
  if constexpr (Full ? TF::full_ok : TF::lean_ok)
    while (n-- > 0)
    {
      const Domain    x(make());
      const auto&     px{gaexp::parts_view(x)};
      gaexp::state<F> st{};
      gaexp::dd_pass<F, Set>(px, st);
      output<Out>("ga_pair_pass");
      using I = wide_sint<4>;
      constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
      constexpr double lo{static_cast<double>(static_cast<I>(slot_base<Out>)) - slack};
      constexpr double hi{static_cast<double>(static_cast<I>(slot_base<Out> + grid_of<Out>.step_count())) + slack};
      constexpr double most{std::max(-lo, hi)};
      put(lo), put(hi), put((engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52);
      put(std::int64_t{Full});
      put(Full ? ddk::full_exp::Rel : ddk::lean_exp::Rel), put(Full ? ddk::full_exp::RelX : 0.0);
      put(Full ? ddk::full_trig::Abs : ddk::lean_trig::Abs), put(ddk::trig_reduce_err);
      const auto pair = [](const auto& v, int sign)
      {
        const ddk::dd d{engine::dd_read(v)};
        put(sign * d.Hi), put(sign * d.Lo), put(engine::dd_input_rel<std::remove_cvref_t<decltype(v)>>);
      };
      put(std::int64_t{F::has_scalar});
      if constexpr (F::has_scalar)
        pair(gaexp::anum<F>(px), 1);
      else
        put(0.0), put(0.0), put(0.0);
      put(std::int64_t{TF::exact_in}), put(std::int64_t{TF::int_z}), put(gaexp::exact_z<F>(px));
      put(static_cast<std::int64_t>(F::N));
      gaexp::for_index<F::N>(
        [&]<std::size_t J>()
        {
          put(std::int64_t{F::sq[J]});
          pair(gaexp::ynum<F, J>(px), F::dsign[J]);
        });
      put(static_cast<std::int64_t>(F::NC));
      gaexp::for_index<F::NC>(
        [&]<std::size_t P>()
        {
          const bool scalar{F::src[P].Kind == gaexp::part_source::scalar};
          put(scalar ? std::int64_t{-1} : static_cast<std::int64_t>(F::src[P].Blade)), put(std::int64_t{F::osign[P]});
          if (st.Done[P])
            put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(std::get<P>(st.Out))));
          else
            std::cout << " -";
        });
      std::cout << '\n';
    }
}

using namespace q::units::proof_units;
template <class I>
I ga_random()
{
  const auto steps{static_cast<std::uint64_t>(grid_of<I>.step_count()) + 1};
  return I::from_raw(raw_of_slot<I>(static_cast<std::int64_t>(rng() % steps)), unsafe);
}
// Inputs A (the scalar part) and I, outputs O: complex numbers, e₁'s hyperbolic ones, bivectors, and mixed squares.
template <class A, class I, class O>
void ga_kinds(auto pass)
{
  using oi = id<quantity_key<ga_i, O>>;
  pass.template operator()<multivector<A, id<quantity_key<ga_i, I>>>, multivector<O, oi>>(
    [] { return ga_random<A>() + ga_random<I>() * ga_i; });
  pass.template operator()<multivector<A, id<quantity_key<ga_e1, I>>>, multivector<O, id<quantity_key<ga_e1, O>>>>(
    [] { return ga_random<A>() + ga_random<I>() * ga_e1; });
  pass.template operator()<multivector<id<quantity_key<ga_i, I>>, id<quantity_key<ga_j, I>>, id<quantity_key<ga_k, I>>>,
                           multivector<O, oi, id<quantity_key<ga_j, O>>, id<quantity_key<ga_k, O>>>>(
    [] { return ga_random<I>() * ga_i + ga_random<I>() * ga_j + ga_random<I>() * ga_k; });
  pass.template operator()<multivector<A, id<quantity_key<ga_e1, I>>, id<quantity_key<ga_i, I>>>,
                           multivector<O, id<quantity_key<ga_e1, O>>, oi>>(
    [] { return ga_random<A>() + ga_random<I>() * ga_e1 + ga_random<I>() * ga_i; });
}
template <class A, class I, class O>
void ga_passes(int n)
{
  ga_kinds<A, I, O>([n]<class Domain, class CoDomain>(auto make) { ga_pass<Domain, CoDomain, O>(n, make); });
}
template <class A, class I, class O>
void ga_pair_passes(int lean, int full)
{
  ga_kinds<A, I, O>(
    [lean, full]<class Domain, class CoDomain>(auto make)
    {
      ga_pair_pass<ddk::lean, Domain, CoDomain, O>(lean, make);
      ga_pair_pass<ddk::full, Domain, CoDomain, O>(full, make);
    });
}

// ga_log  the quick passes of a multivector's log and sqrt, of N blades: N, s, three inputs, q and z as pairs, whether
// log takes the values; the parts of log's scalar and of every blade; then w, 1/2w, λ/2w, and of every blade y/2w and
// y·w/λ.
template <std::size_t N>
void ga_logs(int n)
{
  while (n-- > 0)
  {
    const int                 top{20 - below(60)};
    const double              s  {(2 * unit01() - 1) * std::ldexp(1.0, top - below(below(4) == 0 ? 60 : 4))};
    std::array<double, 3>     in {};
    std::array<double, N>     y  {};
    std::array<double, N + 1> all{};
    for (std::size_t j = 0; j < N; ++j)
      all[j] = in[j] = y[j] =
        below(8) == 0 ? 0.0 : (2 * unit01() - 1) * std::ldexp(1.0, top - below(below(4) == 0 ? 60 : 4));
    all[N] = s;
    const ddk::dd q{gaexp::quick_squares(all)}, z{N > 1 ? gaexp::quick_squares(y) : ddk::dd{0, 0}};
    if (s == 0 || (N > 1 && z.Hi == 0))
      continue;
    const auto    v{gaexp::quick_logs_of<N, ddk::dd>(s, y, z, q)};
    const auto    r{gaexp::quick_roots_of(s, q)};
    const ddk::dd w{v.Th.value()};
    const auto    parts = [](const ddk::quick_parts& p) { put(p.P), put(p.A), put(p.E), put(p.Rest); };
    const auto    pair  = [](ddk::dd p) { put(p.Hi), put(p.Lo); };
    std::cout << "ga_log";
    put(static_cast<std::int64_t>(N)), put(s);
    for (const double d : in)
      put(d);
    pair(q), pair(z), put(std::int64_t{v.Ok}), parts(v.V);
    for (std::size_t j = 0; j < N; ++j)
      parts(N == 1 ? v.Th : gaexp::quick_blade(y[j], v.IL, w));
    pair(r.W), pair(r.IW2);
    const auto    root  {N > 1 ? gaexp::sqrt_inv(z) : gaexp::root_and_inverse{{1, 0}, {1, 0}}};
    const ddk::dd scalar{ddk::mul(root.L, r.IW2)}, factor{ddk::mul(root.IL, r.W)};
    pair(scalar);
    for (std::size_t j = 0; j < N; ++j)
      pair(gaexp::quick_ratio(y[j], r.IW2)), pair(gaexp::quick_ratio(y[j], factor));
    std::cout << '\n';
  }
}

void quick_powers(int n)
{
  while (n-- > 0)
  {
    const double x{rng() % 2 ? std::ldexp(1 + unit01(), 63 - below(127)) : 1 + (2 * unit01() - 1) * std::ldexp(1.0, -1 - below(40))};
    const double most{std::min(0x1p33, 690 / std::fabs(std::log(x)))};
    const double e{(2 * unit01() - 1) * most * std::ldexp(1.0, -below(3))};
    if (!(std::fabs(e) <= 0x1p33))
      continue;
    const auto v{ddk::quick_pow_value<ddk::dd>(x, e)};
    std::cout << "quick_pow";
    for (const double d : {x, e, v.V.P, v.V.A, v.V.E, v.V.Rest, v.Y})
      put(d);
    std::cout << '\n';
  }
}

// exact_cbrt, exact_hypot, exact_pow  double_cbrt, double_hypot and double_pow: the inputs (for the first, the float root
// too), and the exact result where there is one.
void exact_doubles(int n)
{
  const auto exact = [](double v)
  {
    if (v == v)
      put(v);
    else
      std::cout << " -";
    std::cout << '\n';
  };
  while (n-- > 0)
  {
    const auto   whole = [](int bits) { return static_cast<double>((rng() >> (64 - bits)) + 1); };
    const double r{(rng() % 2 ? 1 : -1) * whole(1 + below(21)) * std::ldexp(1.0, 40 - below(80))}, off{rng() % 3 ? 1 : 1 + 0x1p-52};
    const double x{n % 50 == 0 ? 0.0 : r * r * r * off};
    std::cout << "exact_cbrt";
    put(x), put(static_cast<double>(__builtin_cbrtf(static_cast<float>(x))));
    exact(engine::double_cbrt(x));

    const double m{whole(9)}, k{whole(9)}, f{whole(5) * std::ldexp(1.0, 20 - below(40))};
    const double a{n % 50 == 0 ? 0.0 : std::fabs(m * m - k * k) * f}, b{2 * m * k * f * off};
    std::cout << "exact_hypot";
    put(a), put(b);
    exact(engine::double_hypot(a, b));

    const int    q{below(4)}, power{below(24) - 11};
    double       base{whole(1 + below(6)) * std::ldexp(1.0, -below(6))};
    for (int i = 0; i < q; ++i)
      base *= base;
    std::cout << "exact_pow";
    put(base * off), put(std::ldexp(static_cast<double>(power), -q));
    exact(engine::double_pow(base * off, std::ldexp(static_cast<double>(power), -q)));
  }
}

// P: exp of the double-double kernels, as S.
template <class Set>
void dd_exp(std::int64_t set, double rel, double red, int n)
{
  while (n-- > 0)
  {
    double x{(2 * unit01() - 1) * std::ldexp(700.0, -below(30))};
    if (rng() % 4 == 0) // next to a step of the reduction
      x = std::nearbyint(x * 5909) * (fpk::ln2_full / 4096);
    if (!(std::fabs(x) <= 700))
      continue;
    const ddk::dd a{ddk::fast_two_sum(x, x * (2 * unit01() - 1) * std::ldexp(1.0, -53 - below(20)))};
    double        bound;
    const ddk::dd v{Set::exp(a, bound)};
    std::cout << 'P';
    put(set);
    for (const double d : {a.Hi, a.Lo, v.Hi, v.Lo, rel, red, bound})
      put(d);
    std::cout << '\n';
  }
}

// d: sinh (0), cosh (1) and tanh (2) of the double-double kernels, as S.
template <class Set>
void dd_hyp(std::int64_t set, double rel, double red, int n)
{
  while (n-- > 0)
  {
    const double  x{(2 * unit01() - 1) * std::ldexp(700.0, -below(80))}; // also where e^x is 1 with a tiny low part
    const ddk::dd a{ddk::fast_two_sum(x, x * (2 * unit01() - 1) * std::ldexp(1.0, -53 - below(20)))};
    const auto    line = [&](std::int64_t fn, ddk::dd v, double bound)
    {
      std::cout << 'd';
      put(set), put(fn);
      for (const double d : {a.Hi, a.Lo, v.Hi, v.Lo, rel, red, bound})
        put(d);
      std::cout << '\n';
    };
    double        bound;
    const ddk::dd s{Set::sinh(a, bound)};
    line(0, s, bound);
    const ddk::dd c{Set::cosh(a, bound)};
    line(1, c, bound);
    if (std::fabs(x) <= 300)
    {
      const ddk::dd t{Set::tanh(a, bound)};
      line(2, t, bound);
    }
  }
}

// Q: log of the double-double kernels, as S.
template <class Set>
void dd_log(std::int64_t set, double abs, double per, int n)
{
  while (n-- > 0)
  {
    double x{std::ldexp(1 + unit01(), 64 - below(128))};
    if (rng() % 3 == 0) // near 1
      x = 1 + (2 * unit01() - 1) * std::ldexp(1.0, -1 - below(52));
    if (rng() % 4 == 0) // on a point of the table
      x = std::ldexp(static_cast<double>(96 + below(97)), -7 - below(3));
    const ddk::dd a{ddk::fast_two_sum(x, x * (2 * unit01() - 1) * std::ldexp(1.0, -53 - below(20)))};
    double        bound;
    const ddk::dd v{Set::log(a, bound)};
    std::cout << 'Q';
    put(set);
    for (const double d : {a.Hi, a.Lo, v.Hi, v.Lo, abs, per, bound})
      put(d);
    std::cout << '\n';
  }
}

// How dd_read reads a num: 0 a double, 1 the fraction p/q, 2 index j on the notch p/q; with index_bits.
template <class In>
void reading(const In& x)
{
  using I = wide_sint<4>;
  if constexpr (!engine::fp_exact_input<In> && rational_storage<In>)
  {
    const rational r{x.raw()};
    const I        n{static_cast<I>(wide_uint<1>{r.Num})};
    put(std::int64_t{1}), put(std::int64_t{0}), put(r.Den < 0 ? -n : n), put(static_cast<I>(wide_uint<1>{abs_den(r.Den)}));
    put(std::int64_t{0});
  }
  else
  {
    put(std::int64_t{engine::fp_exact_input<In> ? 0 : 2}), put(std::int64_t{engine::index_bits<In>});
    put(static_cast<I>(grid_numerator(notch_of<In>))), put(static_cast<I>(grid_denominator(notch_of<In>)));
    put(static_cast<I>(value_index<wide_sint<2>>(x)));
  }
}
// A random num, half of the time with few bits below its index's highest.
template <class In>
In random_num()
{
  if constexpr (rational_storage<In>)
  {
    const auto   den{static_cast<std::int64_t>(1 + rng() % static_cast<std::uint64_t>(grid_numerator(grid_of<In>.MaxDenominator)))};
    const double lo{static_cast<double>(lower_of<In>)}, hi{static_cast<double>(upper_of<In>)};
    const double v{std::nearbyint((lo + (hi - lo) * unit01()) * static_cast<double>(den))};
    return In::from_raw(rational{static_cast<std::int64_t>(v), den}, unsafe);
  }
  else
  {
    using J = wide_uint<2>;
    const J count{static_cast<J>(grid_of<In>.step_count())};
    J       i{};
    i.Word[0] = rng(), i.Word[1] = rng();
    i = i % (count + J{1});
    if constexpr (wide_valued<In>)
      return In::from_raw(raw_of_slot<In>(static_cast<wide_sint<2>>(i)), unsafe);
    else
      return In::from_raw(raw_from_offset<In>(static_cast<std::uint64_t>(i.Word[0])), unsafe);
  }
}

// Y: dd_read.
template <class In>
void dd_inputs(int n)
{
  static_assert(engine::dd_input<In>);
  while (n-- > 0)
  {
    const In      x{random_num<In>()};
    const ddk::dd v{engine::dd_read(x)};
    std::cout << 'Y';
    reading(x);
    put(v.Hi);
    put(v.Lo);
    std::cout << '\n';
  }
}

// quick_try  dd_attempt of sin (Fn 0), cos (1), exp (2), atan (3), log (4), exp2 (5), log2 (6),
// log10 (7), tan (8), asinh (9), acosh (10), atanh (11), asin (12) or acos (13) onto Out where the quick kernel goes first: whether
// the range check is skipped, dd_decide's constants for the full kernel and for it, its bound's constant and the full
// kernel's two, the input, the start precision, exp's KMax, whether dd_decide_parts goes first and its limit (for exp
// the constant of it), and the index.
template <int Fn, class K, class Out, class In>
void quick_attempts(int n)
{
  using J = std::conditional_t<engine::dd_index64<Out>, std::int64_t, wide_sint<2>>;
  using Q = engine::quick_kernel<K>;
  namespace results = q::math::detail::entry::results;
  constexpr bool inside = []
  {
    if constexpr (Fn == 0)
      return results::inside_v<results::sin, Out, K, In>;
    else if constexpr (Fn == 1)
      return results::inside_v<results::cos, Out, K, In>;
    else if constexpr (Fn == 2)
      return results::inside_v<results::exp, Out, K, In>;
    else if constexpr (Fn == 3)
      return results::inside_v<results::atan, Out, K, In>;
    else if constexpr (Fn == 4)
      return results::inside_v<results::log, Out, K, In>;
    else if constexpr (Fn == 5)
      return results::inside_v<results::exp2, Out, K, In>;
    else if constexpr (Fn == 6)
      return results::inside_v<results::log2, Out, K, In>;
    else if constexpr (Fn == 7)
      return results::inside_v<results::log10, Out, K, In>;
    else if constexpr (Fn == 9)
      return results::inside_v<results::asinh, Out, K, In>;
    else if constexpr (Fn == 10)
      return results::inside_v<results::acosh, Out, K, In>;
    else if constexpr (Fn == 11)
      return results::inside_v<results::atanh, Out, K, In>;
    else if constexpr (Fn == 12)
      return results::inside_v<results::asin, Out, K, In>;
    else if constexpr (Fn == 13)
      return results::inside_v<results::acos, Out, K, In>;
    else
      return false;
  }();
  constexpr double s{engine::notch_q<Out> / engine::notch_p<Out>};
  const double     limit{Fn == 2 || Fn == 5 ? (1.5 * ddk::quick_exp::Rel) * s : Q::template limit<engine::in_max<In>>(1, s)};
  constexpr J      first{static_cast<J>(slot_base<Out>)}, last{static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
  constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
  constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack}, most{std::max(-lo, hi)};
  constexpr double part{engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100};
  constexpr double margin{part + (most * 0x1p-53 + 2) * 0x1p-52}, quick{engine::dyadic_notch<Out> ? 2 * 0x1p-52 : margin};
  constexpr bool   trig{Fn < 2 || Fn == 8}, exps{Fn == 2 || Fn == 5};
  constexpr double full[2]{trig      ? ddk::full_trig::Abs
                           : exps    ? ddk::full_exp::Rel
                           : Fn == 3 ? ddk::kernels<ddk::full>::atan_err()
                           : Fn >= 12 ? ddk::kernels<ddk::full>::asin_err()
                                      : ddk::full_log::Abs,
                           trig      ? ddk::trig_reduce_err
                           : exps    ? ddk::full_exp::RelX
                           : Fn == 3 || Fn >= 12 ? 0.0
                                                 : ddk::full_log::Per};
  while (n-- > 0)
  {
    const In   in{random_num<In>()};
    Out        r{};
    bool       decided;
    if constexpr (Fn == 8)
      decided = engine::dd_attempt_tan<Out>(in, r);
    else
      decided = engine::dd_attempt<Out, K, inside>(in, r);
    output<Out>("quick_try");
    put(std::int64_t{Fn}), put(std::int64_t{inside});
    for (const double d : {lo, hi, margin, quick, Q::template Most<engine::in_max<In>>, full[0], full[1], engine::input_double(in)})
      put(d);
    put(std::int64_t{engine::start_bits<Out>});
    if constexpr (exps)
      put(std::int64_t{engine::exp_out_kmax<Out, In>});
    else if constexpr (Fn == 8)
      put(std::int64_t{engine::out_kmax<Out>});
    else
      put(std::int64_t{0});
    put(std::int64_t{engine::decides_parts<Out>}), put(limit);
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// Z: dd_attempt of sin, cos, exp, log, exp2, log2, log10, sinh, cosh and tanh (0 to 9) onto Out, with the constants of
// dd_decide, both kernels' constants and bounds, and the start precision.
template <int Fn, class K, class Out, class In>
void dd_attempts(int n)
{
  static_assert(engine::dd_output<Out> && engine::dd_input<In>);
  if constexpr (engine::quick_first<Out, K, In>)
    return quick_attempts<(Fn >= 3 && Fn <= 6 ? Fn + 1 : Fn), K, Out, In>(n);
  using J = std::conditional_t<engine::dd_index64<Out>, std::int64_t, wide_sint<2>>;
  constexpr J      first{static_cast<J>(slot_base<Out>)}, last{static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
  constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
  constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack}, most{std::max(-lo, hi)};
  constexpr double margin{(engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52};
  constexpr double consts[10][4]{
    {ddk::lean_trig::Abs, ddk::trig_reduce_err, ddk::full_trig::Abs, ddk::trig_reduce_err},
    {ddk::lean_trig::Abs, ddk::trig_reduce_err, ddk::full_trig::Abs, ddk::trig_reduce_err},
    {ddk::lean_exp::Rel, 0, ddk::full_exp::Rel, ddk::full_exp::RelX},
    {ddk::lean_log::Abs, ddk::lean_log::Per, ddk::full_log::Abs, ddk::full_log::Per},
    {ddk::lean_exp::Rel, 0, ddk::full_exp::Rel, ddk::full_exp::RelX},
    {ddk::lean_log::Abs, ddk::lean_log::Per, ddk::full_log::Abs, ddk::full_log::Per},
    {ddk::lean_log::Abs, ddk::lean_log::Per, ddk::full_log::Abs, ddk::full_log::Per},
    {ddk::lean_exp::Rel, 0, ddk::full_exp::Rel, ddk::full_exp::RelX},
    {ddk::lean_exp::Rel, 0, ddk::full_exp::Rel, ddk::full_exp::RelX},
    {ddk::lean_exp::Rel, 0, ddk::full_exp::Rel, ddk::full_exp::RelX}};
  while (n-- > 0)
  {
    const In      in{random_num<In>()};
    const ddk::dd x{engine::dd_read(in)};
    if ((Fn == 3 || Fn == 5 || Fn == 6) && !(x.Hi > 0))
      continue;
    const auto bound_of = [&]<class Set>()
    {
      double        bound;
      const ddk::dd v{K::template dd_value<Set>(x, bound)};
      if constexpr (engine::dd_input_rel<In> != 0)
        bound += engine::dd_input_rel<In> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt<Out, K, engine::most_in_range<Out, K>>(in, r)};
    output<Out>('Z');
    for (const std::int64_t i : {std::int64_t{Fn}, std::int64_t{engine::most_in_range<Out, K>},
                                 std::int64_t{engine::lean_first<Out, K>}})
      put(i);
    for (const double d : {lo, hi, margin, consts[Fn][0], consts[Fn][1], consts[Fn][2], consts[Fn][3]})
      put(d);
    reading(in);
    put(bound_of.template operator()<ddk::lean>());
    put(bound_of.template operator()<ddk::full>());
    put(std::int64_t{engine::start_bits<Out>});
    if constexpr (Fn == 2 || Fn == 4 || Fn == 7 || Fn == 8)
      put(std::int64_t{engine::exp_out_kmax<Out, In>});
    else
      put(std::int64_t{0});
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
template <int Fn, class K, class Out>
void dd_attempts(int n)
{
  dd_attempts<Fn, K, Out, id<"[1..4] 1/1024">>(n), dd_attempts<Fn, K, Out, id<"[1/1000..20] 1/1000">>(n);
  dd_attempts<Fn, K, Out, id<"[1..9] 1/1000000000000000001">>(n);
  dd_attempts<Fn, K, Out, id<"[1/8..3] 1/1208925819614629174706176">>(n);
  dd_attempts<Fn, K, Out, id<"[1/8..5] 1/1000000000000000000000000">>(n), dd_attempts<Fn, K, Out, id<"[1/8..17] <1000>">>(n);
}

template <int Fn, class K, class Out>
void dd_attempts_signed(int n)
{
  dd_attempts<Fn, K, Out, id<"[-4..4] 1/1024">>(n), dd_attempts<Fn, K, Out, id<"[-12..5] 1/1000">>(n);
  dd_attempts<Fn, K, Out, id<"[-1/1000000..1/1000000] 1/1000000000000000000">>(n);
  dd_attempts<Fn, K, Out, id<"[-3..3] 1/1208925819614629174706176">>(n), dd_attempts<Fn, K, Out, id<"[-4..4] <1000>">>(n);
}

// tan. A line's first word says what it holds:
// tan_double   trig_k::tan at the target T: its sizes and constants, the argument, whether it answers, value and bound.
template <int T>
void tans(int n)
{
  using K = fpk::trig_k<T>;
  while (n-- > 0)
  {
    double x{(2 * unit01() - 1) * std::ldexp(1.0, 20 - below(40))};
    if (rng() % 3 == 0) // next to a multiple of π/4, half of them poles or zeros
      x = std::nearbyint(x) * (fpk::pi_half / 2) * (1 + std::ldexp(static_cast<double>(below(9)) - 4, -52));
    if (!(std::fabs(x) <= 0x1p20))
      continue;
    double     t{0}, bound{0};
    const bool ok{K::tan(x, t, bound)};
    std::cout << "tan_double";
    put(std::int64_t{K::NS}), put(std::int64_t{K::NC}), put(K::TanRel), put(K::AbsX), put(x);
    put(std::int64_t{ok}), put(t), put(bound);
    std::cout << '\n';
  }
}

// x = num/den, a quarter of them next to a multiple of π/2, where tan has its zeros and poles.
inline wide_rational<1> tan_input(int mag)
{
  const auto den{static_cast<std::int64_t>(rng() >> (1 + below(62))) + 1};
  double     x{(2 * unit01() - 1) * std::ldexp(1.0, mag - below(12))};
  if (rng() % 4 == 0)
    x = std::nearbyint(x) * fpk::pi_half;
  const auto num{static_cast<std::int64_t>(std::fmax(-0x1p62, std::fmin(0x1p62, x * static_cast<double>(den))))};
  return {wide_sint<1>{num}, wide_sint<1>{den}};
}
// tan_core     trig_core::run<W> for tan, |x| < 2^Mag.
template <int Mag, int KMax, int... W>
void tan_cores(int n)
{
  while (n-- > 0)
  {
    const auto v{tan_input(Mag)};
    const auto one = [&]<int P>()
    {
      const auto a{engine::trig_core<1, Mag, engine::trig::tan, KMax>{v}.template run<P>()};
      std::cout << "tan_core";
      put(std::int64_t{Mag}), put(std::int64_t{KMax}), put(v.Num), put(v.Den), put(std::int64_t{P});
      put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<wide_sint<2>>(wide_uint<1>{a.Error}));
      std::cout << '\n';
    };
    (one.template operator()<W>(), ...);
  }
}

// tan_quotient on its edges: cos about as small as its error, and sin/cos about 2^KMax.
template <int S, int KMax>
void tan_edges(int n)
{
  using I = wide_sint<4>;
  while (n-- > 0)
  {
    const bool          pole{rng() % 2 == 0};
    const std::uint64_t es{18 + 2 * (rng() % 2)}, ec{38 - es};
    I                   cs{pole ? static_cast<std::int64_t>(rng() % 60) : static_cast<std::int64_t>((1 << 20) + rng() % 1000)};
    I                   sn{pole ? I{1} << S : ((cs + I{ec}) << KMax) + I{es} + I{static_cast<std::int64_t>(rng() % 5) - 2}};
    if (rng() % 2 == 0)
      cs = -cs;
    if (rng() % 2 == 0)
      sn = -sn;
    const auto a{engine::tan_quotient<S, KMax>(engine::fixed_approx<4>{sn, es}, engine::fixed_approx<4>{cs, ec})};
    std::cout << "tan_edge";
    put(std::int64_t{S}), put(std::int64_t{KMax}), put(sn), put(cs), put(static_cast<std::int64_t>(es));
    put(static_cast<std::int64_t>(ec)), put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<wide_sint<2>>(wide_uint<1>{a.Error}));
    std::cout << '\n';
  }
}

// tan_path     the integer path's result onto Out (the one slot it stores), with its KMax and precisions.
template <class Out, int Mag>
void tan_paths(int n)
{
  constexpr int KMax{engine::out_kmax<Out>}, W{engine::start_bits<Out>};
  using core = engine::trig_core<1, Mag, engine::trig::tan, KMax>;
  while (n-- > 0)
  {
    const auto v{tan_input(Mag)};
    output<Out>("tan_path");
    put(std::int64_t{Mag}), put(std::int64_t{KMax}), put(v.Num), put(v.Den), put(std::int64_t{W});
    put(std::int64_t{engine::deep_bits<core, W>}), put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{v})));
    std::cout << '\n';
  }
}

// tan_fp       fp_attempt_tan of a num of In onto Out: the sizes and constants, how the tier reads the input, the slot.
template <class Out, class In>
void tan_attempts(int n)
{
  static_assert(engine::fp_tier<Out, engine::fp_tan, In> && engine::near_pole_ok<Out, In>);
  static_assert(engine::fp_exact_input<In> || engine::small_index<In>);
  using K = fpk::trig_k<engine::fp_target<Out, engine::fp_tan>>;
  while (n-- > 0)
  {
    const In   in{random_num<In>()};
    Out        r{};
    const bool decided{engine::fp_attempt_tan<Out>(in, r)};
    output<Out>("tan_fp");
    put(std::int64_t{K::NS}), put(std::int64_t{K::NC}), put(K::TanRel), put(K::AbsX);
    reading(in);
    put(decided, r);
    std::cout << '\n';
  }
}

// tan_dd       dd_attempt_tan, as Z: both sets' bounds are infinite where the code has none.
template <class Out, class In>
void tan_dd_attempts(int n)
{
  static_assert(engine::dd_output<Out> && engine::dd_input<In>);
  if constexpr (engine::quick_first<Out, engine::fp_tan, In>)
    return quick_attempts<8, engine::fp_tan, Out, In>(n);
  using J = std::conditional_t<engine::dd_index64<Out>, std::int64_t, wide_sint<2>>;
  constexpr J      first{static_cast<J>(slot_base<Out>)}, last{static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
  constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
  constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack}, most{std::max(-lo, hi)};
  constexpr double margin{(engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52};
  while (n-- > 0)
  {
    const In      in{random_num<In>()};
    const ddk::dd x{engine::dd_read(in)};
    const auto    bound_of = [&]<class Set>()
    {
      double        bound;
      const ddk::dd t{Set::tan(x, bound)};
      bound += engine::dd_input_rel<In> * __builtin_fabs(x.Hi) * (1 + t.Hi * t.Hi);
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt_tan<Out>(in, r)};
    output<Out>("tan_dd");
    put(std::int64_t{engine::lean_first<Out, engine::fp_tan>});
    for (const double d : {lo, hi, margin, ddk::lean_trig::Abs, ddk::trig_reduce_err, ddk::full_trig::Abs})
      put(d);
    reading(in);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    put(std::int64_t{engine::start_bits<Out>}), put(std::int64_t{engine::out_kmax<Out>});
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
void tangents()
{
  static_assert(!engine::near_pole_ok<id<"[-1000000..1000000] 1000 round_half_even">, id<"[-1.57..1.57] 1/100000">>);
  []<int... T>(std::integer_sequence<int, T...>) { (tans<11 + T>(40), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  tan_cores<1, 1, 16, 17, 40, 208>(60), tan_cores<10, 8, 16, 33, 64>(60), tan_cores<21, 40, 16, 64, 256>(60);
  tan_cores<2, 100, 16, 64>(40);
  tan_edges<60, 2>(200), tan_edges<60, 20>(200);
  tan_paths<id<"[-60..60] 1/1000 round_floor|clamp">, 2>(150), tan_paths<id<"[-1..1] 1/1024 round_ceil|clamp">, 10>(150);
  tan_paths<id<"[-1000000..1000000] 1/10 round_half_away|clamp">, 2>(150), tan_paths<id<"[-8..8] 2 round_half_even|clamp">, 20>(150);
  tan_attempts<id<"[-60..60] 1/1000 round_floor|clamp">, id<"[-3/2..3/2] 1/1024">>(150);
  tan_attempts<id<"[-1000..1000] 1/1048576 round_half_away|clamp">, id<"[-1.57..1.57] 1/100000">>(200);
  tan_attempts<id<"[-8..8] 1/16 round_ceil|clamp">, id<"[-100000..100000] 1/1000">>(200);
  tan_attempts<id<"[-1000000..1000000] 1000 round_half_even|clamp">, id<"[-1000..1000] 1/1048576">>(200);
  tan_attempts<id<"[-10000000..10000000] 1/1000 round_half_away|clamp">, id<"[1570796/1000000..1570796326/1000000000] 1/1000000000">>(300);
  // next to π/2, where the sets' bounds end: tan past 2^39 for the lean one
  tan_dd_attempts<id<"[0..1000000000000000] 1/1000 round_floor|clamp">,
                  id<"[1570796326790/1000000000000..1570796326794896/1000000000000000] 1/1000000000000000000000000000000">>(200);
  tan_dd_attempts<id<"[-100000..100000] 1/1099511627776 round_ceil|clamp">, id<"[-1.57..1.57] 1/100000">>(60);
  tan_dd_attempts<id<"[-1000..1000] 1/1000000000000000 round_half_away|clamp">, id<"[-1000..1000] 1/1024">>(60);
  tan_dd_attempts<id<"[-8..8] 1/1208925819614629174706176 round_floor|clamp">, id<"[-3..3] 1/1208925819614629174706176">>(60);
  tan_dd_attempts<id<"[-1000000000000..1000000000000] 1/1000 round_half_even|clamp">, id<"[-9..9] <1000>">>(60);
}

// pow and pow_base. pow_log: log_k::value_hl at the target T, the argument and the pair.
template <int T>
void pow_logs(int n)
{
  while (n-- > 0)
  {
    double x{std::ldexp(1 + unit01(), below(140) - 70)};
    if (rng() % 2 == 0) // next to 1, and to the powers of 2 and √2 where the mantissa turns
      x = std::ldexp(rng() % 2 == 0 ? 1.0 : 0x1.6a09e667f3bcdp+0, below(5) - 2) * (1 + std::ldexp(2 * unit01() - 1, -below(rng() % 2 == 0 ? 54 : 12)));
    double       lo;
    const double hi{fpk::log_k<T>::value_hl(x, lo)};
    std::cout << "pow_log";
    put(std::int64_t{fpk::log_k<T>::NT}), put(x), put(hi), put(lo);
    std::cout << '\n';
  }
}

// A base from 2^-64 to 2^64, and an exponent with |e·ln b| up to about `most`.
inline std::pair<double, double> pow_input(double most)
{
  double b{std::ldexp(1 + unit01(), below(127) - 63)};
  if (rng() % 3 == 0)
    b = 1 + std::ldexp(2 * unit01() - 1, -below(50));
  const double l{std::log(b)};
  if (l == 0)
    return {b, 8 * unit01()};
  const double y{rng() % 8 == 0 ? (rng() % 2 == 0 ? 743 + 4 * unit01() : -743 - 4 * unit01()) // where the kernel stops
                                : (2 * unit01() - 1) * std::ldexp(most, -below(20))};
  return {b, y / l};
}
template <int T>
using pow_size = std::integral_constant<int, T>;
template <int T>
void put_size(pow_size<T>)
{
  using P = fpk::pow_k<T>;
  put(std::int64_t{P::Hl}), put(std::int64_t{P::E::N}), put(std::int64_t{P::L::N}), put(P::ERel), put(P::YRel);
}
// pow_double   pow_k::pow at the target T: its sizes and constants, base and exponent, whether it answers, y, value, bound.
template <int T>
void pows(int n)
{
  while (n-- > 0)
  {
    const auto [b, e] = pow_input(750);
    double     v{0}, bound{0}, y{0};
    const bool ok{fpk::pow_k<T>::pow(b, e, v, bound, y)};
    if (ok && !(v < 0x1p1023))
      continue; // past the doubles
    std::cout << "pow_double";
    put_size(pow_size<T>{});
    put(b), put(e), put(std::int64_t{ok}), put(y), put(v), put(bound);
    std::cout << '\n';
  }
}
// pow_ln       pow_k::pow_ln for the base B: its size and constant, ln B, the exponent, y, value and bound.
template <int T, std::int64_t B>
void pow_lns(int n)
{
  using E = fpk::exp_k<T>;
  while (n-- > 0)
  {
    const double x{(2 * unit01() - 1) * std::ldexp(1000, -below(20))};
    double       bound, y;
    const double v{fpk::pow_k<T>::pow_ln(x, engine::ln_base<B>.Hi, engine::ln_base<B>.Lo, bound, y)};
    if (!(v < 0x1p1023))
      continue;
    std::cout << "pow_ln";
    put(std::int64_t{E::N}), put(E::RelLo), put(B), put(engine::ln_base<B>.Hi), put(engine::ln_base<B>.Lo);
    put(x), put(y), put(v), put(bound);
    std::cout << '\n';
  }
}

// num/den with at most `bits` bits each, and a value below 2^mag.
inline wide_rational<1> pow_fraction(int bits, int mag)
{
  const auto den{static_cast<std::int64_t>(rng() >> (64 - 1 - below(bits))) + 1};
  const auto num{std::fmin(std::ldexp(1.0, bits) - 1, unit01() * std::ldexp(static_cast<double>(den), mag - below(mag + 6)))};
  return {wide_sint<1>{static_cast<std::int64_t>(num)}, wide_sint<1>{den}};
}
inline wide_rational<1> negated(wide_rational<1> v, bool minus) { return minus ? wide_rational<1>{-v.Num, v.Den} : v; }
// pow_core     pow_core::run<W> for a base of BitsB bits and an exponent below 2^MagE.
template <int MagE, int KMax, int BitsB, int... W>
void pow_cores(int n)
{
  while (n-- > 0)
  {
    auto b{pow_fraction(BitsB, BitsB < 20 ? BitsB : 20)};
    if (b.Num.is_zero())
      b.Num = wide_sint<1>{1};
    const auto e{negated(pow_fraction(30, MagE), rng() % 2 == 0)};
    const auto one = [&]<int P>()
    {
      const auto a{engine::pow_core<1, 1, MagE, KMax, BitsB, 31>{b, e}.template run<P>()};
      std::cout << "pow_core";
      put(std::int64_t{MagE}), put(std::int64_t{KMax}), put(std::int64_t{BitsB}), put(b.Num), put(b.Den), put(e.Num), put(e.Den);
      put(std::int64_t{P}), put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<wide_sint<2>>(wide_uint<1>{a.Error}));
      std::cout << '\n';
    };
    (one.template operator()<W>(), ...);
  }
}
// pow_exact    exact_pow with PL limbs, its result or -; half of the bases are powers of the exponent's denominator.
template <std::size_t PL>
void exact_pows(int n)
{
  while (n-- > 0)
  {
    const int        q{1 + below(5)};
    wide_rational<1> b{wide_sint<1>{1 + below(400)}, wide_sint<1>{1 + below(400)}};
    if (rng() % 2 == 0)
    {
      const std::int64_t r{1 + below(40)}, s{1 + below(40)};
      b = {pow_by_squaring(wide_sint<1>{r}, static_cast<unsigned>(q)), pow_by_squaring(wide_sint<1>{s}, static_cast<unsigned>(q))};
    }
    const wide_rational<1> e{wide_sint<1>{below(60) - 30}, wide_sint<1>{q}};
    const auto             r{engine::exact_pow<PL>(b, e)};
    std::cout << "pow_exact";
    put(static_cast<std::int64_t>(PL)), put(b.Num), put(b.Den), put(e.Num), put(e.Den);
    if (r)
      put(r->Num), put(r->Den);
    else
      std::cout << " - -";
    std::cout << '\n';
  }
}

// pow_path     the integer path's result onto Out (the one slot it stores), with what the code derives from the grids.
template <class Out, class InB, class InE>
void pow_paths(int n)
{
  constexpr int KMax{engine::pow_out_kmax<Out, InB, InE>}, W{engine::start_bits<Out>};
  constexpr std::size_t PL{engine::pow_exact_limbs<Out, KMax>};
  using core = engine::pow_core<engine::input_limbs<InB>, engine::input_limbs<InE>, engine::in_mag<InE>, KMax,
                                engine::input_bits<InB>, engine::input_bits<InE>, 0, PL>;
  while (n-- > 0)
  {
    const auto b{engine::exact_input(random_num<InB>())};
    const auto e{engine::exact_input(random_num<InE>())};
    if (b.Num.is_zero())
      continue;
    output<Out>("pow_path");
    for (const int i : {engine::in_mag<InE>, KMax, engine::input_bits<InB>, engine::input_bits<InE>, static_cast<int>(PL), W,
                        engine::deep_bits<core, W>})
      put(std::int64_t{i});
    put(b.Num), put(b.Den), put(e.Num), put(e.Den);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{b, e})));
    std::cout << '\n';
  }
}
// base_path    the same for pow_base.
template <class Out, std::int64_t B, class In>
void base_paths(int n)
{
  constexpr int KMax{engine::pow_base_out_kmax<Out, In, B>}, W{engine::start_bits<Out>};
  constexpr std::size_t PL{engine::pow_exact_limbs<Out, KMax>};
  using core = engine::pow_core<engine::base_limbs<B>, engine::input_limbs<In>, engine::in_mag<In>, KMax, 66,
                                engine::input_bits<In>, B, PL>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(random_num<In>())};
    output<Out>("base_path");
    for (const int i : {engine::in_mag<In>, KMax, 66, engine::input_bits<In>, static_cast<int>(PL), W, engine::deep_bits<core, W>})
      put(std::int64_t{i});
    put(B), put(x.Num), put(x.Den);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{engine::exact_base<B>(), x})));
    std::cout << '\n';
  }
}

// pow_fp       fp_attempt_pow of nums of InB and InE onto Out: the sizes and constants, both readings, the slot.
template <class Out, class InB, class InE>
void pow_attempts(int n)
{
  static_assert(engine::fp_tier<Out, engine::fp_pow, InB, InE> && (engine::fp_exact_input<InB> || engine::in_max<InE> <= 0x1p40));
  while (n-- > 0)
  {
    const InB  b{random_num<InB>()};
    const InE  e{random_num<InE>()};
    Out        r{};
    const bool decided{engine::fp_attempt_pow<Out>(b, e, r)};
    output<Out>("pow_fp");
    put_size(pow_size<engine::fp_target<Out, engine::fp_pow>>{});
    reading(b), reading(e);
    put(decided, r);
    std::cout << '\n';
  }
}
// base_fp      fp_attempt_pow_base.
template <class Out, std::int64_t B, class In>
void base_attempts(int n)
{
  static_assert(engine::fp_tier<Out, engine::fp_pow_base, In> && engine::in_max<In> <= 1000);
  using E = fpk::exp_k<engine::fp_target<Out, engine::fp_pow_base>>;
  while (n-- > 0)
  {
    const In   x{random_num<In>()};
    Out        r{};
    const bool decided{engine::fp_attempt_pow_base<Out, B>(x, r)};
    output<Out>("base_fp");
    put(std::int64_t{E::N}), put(E::RelLo), put(B);
    reading(x);
    put(decided, r);
    std::cout << '\n';
  }
}

// pow_dd       dd_attempt_pow: the decision's and the sets' constants, both readings, both bounds (0 past the sets'
// range), the start precision, the slot, whether the quick kernel goes first and its limit's constant. base_dd: dd_attempt_pow_base.
template <class Out, class K>
void dd_frame()
{
  using J = std::conditional_t<engine::dd_index64<Out>, std::int64_t, wide_sint<2>>;
  constexpr J      first{static_cast<J>(slot_base<Out>)}, last{static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
  constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
  constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack}, most{std::max(-lo, hi)};
  constexpr double margin{(engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52};
  put(std::int64_t{engine::lean_first<Out, K>}), put(std::int64_t{engine::start_bits<Out>});
  for (const double d : {lo, hi, margin, ddk::lean_exp::Rel, ddk::full_exp::Rel, ddk::full_exp::RelX, ddk::lean_log::Abs,
                         ddk::lean_log::Per, ddk::full_log::Abs, ddk::full_log::Per})
    put(d);
}
template <class Out, class InB, class InE>
void pow_dd_attempts(int n)
{
  static_assert(engine::dd_tier<Out, InB, InE> && engine::in_max<InE> <= 0x1p62);
  while (n-- > 0)
  {
    const InB     bi{random_num<InB>()};
    const InE     ei{random_num<InE>()};
    const ddk::dd b{engine::dd_read(bi)}, e{engine::dd_read(ei)};
    if (!(b.Hi > 0))
      continue;
    const auto bound_of = [&]<class Set>() -> double
    {
      const ddk::dd l{Set::log_of(ddk::log_reduce(b))}, y{ddk::mul(l, e)};
      const double  L{__builtin_fabs(y.Hi)};
      if (!(L <= 700))
        return 0;
      return __builtin_fabs(Set::exp_value(y).Hi)
               * (Set::exp_rel(y.Hi) + __builtin_fabs(e.Hi) * Set::log_bound(l.Hi) * (1 + 0x1p-40) + ddk::mul_err * L
                  + engine::dd_input_rel<InB> * __builtin_fabs(e.Hi) + engine::dd_input_rel<InE> * L)
             + fpk::tiny;
    };
    Out        r{};
    const bool decided{engine::dd_attempt_pow<Out>(bi, ei, r)};
    output<Out>("pow_dd");
    dd_frame<Out, engine::fp_pow>();
    reading(bi), reading(ei);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    put(std::int64_t{engine::quick_pow_first<Out, InB, InE>});
    put((1.5 * engine::quick_pow_rel<InE>) * (engine::notch_q<Out> / engine::notch_p<Out>));
    std::cout << '\n';
  }
}
template <class Out, std::int64_t B, class In>
void base_dd_attempts(int n)
{
  static_assert(engine::dd_tier<Out, In> && engine::in_max<In> <= 700);
  while (n-- > 0)
  {
    const In      xi{random_num<In>()};
    const ddk::dd y{ddk::mul(engine::dd_read(xi), engine::ln_base<B>)};
    const double  L{__builtin_fabs(y.Hi)};
    const auto    bound_of = [&]<class Set>() -> double
    {
      if (!(L <= 700))
        return 0;
      return __builtin_fabs(Set::exp_value(y).Hi) * (Set::exp_rel(y.Hi) + (ddk::mul_err + ddk::table_err + engine::dd_input_rel<In>) * L)
             + fpk::tiny;
    };
    Out        r{};
    const bool decided{engine::dd_attempt_pow_base<Out, B>(xi, r)};
    output<Out>("base_dd");
    dd_frame<Out, engine::fp_pow_base>();
    put(B), reading(xi);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

void powers()
{
  pow_logs<58>(1500);
  []<int... T>(std::integer_sequence<int, T...>) { (pows<11 + T>(40), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  pow_lns<11, 10>(60), pow_lns<30, 2>(60), pow_lns<53, 3>(60), pow_lns<58, 10>(150), pow_lns<58, 9223372036854775807>(60);
  pow_cores<3, 8, 10, 16, 40, 200>(60), pow_cores<10, 20, 31, 16, 33, 64>(80), pow_cores<14, 2, 31, 16, 64, 1200>(60);
  pow_cores<1, 1, 1, 16, 64>(40);
  exact_pows<32>(300), exact_pows<2>(200);
  pow_paths<id<"[0..1000] 1/1000 round_floor|clamp">, id<"[0..100] 1/100">, id<"[-5..5] 1/4">>(150);
  pow_paths<id<"[0..1] 1/16 round_ceil|clamp">, id<"[0..16] 1/16">, id<"[-300..300] 1/10">>(200);
  pow_paths<id<"[0..1000000] 1/10 round_half_away|clamp">, id<"[1..1000000] 1">, id<"[0..2] 1/64">>(150);
  pow_paths<id<"[0..8] 2 round_half_even|clamp">, id<"[1/8..8] 1/8">, id<"[-3..3] 1/2">>(150);
  base_paths<id<"[0..1000] 1/1000 round_floor|clamp">, 10, id<"[-40..3] 1/100">>(150);
  base_paths<id<"[0..1] 1/16 round_ceil|clamp">, 2, id<"[-1000..1] 1/3">>(150);
  base_paths<id<"[0..1000000] 1/10 round_half_away|clamp">, 9223372036854775807, id<"[-2..1] 1/64">>(100);
  pow_attempts<id<"[0..1000] 1/1000 round_floor|clamp">, id<"[0..100] 1/100">, id<"[-5..5] 1/4">>(250);
  pow_attempts<id<"[0..1] 1/16 round_ceil|clamp">, id<"[0..16] 1/16">, id<"[-300..300] 1/10">>(250);
  pow_attempts<id<"[0..1000000] 1/1048576 round_half_away|clamp">, id<"[1/4..4] 1/1000">, id<"[-9..9] 1/128">>(250);
  pow_attempts<id<"[0..1000000000] 1000 round_half_even|clamp">, id<"[1..1000000] 1">, id<"[-20..60] 1/3">>(250);
  pow_attempts<id<"[0..1000] 1/4294967296 round_half_even|clamp">, id<"[1/2..2] 1/4294967296">, id<"[-9..9] 1/1000000000">>(300);
  pow_attempts<id<"[0..8] 1/8 round_floor|clamp">, id<"[999999/1000000..1000001/1000000] 1/1000000000">, id<"[-1000000000..1000000000] 1/7">>(250);
  // where the inputs' roundings weigh on the decision
  pow_attempts<id<"[0..8] 1/1073741824 round_floor|clamp">, id<"[999999/1000000..1000001/1000000] 1/1000000000">,
               id<"[-1000000..1000000] 1/7">>(250);
  base_attempts<id<"[0..1000] 1/4294967296 round_floor|clamp">, 3, id<"[5..6] 1/1000000000">>(300);
  base_attempts<id<"[0..1000] 1/1000 round_floor|clamp">, 10, id<"[-400..400] 1/100">>(250);
  base_attempts<id<"[0..1000000] 1/1048576 round_half_away|clamp">, 2, id<"[-1000..1000] 1/64">>(250);
  base_attempts<id<"[0..1000] 1/4294967296 round_half_even|clamp">, 3, id<"[-20..6] 1/1000000000">>(300);
  pow_dd_attempts<id<"[0..1000] 1/1099511627776 round_floor|clamp">, id<"[0..100] 1/100">, id<"[-5..5] 1/4">>(80);
  pow_dd_attempts<id<"[0..100000] 1/1000000000000000 round_half_away|clamp">, id<"[1/4..4] 1/1024">, id<"[-9..9] 1/1000">>(80);
  pow_dd_attempts<id<"[0..4] 1/1208925819614629174706176 round_ceil|clamp">, id<"[1..4] 1/1208925819614629174706176">,
                  id<"[-3..1] 1/1208925819614629174706176">>(80);
  pow_dd_attempts<id<"[0..1000000000000] 1/1000 round_half_even|clamp">, id<"[1/1000..1000] <1000>">, id<"[-200..200] <1000>">>(80);
  pow_dd_attempts<id<"[0..8] 1/1099511627776 round_floor|clamp">, id<"[999999/1000000..1000001/1000000] 1/1000000000000000">,
                  id<"[-1000000000..1000000000] 1/7">>(80);
  // 93 bits, where the product's error weighs on the decision
  pow_dd_attempts<id<"[0..1152921504606846976] 1/8589934592 round_floor|clamp">, id<"[3/2..5/2] 1/1024">, id<"[40..45] 1/64">>(300);
  base_dd_attempts<id<"[0..1000] 1/1099511627776 round_floor|clamp">, 10, id<"[-400..400] 1/100">>(80);
  base_dd_attempts<id<"[0..4] 1/1208925819614629174706176 round_ceil|clamp">, 2, id<"[-3..2] 1/1208925819614629174706176">>(80);
  base_dd_attempts<id<"[0..1000000000000] 1/1000 round_half_even|clamp">, 3, id<"[-20..25] <1000>">>(80);
}

// The roots. root: std::sqrt. iroot: isqrt (2) and icbrt (3) of an integer of any size.
void roots_of_doubles(int n)
{
  while (n-- > 0)
  {
    const double x{std::ldexp(1 + unit01(), below(2000) - 1000)};
    std::cout << "root";
    put(x), put(std::sqrt(x));
    std::cout << '\n';
  }
}
template <std::size_t K>
void integer_roots(int n)
{
  while (n-- > 0)
  {
    wide_sint<K> v{};
    for (std::size_t i = 0; i < K; ++i)
      v.Word[i] = rng();
    v = static_cast<wide_sint<K>>(static_cast<wide_uint<K>>(v) >> (1 + below(64 * static_cast<int>(K) - 1)));
    const std::int64_t N{2 + below(2)};
    if (rng() % 2 == 0) // next to a power
    {
      const auto r{static_cast<wide_sint<K>>(static_cast<wide_uint<K>>(v) >> (bit_width_of(v) * (static_cast<int>(N) - 1) / static_cast<int>(N) + 1))};
      v = (N == 2 ? r * r : r * r * r) + wide_sint<K>{below(3) - 1};
      if (v.negative())
        v = wide_sint<K>{};
    }
    std::cout << "iroot";
    put(N), put(v), put(N == 2 ? engine::isqrt(v) : engine::icbrt(v));
    std::cout << '\n';
  }
}
// root_core    sqrt_core (2) and cbrt_core (3) at precision W, for x = num/den, and root_exact their exact results or -.
template <int... W>
void root_cores(int n)
{
  while (n-- > 0)
  {
    const std::int64_t N{2 + below(2)};
    auto               v{pow_fraction(40, 20)};
    if (rng() % 3 == 0) // a power of a fraction
    {
      const std::int64_t r{below(1000)}, s{1 + below(1000)};
      v = N == 2 ? wide_rational<1>{wide_sint<1>{r * r}, wide_sint<1>{s * s}} : wide_rational<1>{wide_sint<1>{r * r * r}, wide_sint<1>{s * s * s}};
    }
    if (N == 3 && rng() % 2 == 0)
      v.Num = -v.Num;
    const auto line = [&](const auto& core)
    {
      const auto one = [&]<int P>()
      {
        const auto a{core.template run<P>()};
        std::cout << "root_core";
        put(N), put(v.Num), put(v.Den), put(std::int64_t{P}), put(a.Value), put(std::int64_t{a.Scale});
        put(static_cast<std::int64_t>(a.Error));
        std::cout << '\n';
      };
      (one.template operator()<W>(), ...);
      const auto r{core.exact()};
      std::cout << "root_exact";
      put(N), put(v.Num), put(v.Den);
      if (r)
        put(r->Num), put(r->Den);
      else
        std::cout << " - -";
      std::cout << '\n';
    };
    if (N == 2)
      line(engine::sqrt_core<1, 41>{v});
    else
      line(engine::cbrt_core<1, 41>{v});
  }
}

// cbrt_double  pow_k::cbrt at the target T: its sizes and constants, the argument, value and bound.
template <int T>
void cbrts(int n)
{
  while (n-- > 0)
  {
    const double x{(rng() % 2 == 0 ? -1 : 1) * std::ldexp(1 + unit01(), below(127) - 63) * (rng() % 30 == 0 ? 0 : 1)};
    double       bound{0};
    const double v{fpk::pow_k<T>::cbrt(x, bound)};
    std::cout << "cbrt_double";
    put_size(pow_size<T>{});
    put(x), put(v), put(bound);
    std::cout << '\n';
  }
}
// root_kernel  ddk::sqrt (2), and the lean (3) and the full (4) set's cbrt: argument and value; hypot_kernel: ddk::hypot.
inline ddk::dd random_dd(int from, int to)
{
  const double hi{std::ldexp(1 + unit01(), from + below(to - from))};
  return {hi, (rng() % 8 == 0 ? 0 : 1) * hi * std::ldexp(2 * unit01() - 1, -53 - below(30))};
}
void root_kernels(int n)
{
  while (n-- > 0)
  {
    ddk::dd            x{random_dd(-255, 380)};
    const std::int64_t N{2 + below(3)};
    if (N > 2 && rng() % 2 == 0)
      x = {-x.Hi, -x.Lo};
    double        bound;
    const ddk::dd v{N == 2 ? ddk::sqrt(x, bound) : N == 3 ? ddk::lean::cbrt_value(x) : ddk::full::cbrt_value(x)};
    std::cout << "root_kernel";
    put(N), put(x.Hi), put(x.Lo), put(v.Hi), put(v.Lo);
    std::cout << '\n';
  }
}

// What a call of sqrt (2), cbrt (3) or hypot (5) gives: root_path the integer path's slot, root_fp and root_dd the attempts'.
template <class Out, int N, class In>
void root_paths(int n)
{
  constexpr int W{engine::start_bits<Out>};
  using core = std::conditional_t<N == 2, engine::sqrt_core<engine::input_limbs<In>, engine::input_bits<In>>,
                                  engine::cbrt_core<engine::input_limbs<In>, engine::input_bits<In>>>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(random_num<In>())};
    output<Out>("root_path");
    put(std::int64_t{N}), put(std::int64_t{engine::input_bits<In>}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(x.Num), put(x.Den), put(std::int64_t{0}), put(std::int64_t{1});
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{x})));
    std::cout << '\n';
  }
}
template <class Out, class InX, class InY>
void hypot_paths(int n)
{
  constexpr int         W{engine::start_bits<Out>}, Bits{engine::hypot_bits<InX, InY>};
  constexpr std::size_t E{limbs_for_bits(Bits)};
  using F    = wide_rational<E>;
  using core = engine::sqrt_core<E, Bits, engine::hypot_near<InX, InY>>;
  while (n-- > 0)
  {
    const F x{engine::exact_input(random_num<InX>())}, y{engine::exact_input(random_num<InY>())};
    output<Out>("root_path");
    put(std::int64_t{5}), put(std::int64_t{engine::hypot_near<InX, InY>}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(x.Num), put(x.Den), put(y.Num), put(y.Den);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{x * x + y * y})));
    std::cout << '\n';
  }
}
template <class Out, int N, class In>
void root_attempts(int n)
{
  using K = std::conditional_t<N == 2, engine::fp_sqrt, engine::fp_cbrt>;
  static_assert(engine::fp_tier<Out, K, In> && !engine::most_in_range<Out, K>);
  while (n-- > 0)
  {
    const In   in{random_num<In>()};
    Out        r{};
    const bool decided{engine::fp_attempt<Out, K>(in, r)};
    output<Out>("root_fp");
    put(std::int64_t{N});
    if constexpr (N == 2)
      put(std::int64_t{0}), put(std::int64_t{0}), put(std::int64_t{0}), put(fpk::sqrt_rel), put(0.0);
    else
      put_size(pow_size<engine::fp_target<Out, K>>{});
    reading(in);
    put(decided, r);
    std::cout << '\n';
  }
}
// root_int     exact_sqrt's answer: near, whether X = i·N/D is dyadic, i, N, D, the input as a fraction, and the index or -.
template <class Out, class In>
void root_integers(int n)
{
  using E = engine::exact_sqrt<Out, In>;
  static_assert(E::exists);
  constexpr std::int64_t most{static_cast<std::int64_t>(grid_of<In>.step_count())};
  while (n-- > 0)
  {
    In x{random_num<In>()};
    if (n % 3 == 0) // next to a square of the result's notch, or on it
    {
      const double c{static_cast<double>(E::scale)};
      const double r{std::floor(std::sqrt(static_cast<double>(value_index<std::int64_t>(x)) * c))};
      const double i{std::nearbyint(r * r / c) + below(3) - 1};
      if (i >= 0 && i <= static_cast<double>(most))
        x = from_value_index<In>(static_cast<std::int64_t>(i));
    }
    const auto v{engine::exact_input(x)};
    Out        r{};
    const bool decided{E::attempt(x, r)};
    output<Out>("root_int");
    put(std::int64_t{engine::input_bits<In>}), put(std::int64_t{E::Dyadic}), put(value_index<std::int64_t>(x));
    put(static_cast<wide_sint<4>>(E::N)), put(static_cast<wide_sint<4>>(E::D)), put(v.Num), put(v.Den);
    put(decided, r);
    std::cout << '\n';
  }
}
template <class Out>
void root_integers_of(int n)
{
  root_integers<Out, id<"[0..10000] 1/64">>(n), root_integers<Out, id<"[0..4] 1/281474976710656">>(n);
  root_integers<Out, id<"[0..1048576] 16">>(n), root_integers<Out, id<"[0..9] 1">>(n);
}
template <class Out, class InX, class InY>
void hypot_attempts(int n)
{
  static_assert(engine::fp_tier<Out, engine::fp_hypot, InX, InY>);
  while (n-- > 0)
  {
    const InX  x{random_num<InX>()};
    const InY  y{random_num<InY>()};
    Out        r{};
    const bool decided{engine::fp_attempt_hypot<Out>(x, y, r)};
    output<Out>("hypot_fp");
    put(fpk::hypot_rel), reading(x), reading(y);
    put(decided, r);
    std::cout << '\n';
  }
}
template <class Out>
void root_frame(bool lean, double rel, double full)
{
  using J = std::conditional_t<engine::dd_index64<Out>, std::int64_t, wide_sint<2>>;
  constexpr J      first{static_cast<J>(slot_base<Out>)}, last{static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
  constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
  constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack}, most{std::max(-lo, hi)};
  constexpr double margin{(engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52};
  put(std::int64_t{lean}), put(std::int64_t{engine::start_bits<Out>}), put(lo), put(hi), put(margin), put(rel), put(full);
}
template <class Out, int N, class In>
void root_dd_attempts(int n)
{
  using K = std::conditional_t<N == 2, engine::fp_sqrt, engine::fp_cbrt>;
  static_assert(engine::dd_tier<Out, In> && !engine::most_in_range<Out, K>);
  while (n-- > 0)
  {
    const In      in{random_num<In>()};
    const ddk::dd x{engine::dd_read(in)};
    const auto    bound_of = [&]<class Set>()
    {
      double        bound;
      const ddk::dd v{K::template dd_value<Set>(x, bound)};
      if constexpr (engine::dd_input_rel<In> != 0)
        bound += engine::dd_input_rel<In> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt<Out, K, engine::most_in_range<Out, K>>(in, r)};
    output<Out>("root_dd");
    root_frame<Out>(engine::lean_first<Out, K>, N == 2 ? ddk::sqrt_err * (1 + 0x1p-30) : ddk::lean::CbrtRel,
                    N == 2 ? ddk::sqrt_err * (1 + 0x1p-30) : ddk::full::CbrtRel);
    put(std::int64_t{N});
    reading(in);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
template <class Out, class InX, class InY>
void hypot_dd_attempts(int n)
{
  static_assert(engine::dd_tier<Out, InX, InY>);
  while (n-- > 0)
  {
    const InX     xi{random_num<InX>()};
    const InY     yi{random_num<InY>()};
    const ddk::dd x{engine::dd_read(xi)}, y{engine::dd_read(yi)};
    double        bound;
    const ddk::dd v{ddk::hypot(x, y, bound)};
    bound += engine::dd_input_rel<InX> * __builtin_fabs(x.Hi) + engine::dd_input_rel<InY> * __builtin_fabs(y.Hi);
    Out        r{};
    const bool decided{engine::dd_attempt_hypot<Out>(xi, yi, r)};
    output<Out>("hypot_dd");
    root_frame<Out>(false, 0, (6 * fpk::unit_roundoff2 + ddk::sqrt_err) * (1 + 0x1p-30));
    reading(xi), reading(yi);
    put(v.Hi), put(v.Lo), put(bound);
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
// hypot_double: fp_hypot of two doubles.
void hypots(int n)
{
  while (n-- > 0)
  {
    const double x{std::ldexp(1 + unit01(), below(60) - 30)}, y{x * std::ldexp(1 + unit01(), below(40) - 20)};
    std::cout << "hypot_double";
    put(x), put(y), put(fpk::fp_hypot(x, y));
    std::cout << '\n';
  }
}
void roots()
{
  using C = ddk::consts<ddk::dd>;
  constant("third", fpk::third), constant("third_lo", fpk::third_lo);
  for (std::size_t i = 0; i < 128; ++i)
    entry("cbrt", static_cast<std::int64_t>(i), C::Cbrt[i]), entry("cbrt_point", static_cast<std::int64_t>(i), {C::CbrtPoint[i], 0});
  for (std::size_t i = 0; i < 3; ++i)
    entry("cbrt2", static_cast<std::int64_t>(i), C::Cbrt2[i]);
  roots_of_doubles(500), hypots(500);
  integer_roots<1>(300), integer_roots<2>(500), integer_roots<3>(300), integer_roots<8>(300);
  root_cores<16, 17, 64, 200>(150);
  []<int... T>(std::integer_sequence<int, T...>) { (cbrts<11 + T>(30), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  root_kernels(3000);
  root_paths<id<"[0..100] 1/1000 round_floor|clamp">, 2, id<"[0..10000] 1/64">>(150);
  root_paths<id<"[0..1] 1/16 round_ceil|clamp">, 2, id<"[0..1] 1/1000000">>(150);
  root_paths<id<"[-30..30] 1/100 round_half_away|clamp">, 3, id<"[-27000..27000] 1/8">>(150);
  root_paths<id<"[-1..1] 1/16 round_floor|clamp">, 3, id<"[-1..1] 1/1000000">>(150);
  root_paths<id<"[-10..10] 1/8 round_ceil|clamp">, 3, id<"[-1000..1000] 1/1000000000">>(100);
  hypot_paths<id<"[0..300] 1/100 round_half_even|clamp">, id<"[-100..100] 1/10">, id<"[-200..200] 1/4">>(150);
  root_integers_of<id<"[0..1024] 1/65536 round_half_away|clamp">>(100), root_integers_of<id<"[0..1024] 1/65536 round_half_even|clamp">>(100);
  root_integers_of<id<"[0..1024] 1/65536 round_floor|clamp">>(100), root_integers_of<id<"[0..1024] 1/65536 round_ceil|clamp">>(100);
  root_integers_of<id<"[0..1024] 1/65536 round_toward_zero|clamp">>(50), root_integers_of<id<"[1/2..60] 1/2 round_half_even|clamp">>(100);
  root_integers_of<id<"[0..1024] 8 round_half_even">>(50), root_integers_of<id<"[2..50] 1/1048576 round_half_away">>(50);
  root_integers<id<"[0..100] 1/1000 round_half_even|clamp">, id<"[0..10000] 1/1000">>(200);
  root_integers<id<"[0..100] 1/1000 round_floor|clamp">, id<"[0..10000] 1/1000000">>(200);
  root_integers<id<"[0..100] 1/1000 round_ceil|clamp">, id<"[0..10000] 1">>(200);
  root_attempts<id<"[0..100] 1/1000 round_floor|clamp">, 2, id<"[0..10000] 1/64">>(250);
  root_attempts<id<"[0..1000] 1/4294967296 round_half_even|clamp">, 2, id<"[0..1000000] 1/1000">>(400);
  root_attempts<id<"[0..1000] 1/1000 round_ceil|clamp">, 2, id<"[0..9] 1">>(60);
  root_attempts<id<"[-30..30] 1/100 round_half_away|clamp">, 3, id<"[-27000..27000] 1/8">>(250);
  root_attempts<id<"[-100..100] 1/1099511627776 round_half_even|clamp">, 3, id<"[-1000000..1000000] 1/1000">>(400);
  root_attempts<id<"[-3..3] 1/1000 round_floor|clamp">, 3, id<"[-8..8] 1">>(60);
  hypot_attempts<id<"[0..300] 1/100 round_half_even|clamp">, id<"[-100..100] 1/10">, id<"[-200..200] 1/4">>(250);
  hypot_attempts<id<"[0..1500] 1/4294967296 round_floor|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1024">>(400);
  // where the inputs' roundings weigh on the decision
  hypot_attempts<id<"[0..1500] 1/4294967296 round_half_even|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1000">>(3000);
  hypot_dd_attempts<id<"[0..1500] 1/4835703278458516698824704 round_floor|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1000">>(800);
  hypot_attempts<id<"[0..9] 1/8 round_ceil|clamp">, id<"[-3..3] 1">, id<"[-4..4] 1">>(60);
  root_dd_attempts<id<"[0..1000] 1/1000000000000000 round_floor|clamp">, 2, id<"[0..1000000] 1/1000">>(150);
  root_dd_attempts<id<"[0..4] 1/1208925819614629174706176 round_ceil|clamp">, 2, id<"[0..9] 1/1208925819614629174706176">>(150);
  root_dd_attempts<id<"[0..100000000000000] 1/1000000000000 round_half_even|clamp">, 2, id<"[0..9] <1000>">>(150);
  root_dd_attempts<id<"[-100..100] 1/1000000000000000 round_floor|clamp">, 3, id<"[-1000000..1000000] 1/1000">>(150);
  root_dd_attempts<id<"[-4..4] 1/1208925819614629174706176 round_ceil|clamp">, 3, id<"[-9..9] 1/1208925819614629174706176">>(150);
  root_dd_attempts<id<"[-4..4] 1/2475880078570760549798248448 round_half_away|clamp">, 3, id<"[-9..9] 1/1024">>(200);
  hypot_dd_attempts<id<"[0..1500] 1/1000000000000000 round_floor|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1024">>(150);
  hypot_dd_attempts<id<"[0..14] 1/1208925819614629174706176 round_ceil|clamp">, id<"[-9..9] 1/1208925819614629174706176">, id<"[-9..9] <1000>">>(150);
}

// The inverse hyperbolics: Fn 0 asinh, 1 acosh, 2 atanh.
inline constexpr engine::ahyp ahyp_of[3]{engine::ahyp::asinh, engine::ahyp::acosh, engine::ahyp::atanh};

// An argument of Fn below 2^mag: any for asinh, from 1 for acosh, inside (-1, 1) for atanh; some on the exact points.
inline wide_rational<1> ahyp_argument(int fn, int mag)
{
  const auto den{static_cast<std::int64_t>(rng() >> (64 - 1 - below(40))) + 1};
  const bool minus{rng() % 2 == 0};
  if (rng() % 8 == 0) // the exact point, or next to it
  {
    const std::int64_t d{below(3)}, k{fn == 2 ? std::min(d, den - 1) : d}; // (atanh's stay below 1)
    return fn == 1 ? wide_rational<1>{wide_sint<1>{den + k}, wide_sint<1>{den}} : wide_rational<1>{wide_sint<1>{minus ? -k : k}, wide_sint<1>{den}};
  }
  if (fn == 2)
  {
    const auto num{static_cast<std::int64_t>(rng() % static_cast<std::uint64_t>(den))};
    return {wide_sint<1>{minus ? -num : num}, wide_sint<1>{den}};
  }
  const auto v{pow_fraction(40, mag - 1)};
  if (fn == 1)
    return {v.Num + v.Den, v.Den};
  return negated(v, minus);
}

// ahyp_core   ahyp_core::run<W> of Fn, and its exact result.
template <int Mag, int Bits, int... W>
void ahyp_cores(int n)
{
  while (n-- > 0)
  {
    const int  fn{below(3)};
    const auto v{ahyp_argument(fn, Mag)};
    const auto line = [&]<engine::ahyp F>()
    {
      const engine::ahyp_core<1, Mag, F, Bits> core{v};
      const auto one = [&]<int P>()
      {
        const auto a{core.template run<P>()};
        std::cout << "ahyp_core";
        put(std::int64_t{fn}), put(std::int64_t{Bits}), put(std::int64_t{Mag}), put(v.Num), put(v.Den), put(std::int64_t{P});
        put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<std::int64_t>(a.Error));
        std::cout << '\n';
      };
      (one.template operator()<W>(), ...);
      const auto r{core.exact()};
      std::cout << "ahyp_exact";
      put(std::int64_t{fn}), put(v.Num), put(v.Den);
      if (r)
        put(r->Num), put(r->Den);
      else
        std::cout << " - -";
      std::cout << '\n';
    };
    if (fn == 0)
      line.template operator()<engine::ahyp::asinh>();
    else if (fn == 1)
      line.template operator()<engine::ahyp::acosh>();
    else
      line.template operator()<engine::ahyp::atanh>();
  }
}

// ahyp_path   the integer path's slot of Fn onto Out: the core's bits, the magnitude's and the deep step's, the start and
//             last precision, x, the slot.
template <class Out, int Fn, class In>
void ahyp_paths(int n)
{
  constexpr int W{engine::start_bits<Out>};
  using core = engine::ahyp_core<engine::input_limbs<In>, engine::in_mag<In>, ahyp_of[Fn], engine::input_bits<In>,
                                 engine::input_den_bits<In>>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(random_num<In>())};
    output<Out>("ahyp_path");
    put(std::int64_t{Fn}), put(std::int64_t{engine::input_bits<In>}), put(std::int64_t{engine::in_mag<In>});
    put(std::int64_t{engine::input_den_bits<In>}), put(std::int64_t{W});
    put(std::int64_t{engine::deep_bits<core, W>}), put(x.Num), put(x.Den);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{x})));
    std::cout << '\n';
  }
}

template <int Fn>
using ahyp_kernel = std::conditional_t<Fn == 0, engine::fp_asinh, std::conditional_t<Fn == 1, engine::fp_acosh, engine::fp_atanh>>;

// ahyp_fp     fp_attempt of Fn onto Out: the sizes and constants of log_k at the target, the reading, the value and bound,
//             and the slot.
template <class Out, int Fn, class In>
void ahyp_attempts(int n)
{
  using K = ahyp_kernel<Fn>;
  constexpr int T{engine::fp_target<Out, K>};
  using L = fpk::log_k<T>;
  static_assert(engine::fp_tier<Out, K, In> && !engine::most_in_range<Out, K>);
  while (n-- > 0)
  {
    const In     in{random_num<In>()};
    const double x{engine::input_double(in)};
    double       bound;
    const double v{K::template value<T>(x, bound)};
    if constexpr (!engine::fp_exact_input<In>)
      bound += engine::input_rel<In> * __builtin_fabs(x) * K::slope(x, v);
    Out        r{};
    const bool decided{engine::fp_attempt<Out, K>(in, r)};
    output<Out>("ahyp_fp");
    put(std::int64_t{Fn}), put(std::int64_t{T > fpk::plain_bits}), put(std::int64_t{L::N});
    put(L::Rel), put(L::AhRel), put(L::AsinhAbs), put(fpk::up(2 * fpk::unit_roundoff)), put(fpk::up(2 * fpk::unit_roundoff * (1 + 0x1p-50)));
    put(L::AtanhAbs), put(L::AsinhRel), put(L::AcoshRel);
    reading(in);
    put(v), put(bound);
    put(decided, r);
    std::cout << '\n';
  }
}

// ahyp_pole   what the double kernels give where a reading reaches a pole: an infinite bound, or none (0), or a finite
//             one that would decide (1).
template <int T>
void ahyp_poles()
{
  using L = fpk::log_k<T>;
  for (const double x : {1.0, 1 + 0x1p-52, 1 + 0x1p-51, -1.0, -1 - 0x1p-52, -1 - 0x1p-51})
  {
    double       bound;
    const double v{L::atanh(x, bound)};
    bound += 0x1p-50 * __builtin_fabs(x) * engine::fp_atanh::slope(x, v);
    std::cout << "ahyp_pole";
    put(std::int64_t{2}), put(std::int64_t{T}), put(x), put(std::int64_t{std::isfinite(v) && std::isfinite(bound) && bound < 0x1p60});
    std::cout << '\n';
  }
  for (const double x : {1.0, 1 - 0x1p-53, 1 - 0x1p-52, 1 - 0x1p-51})
  {
    double       bound;
    const double v{L::acosh(x, bound)};
    bound += 0x1p-50 * __builtin_fabs(x) * engine::fp_acosh::slope(x, v);
    std::cout << "ahyp_pole";
    put(std::int64_t{1}), put(std::int64_t{T}), put(x), put(std::int64_t{std::isfinite(v) && std::isfinite(bound) && bound < 0x1p60});
    std::cout << '\n';
  }
}

// ahyp_dd     dd_attempt of Fn onto Out: dd_decide's constants, the log kernels' and the arguments', the reading, both
//             bounds, and the slot.
template <class Out, int Fn, class In>
void ahyp_dd_attempts(int n)
{
  using K = ahyp_kernel<Fn>;
  static_assert(engine::dd_tier<Out, In> && !engine::most_in_range<Out, K>);
  if constexpr (engine::quick_first<Out, K, In>)
    return quick_attempts<9 + Fn, K, Out, In>(n);
  while (n-- > 0)
  {
    const In      in{random_num<In>()};
    const ddk::dd x{engine::dd_read(in)};
    const auto    bound_of = [&]<class Set>()
    {
      double        bound;
      const ddk::dd v{K::template dd_value<Set>(x, bound)};
      if constexpr (engine::dd_input_rel<In> != 0)
        bound += engine::dd_input_rel<In> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt<Out, K, engine::most_in_range<Out, K>>(in, r)};
    output<Out>("ahyp_dd");
    root_frame<Out>(engine::lean_first<Out, K>, 0, 0);
    put(std::int64_t{Fn});
    put(ddk::lean_log::Abs), put(ddk::lean_log::Per), put(ddk::full_log::Abs), put(ddk::full_log::Per);
    put(17 * fpk::unit_roundoff2 * (1 + 0x1p-40)), put(23 * fpk::unit_roundoff2 * (1 + 0x1p-40)), put(8 * fpk::unit_roundoff2), put(ddk::log_ratio_err);
    put(1 + 0x1p-40);
    reading(in);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// ahyp_double  log_k<T>'s asinh, acosh and atanh at a double, plain and sharp: the sizes, constants, value and bound.
template <int T>
void ahyp_doubles(int n)
{
  using L = fpk::log_k<T>;
  while (n-- > 0)
  {
    const int fn{below(3)};
    double    x{};
    if (fn == 0)
      x = (rng() % 2 ? 1 : -1) * std::ldexp(1 + unit01(), 30 - below(70));
    else if (fn == 1)
      x = 1 + std::ldexp(1 + unit01(), 20 - below(70));
    else
      x = (rng() % 2 ? 1 : -1) * (rng() % 2 ? unit01() : 1 - std::ldexp(1 + unit01(), -1 - below(50)));
    double       bound;
    const double v{fn == 0 ? L::asinh(x, bound) : fn == 1 ? L::acosh(x, bound) : L::atanh(x, bound)};
    std::cout << "ahyp_double";
    put(std::int64_t{fn}), put(std::int64_t{T > fpk::plain_bits}), put(std::int64_t{L::N});
    put(L::Rel), put(L::AhRel), put(L::AsinhAbs), put(fpk::up(2 * fpk::unit_roundoff)), put(fpk::up(2 * fpk::unit_roundoff * (1 + 0x1p-50)));
    put(L::AtanhAbs), put(L::AsinhRel), put(L::AcoshRel);
    put(x), put(v), put(bound);
    std::cout << '\n';
  }
}

void inverse_hyperbolics()
{
  ahyp_cores<20, 41, 16, 17, 37, 64, 95, 200, 210>(150), ahyp_cores<1, 41, 16, 40, 100>(150);
  ahyp_paths<id<"[-10..10] 1/1000 round_floor|clamp">, 0, id<"[-10000..10000] 1/64">>(120);
  ahyp_paths<id<"[-1..1] 1/65536 round_ceil|clamp">, 0, id<"[-1..1] 1/1000000">>(120);
  ahyp_paths<id<"[0..20] 1/100 round_half_away|clamp">, 1, id<"[1..100000] 1/8">>(120);
  ahyp_paths<id<"[0..1] 1/4096 round_toward_zero|clamp">, 1, id<"[1..2] 1/1000000">>(120);
  ahyp_paths<id<"[-10..10] 1/1024 round_half_even|clamp">, 2, id<"[-999/1000..999/1000] 1/1000">>(120);
  ahyp_paths<id<"[-20..20] 1/1000 round_ceil|clamp">, 2, id<"[-999999/1000000..999999/1000000] 1/1000000">>(120);
  // wide grids with a fine notch, where the deep step takes the denominator's bits alone
  ahyp_paths<id<"[-20..20] 1/1024 round_floor|clamp">, 0, id<"[-1000000..1000000] 1/1000000000000000000000000000000">>(60);
  ahyp_paths<id<"[0..20] 1/1024 round_ceil|clamp">, 1, id<"[1..1000000] 1/1000000000000000000000000000000">>(60);
  ahyp_paths<id<"[-40..40] 1/1024 round_half_even|clamp">, 2,
             id<"[-999999999999999999999999999999/1000000000000000000000000000000..999999999999999999999999999999/1000000000000000000000000000000] 1/1000000000000000000000000000000">>(60);
  ahyp_attempts<id<"[-10..10] 1/1000 round_floor|clamp">, 0, id<"[-10000..10000] 1/64">>(300);
  ahyp_attempts<id<"[-15..15] 1/1099511627776 round_half_even|clamp">, 0, id<"[-1000000..1000000] 1/1000">>(300);
  ahyp_attempts<id<"[-1..1] 1/1099511627776 round_ceil|clamp">, 0, id<"[-1..1] 1/1000000">>(300);
  ahyp_attempts<id<"[0..20] 1/100 round_half_away|clamp">, 1, id<"[1..100000] 1/8">>(300);
  ahyp_attempts<id<"[0..2] 1/1099511627776 round_floor|clamp">, 1, id<"[1..2] 1/1000000">>(300);
  ahyp_attempts<id<"[0..1] 1/1099511627776 round_half_even|clamp">, 1, id<"[1..2] 1/4096">>(300);
  ahyp_attempts<id<"[-10..10] 1/1024 round_half_even|clamp">, 2, id<"[-1023/1024..1023/1024] 1/1024">>(300);
  ahyp_attempts<id<"[-20..20] 1/4 round_toward_zero|clamp">, 2, id<"[-999999/1000000..999999/1000000] 1/1000000">>(300);
  ahyp_attempts<id<"[-1..1] 1/1099511627776 round_ceil|clamp">, 2, id<"[-1/2..1/2] 1/1000">>(300);
  []<int... T>(std::integer_sequence<int, T...>) { (ahyp_poles<11 + T>(), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  []<int... T>(std::integer_sequence<int, T...>) { (ahyp_doubles<11 + T>(200), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  ahyp_attempts<id<"[-1..1] 1/70368744177664 round_half_even|clamp">, 0, id<"[-1..1] 1/1000000">>(300);
  ahyp_attempts<id<"[0..1] 1/70368744177664 round_floor|clamp">, 1, id<"[1..3/2] 1/1000000">>(300);
  ahyp_dd_attempts<id<"[-15..15] 1/1000000000000000 round_floor|clamp">, 0, id<"[-1000000..1000000] 1/1000">>(150);
  ahyp_dd_attempts<id<"[-2..2] 1/1208925819614629174706176 round_ceil|clamp">, 0, id<"[-2..2] 1/1208925819614629174706176">>(150);
  ahyp_dd_attempts<id<"[0..15] 1/1000000000000000 round_half_even|clamp">, 1, id<"[1..1000000] 1/1000">>(150);
  ahyp_dd_attempts<id<"[0..2] 1/1208925819614629174706176 round_floor|clamp">, 1, id<"[1..2] 1/1208925819614629174706176">>(150);
  ahyp_dd_attempts<id<"[-20..20] 1/1000000000000000 round_half_away|clamp">, 2, id<"[-999999/1000000..999999/1000000] 1/1000000">>(150);
  ahyp_dd_attempts<id<"[-40..40] 1/1208925819614629174706176 round_ceil|clamp">, 2, id<"[-1208925819614629174706175/1208925819614629174706176..1208925819614629174706175/1208925819614629174706176] 1/1208925819614629174706176">>(150);
}

// atan_eighths  atan(j/8) at scale S.
template <int... S>
void atan_eighths_lines()
{
  const auto one = []<int T>()
  {
    for (std::size_t j = 0; j < 9; ++j)
    {
      std::cout << "atan_eighths";
      put(std::int64_t{T}), put(static_cast<std::int64_t>(j)), put(engine::atan_eighths<T>[j]);
      std::cout << '\n';
    }
  };
  (one.template operator()<S>(), ...);
}

// A random fraction as the code may hold it, not reduced: sometimes 0, past 1, or next to a step j/8.
wide_rational<1> atan_fraction()
{
  const std::int64_t d{static_cast<std::int64_t>((rng() >> (1 + below(62))) | 1)};
  std::int64_t       n{static_cast<std::int64_t>(rng() >> (1 + below(62)))};
  if (rng() % 8 == 0)
    n = 0;
  else if (rng() % 4 == 0 && d < (std::int64_t{1} << 55)) // next to j/8 of d
    n = d * below(9) / 8 + static_cast<std::int64_t>(below(5)) - 2;
  if (rng() % 2)
    n = -n;
  return {wide_sint<1>{n}, wide_sint<1>{d}};
}

// atan_core   atan_core::run<W> of n/d as held.
template <int... W>
void atan_cores(int n)
{
  while (n-- > 0)
  {
    const auto                x{atan_fraction()};
    const engine::atan_core<1> core{x};
    const auto one = [&]<int P>()
    {
      const auto a{core.template run<P>()};
      std::cout << "atan_core";
      put(x.Num), put(x.Den), put(std::int64_t{P}), put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    (one.template operator()<W>(), ...);
  }
}

// atan2_core  atan2_core::run<W> of y and x as held.
template <int... W>
void atan2_cores(int n)
{
  while (n-- > 0)
  {
    const auto y{atan_fraction()}, x{atan_fraction()};
    const engine::atan2_core<1> core{y, x};
    const auto one = [&]<int P>()
    {
      const auto a{core.template run<P>()};
      std::cout << "atan2_core";
      put(y.Num), put(y.Den), put(x.Num), put(x.Den), put(std::int64_t{P}), put(a.Value), put(std::int64_t{a.Scale});
      put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    if (!(y.Num.is_zero() && !x.Num.negative())) // run only where the result is not exact
      (one.template operator()<W>(), ...);
  }
}

// atan_double  atan_k<T>::value, atan2_double its atan2, atan_size its sizes and constants.
template <int T>
void atans(int n)
{
  using K = fpk::atan_k<T>;
  std::cout << "atan_size";
  put(std::int64_t{T}), put(std::int64_t{K::N}), put(K::Rel), put(K::Abs), put(K::Atan2Rel), put(K::Atan2Abs);
  std::cout << '\n';
  while (n-- > 0)
  {
    double x{(2 * unit01() - 1) * std::ldexp(1.0, 64 - below(128))};
    if (rng() % 4 == 0) // next to tan(π/12) or 1
      x = (rng() % 2 ? fpk::tan_pi12 : 1.0) * (1 + (2 * unit01() - 1) * std::ldexp(1.0, -40 - below(13)));
    if (rng() % 16 == 0)
      x = 0;
    std::cout << "atan_double";
    put(std::int64_t{T}), put(std::int64_t{K::N}), put(x), put(K::value(x));
    std::cout << '\n';
    double y{(2 * unit01() - 1) * std::ldexp(1.0, 64 - below(128))};
    if (rng() % 8 == 0)
      y = 0;
    if (rng() % 4 == 0) // next to the octant's or the step's edge
      y = x * (rng() % 2 ? 1.0 : fpk::tan_pi12) * (1 + (2 * unit01() - 1) * std::ldexp(1.0, -40 - below(13)));
    double bound;
    std::cout << "atan2_double";
    put(std::int64_t{T}), put(std::int64_t{K::N}), put(y), put(x), put(K::atan2(y, x, bound));
    std::cout << '\n';
  }
}

// atan_dd     atan of the double-double kernels (0 lean, 1 full); atan2_dd their atan2.
template <class Set>
void dd_atans(std::int64_t set, int n)
{
  const auto dd_of = [](double h) { return ddk::fast_two_sum(h, h * (2 * unit01() - 1) * std::ldexp(1.0, -53 - below(20))); };
  while (n-- > 0)
  {
    double h{(2 * unit01() - 1) * std::ldexp(1.0, 64 - below(128))};
    if (rng() % 4 == 0) // next to a step j/32 or to 1
      h = (below(33) / 32.0) * (1 + (2 * unit01() - 1) * std::ldexp(1.0, -40 - below(13)));
    if (rng() % 16 == 0)
      h = 0;
    const ddk::dd x{dd_of(h)};
    const ddk::dd v{Set::atan(x)};
    std::cout << "atan_dd";
    put(set);
    for (const double d : {x.Hi, x.Lo, v.Hi, v.Lo})
      put(d);
    std::cout << '\n';
    double g{(2 * unit01() - 1) * std::ldexp(1.0, 64 - below(128))};
    if (rng() % 8 == 0)
      g = 0;
    if (rng() % 4 == 0)
      g = h * (below(33) / 32.0) * (1 + (2 * unit01() - 1) * std::ldexp(1.0, -40 - below(13)));
    const ddk::dd y{dd_of(g)};
    const ddk::dd w{Set::atan2(y, x)};
    std::cout << "atan2_dd";
    put(set);
    for (const double d : {y.Hi, y.Lo, x.Hi, x.Lo, w.Hi, w.Lo})
      put(d);
    std::cout << '\n';
  }
}

// atan_path   the integer path's slot of atan (0) or atan2 (1) onto Out: the deep step's bits, the start and last
//             precisions, the inputs as held, the slot, and the bits of y and x apart.
template <class Out, class In>
void atan_paths(int n)
{
  constexpr int W{engine::start_bits<Out>};
  using core = engine::atan_core<engine::input_limbs<In>, engine::input_den_bits<In>>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(n % 10 == 0 ? In{0} : random_num<In>())};
    output<Out>("atan_path");
    put(std::int64_t{0}), put(std::int64_t{engine::input_den_bits<In>}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(x.Num), put(x.Den), put(std::int64_t{0}), put(std::int64_t{1});
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{x})));
    put(std::int64_t{engine::input_den_bits<In>}), put(std::int64_t{0});
    std::cout << '\n';
  }
}
template <class Out, class InY, class InX>
void atan2_paths(int n)
{
  constexpr int         W{engine::start_bits<Out>}, Near{engine::input_den_bits<InY> + engine::in_mag<InX>};
  constexpr std::size_t E{std::max(engine::input_limbs<InY>, engine::input_limbs<InX>)};
  using F    = wide_rational<E>;
  using core = engine::atan2_core<E, Near>;
  while (n-- > 0)
  {
    const F y{engine::exact_input(n % 7 == 0 ? InY{0} : random_num<InY>())};
    const F x{engine::exact_input(n % 11 == 0 ? InX{0} : random_num<InX>())};
    output<Out>("atan_path");
    put(std::int64_t{1}), put(std::int64_t{Near}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(y.Num), put(y.Den), put(x.Num), put(x.Den);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{y, x})));
    put(std::int64_t{engine::input_den_bits<InY>}), put(std::int64_t{engine::in_mag<InX>});
    std::cout << '\n';
  }
}

// atan_fp     fp_attempt of atan (0) or fp_attempt_atan2 (1) onto Out: whether the range check is skipped, atan_k's sizes
//             and constants at the target, the readings of y and x (atan's input twice), the value and bound, the slot.
template <class Out, class In>
void atan_attempts(int n)
{
  using K = engine::fp_atan;
  constexpr int T{engine::fp_target<Out, K>};
  using A = fpk::atan_k<T>;
  static_assert(engine::fp_tier<Out, K, In>);
  while (n-- > 0)
  {
    const In     in{random_num<In>()};
    const double x{engine::input_double(in)};
    double       bound;
    const double v{K::template value<T>(x, bound)};
    if constexpr (!engine::fp_exact_input<In>)
      bound += engine::input_rel<In> * __builtin_fabs(x) * K::slope(x, v);
    Out        r{};
    const bool decided{engine::fp_attempt<Out, K>(in, r)};
    output<Out>("atan_fp");
    put(std::int64_t{0}), put(std::int64_t{engine::most_in_range<Out, K>}), put(std::int64_t{A::N});
    put(A::Rel), put(A::Abs), put(A::Atan2Rel), put(A::Atan2Abs);
    reading(in), reading(in);
    put(v), put(bound);
    put(decided, r);
    std::cout << '\n';
  }
}
template <class Out, class InY, class InX>
void atan2_attempts(int n)
{
  constexpr int T{engine::fp_target<Out, engine::fp_atan2>};
  using A = fpk::atan_k<T>;
  static_assert(engine::fp_tier<Out, engine::fp_atan2, InY, InX>);
  while (n-- > 0)
  {
    const InY    yi{random_num<InY>()};
    const InX    xi{random_num<InX>()};
    const double y{engine::input_double(yi)}, x{engine::input_double(xi)};
    double       bound;
    const double v{A::atan2(y, x, bound)};
    bound += engine::input_rel<InY> + engine::input_rel<InX>;
    Out        r{};
    const bool decided{engine::fp_attempt_atan2<Out>(yi, xi, r)};
    output<Out>("atan_fp");
    put(std::int64_t{1}), put(std::int64_t{engine::most_in_range<Out, engine::fp_atan2>}), put(std::int64_t{A::N});
    put(A::Rel), put(A::Abs), put(A::Atan2Rel), put(A::Atan2Abs);
    reading(yi), reading(xi);
    put(v), put(bound);
    put(decided, r);
    std::cout << '\n';
  }
}

// atan_dd_try dd_attempt of atan (0) or dd_attempt_atan2 (1) onto Out: dd_decide's constants, both kernels' bounds,
//             whether the range check is skipped, the readings (atan's input twice), both bounds of the attempt, the slot.
template <class Out, class In>
void atan_dd_attempts(int n)
{
  using K = engine::fp_atan;
  static_assert(engine::dd_tier<Out, In>);
  if constexpr (engine::quick_first<Out, K, In>)
    return quick_attempts<3, K, Out, In>(n);
  while (n-- > 0)
  {
    const In      in{random_num<In>()};
    const ddk::dd x{engine::dd_read(in)};
    const auto    bound_of = [&]<class Set>()
    {
      double        bound;
      const ddk::dd v{K::template dd_value<Set>(x, bound)};
      if constexpr (engine::dd_input_rel<In> != 0)
        bound += engine::dd_input_rel<In> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt<Out, K, engine::most_in_range<Out, K>>(in, r)};
    output<Out>("atan_dd_try");
    root_frame<Out>(engine::lean_first<Out, K>, ddk::kernels<ddk::lean>::atan_err(), ddk::kernels<ddk::full>::atan_err());
    put(std::int64_t{0}), put(std::int64_t{engine::most_in_range<Out, K>});
    reading(in), reading(in);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
template <class Out, class InY, class InX>
void atan2_dd_attempts(int n)
{
  static_assert(engine::dd_tier<Out, InY, InX>);
  while (n-- > 0)
  {
    const InY     yi{random_num<InY>()};
    const InX     xi{random_num<InX>()};
    const ddk::dd y{engine::dd_read(yi)}, x{engine::dd_read(xi)};
    const auto    bound_of = [&]<class Set>()
    {
      double bound;
      static_cast<void>(Set::atan2(y, x, bound));
      bound += engine::dd_input_rel<InY> + engine::dd_input_rel<InX>;
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt_atan2<Out>(yi, xi, r)};
    output<Out>("atan_dd_try");
    root_frame<Out>(engine::lean_first<Out, engine::fp_atan2>, ddk::kernels<ddk::lean>::atan2_err(),
                    ddk::kernels<ddk::full>::atan2_err());
    put(std::int64_t{1}), put(std::int64_t{engine::most_in_range<Out, engine::fp_atan2>});
    reading(yi), reading(xi);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// coef        a double-double kernel's series coefficient of z^k, by name.
template <std::size_t N>
void coefs(const char* name, const fpk::poly<N>& p)
{
  for (std::size_t k = 0; k < N; ++k)
    std::cout << "coef " << name, put(static_cast<std::int64_t>(k)), put(p.C[N - 1 - k]), std::cout << '\n';
}

void arctangents()
{
  using C = ddk::consts<ddk::dd>;
  constant("pi_double", fpk::pi_double), constant("pi_sixth", fpk::pi_sixth), constant("inv_sqrt3", fpk::inv_sqrt3);
  constant("tan_pi12", fpk::tan_pi12);
  []<int... I>(std::integer_sequence<int, I...>) { (fit("atan", fpk::minimax::atan_fit<2 + I>), ...); }(
    std::make_integer_sequence<int, fpk::minimax::atan_max - 1>{});
  for (std::size_t k = 0; k < C::Angle.size(); ++k)
    entry("angle", static_cast<std::int64_t>(k), C::Angle[k]);
  atan_eighths_lines<24, 25, 40, 64, 100, 136, 200, 401, 1000>();
  atan_cores<16, 17, 40, 64, 200>(150), atan2_cores<16, 33, 64, 150>(150);
  []<int... T>(std::integer_sequence<int, T...>) { (atans<11 + T>(40), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  dd_atans<ddk::lean>(0, 400), dd_atans<ddk::full>(1, 400);
  coefs("lean_atan", ddk::lean_atan_c), coefs("full_atan", ddk::full_atan_c);
  atan_paths<id<"[-2..2] 1/1024 round_floor|clamp">, id<"[-1000..1000] 1/1000">>(120);
  atan_paths<id<"[-2..2] 1/65536 round_ceil|clamp">, id<"[-1..1] 1/1000000">>(120);
  atan2_paths<id<"[-4..4] 1/1024 round_half_away|clamp">, id<"[-100..100] 1/10">, id<"[-200..200] 1/4">>(150);
  atan2_paths<id<"[-4..4] 1/4096 round_toward_zero|clamp">, id<"[-1..1] 1/1000000">, id<"[-1000000..1000000] 1">>(150);
  atan_paths<id<"[-2..2] 1/1024 round_half_even|clamp">, id<"[-1000000..1000000] 1/1000000000000000000000000000000">>(60);
  atan2_paths<id<"[-4..4] 1/1024 round_floor|clamp">, id<"[-1000000..1000000] 1/1000000000000000000000000000000">,
              id<"[-10000000000000000000000000000000000000000..10000000000000000000000000000000000000000] 1">>(60);
  atan_attempts<id<"[-2..2] 1/4294967296 round_half_even|clamp">, id<"[-1000000..1000000] 1/1000">>(400);
  atan_attempts<id<"[-1..1] 1/1099511627776 round_ceil|clamp">, id<"[-1..1] 1/1000000">>(400);
  atan_attempts<id<"[-2..2] 1/1024 round_floor|clamp">, id<"[-8..8] 1/8">>(100);
  atan2_attempts<id<"[-4..4] 1/4294967296 round_half_even|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1024">>(400);
  atan2_attempts<id<"[-4..4] 1/1099511627776 round_floor|clamp">, id<"[-1..1] 1/1000000">, id<"[-1..1] 1/1000000">>(400);
  atan2_attempts<id<"[-3..3] 1/1048576 round_ceil|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1024">>(200);
  atan_dd_attempts<id<"[-2..2] 1/1000000000000000 round_floor|clamp">, id<"[-1000000..1000000] 1/1000">>(150);
  atan_dd_attempts<id<"[-1..1] 1/1208925819614629174706176 round_ceil|clamp">, id<"[-1..1] 1/1208925819614629174706176">>(150);
  atan2_dd_attempts<id<"[-4..4] 1/1000000000000000 round_half_even|clamp">, id<"[-1000..1000] 1/1000">, id<"[-1000..1000] 1/1024">>(150);
  atan2_dd_attempts<id<"[-3..3] 1/1208925819614629174706176 round_ceil|clamp">, id<"[-9..9] 1/1208925819614629174706176">,
                    id<"[-9..9] 1/1000">>(150);
}

// A random fraction in [-1, 1] as the code may hold it, not reduced: sometimes 0, ±1, ±1/2, or next to them.
// Below 2^62, as input_bits leaves room for the comparison with 1/2 in the limbs of the input.
wide_rational<1> arcsin_fraction()
{
  const std::int64_t d{static_cast<std::int64_t>((rng() >> (2 + below(61))) | 2)};
  std::int64_t       n{static_cast<std::int64_t>(static_cast<double>(d) * unit01())};
  switch (rng() % 8)
  {
  case 0: n = 0; break;
  case 1: n = d - below(3); break;
  case 2: n = d / 2 + below(3) - 1; break;
  default: break;
  }
  n = std::max(std::int64_t{0}, std::min(n, d));
  if (rng() % 2)
    n = -n;
  return {wide_sint<1>{n}, wide_sint<1>{d}};
}

// asin_core   arcsin_core::run<W> of n/d as held: Fn 0 asin, 1 acos.
template <int... W>
void asin_cores(int n)
{
  while (n-- > 0)
  {
    const auto x{arcsin_fraction()};
    const auto one = [&]<bool Acos, int P>()
    {
      const auto a{engine::arcsin_core<1, 64, Acos>{x}.template run<P>()};
      std::cout << "asin_core";
      put(std::int64_t{Acos}), put(x.Num), put(x.Den), put(std::int64_t{P}), put(a.Value), put(std::int64_t{a.Scale});
      put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    (one.template operator()<false, W>(), ...), (one.template operator()<true, W>(), ...);
  }
}

// asin_size   asin_k<T>'s sizes and constants; asin_double its asin and acos at a double in [-1, 1], with their bounds.
template <int T>
void asins(int n)
{
  using K = fpk::asin_k<T>;
  std::cout << "asin_size";
  put(std::int64_t{T}), put(std::int64_t{K::N}), put(K::Rel), put(K::AcosRel);
  std::cout << '\n';
  while (n-- > 0)
  {
    double x{unit01() * std::ldexp(1.0, -below(60))};
    switch (rng() % 8)
    {
    case 0: x = 1.0 - std::ldexp(static_cast<double>(below(8)), -53); break;
    case 1: x = 0.5 + std::ldexp(static_cast<double>(below(9)) - 4, -54); break;
    case 2: x = 0; break;
    default: break;
    }
    if (rng() % 2)
      x = -x;
    double       b1, b2;
    const double v{K::asin(x, b1)}, w{K::acos(x, b2)};
    std::cout << "asin_double";
    put(std::int64_t{T}), put(std::int64_t{K::N}), put(K::Rel), put(K::AcosRel), put(x), put(v), put(b1), put(w), put(b2);
    std::cout << '\n';
  }
}

// A num of In, now and then one of the first or last few.
template <class In>
In edge_num()
{
  using J = wide_uint<2>;
  const J count{static_cast<J>(grid_of<In>.step_count())};
  J       i{};
  i.Word[0] = rng(), i.Word[1] = rng();
  i = i % (count + J{1});
  if (rng() % 3 == 0)
    i = J{rng() % 4};
  else if (rng() % 2 == 0)
    i = count - J{rng() % 4};
  return In::from_raw(raw_of_slot<In>(static_cast<wide_sint<2>>(i)), unsafe);
}

// asin_fp     fp_attempt of asin (0) or acos (1) onto Out: whether the range check is skipped, asin_k's sizes and constants
//             at the target, the reading, the value and bound, the slot.
template <int Fn, class Out, class In>
void asin_attempts(int n)
{
  using K = std::conditional_t<Fn == 0, engine::fp_asin, engine::fp_acos>;
  constexpr int T{engine::fp_target<Out, K>};
  using A = fpk::asin_k<T>;
  static_assert(engine::fp_tier<Out, K, In>);
  while (n-- > 0)
  {
    const In     in{edge_num<In>()};
    const double x{engine::input_double(in)};
    double       bound;
    const double v{K::template value<T>(x, bound)};
    if constexpr (!engine::fp_exact_input<In>)
      bound += engine::input_rel<In> * __builtin_fabs(x) * K::slope(x, v);
    Out        r{};
    const bool decided{engine::fp_attempt<Out, K>(in, r)};
    output<Out>("asin_fp");
    put(std::int64_t{Fn}), put(std::int64_t{engine::most_in_range<Out, K>}), put(std::int64_t{A::N}), put(A::Rel);
    put(A::AcosRel);
    reading(in);
    put(v), put(bound);
    put(decided, r);
    std::cout << '\n';
  }
}

// asin_path   the integer path's slot of asin (Fn 0) or acos (1) onto Out: the deep step's bits, the start and last
//             precisions, the input as held, the slot.
template <int Fn, class Out, class In>
void asin_paths(int n)
{
  constexpr int W{engine::start_bits<Out>};
  using core = engine::arcsin_core<engine::input_limbs<In>, engine::input_bits<In>, Fn == 1>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(n % 10 == 0 ? (Fn == 1 ? In{1} : In{0}) : random_num<In>())};
    output<Out>("asin_path");
    put(std::int64_t{Fn}), put(std::int64_t{engine::input_bits<In>}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(x.Num), put(x.Den);
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(core{x})));
    std::cout << '\n';
  }
}

// asin_dd_try dd_attempt of asin (Fn 0) or acos (1) onto Out: dd_decide's constants, both kernels' bounds,
//             whether the range check is skipped, the reading, both bounds of the attempt, the slot.
template <int Fn, class Out, class In>
void asin_dd_attempts(int n)
{
  using K = std::conditional_t<Fn == 0, engine::fp_asin, engine::fp_acos>;
  static_assert(engine::dd_tier<Out, In>);
  if constexpr (engine::quick_first<Out, K, In>)
    return quick_attempts<12 + Fn, K, Out, In>(n);
  while (n-- > 0)
  {
    const In      in{n % 10 == 0 ? (n % 20 == 0 ? In{1} : In{-1}) : random_num<In>()};
    const ddk::dd x{engine::dd_read(in)};
    const auto    bound_of = [&]<class Set>()
    {
      double        bound;
      const ddk::dd v{K::template dd_value<Set>(x, bound)};
      if constexpr (engine::dd_input_rel<In> != 0)
        bound += engine::dd_input_rel<In> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
      return bound;
    };
    Out        r{};
    const bool decided{engine::dd_attempt<Out, K, engine::most_in_range<Out, K>>(in, r)};
    output<Out>("asin_dd_try");
    root_frame<Out>(engine::lean_first<Out, K>, ddk::kernels<ddk::lean>::asin_err(), ddk::kernels<ddk::full>::asin_err());
    put(std::int64_t{Fn}), put(std::int64_t{engine::most_in_range<Out, K>});
    reading(in);
    put(bound_of.template operator()<ddk::lean>()), put(bound_of.template operator()<ddk::full>());
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(r)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// asin_dd     asin (Fn 0) and acos (1) of the double-double kernels (0 lean, 1 full).
template <class Set>
void dd_arcs(std::int64_t set, int n)
{
  while (n-- > 0)
  {
    double h{unit01()};
    switch (rng() % 8)
    {
    case 0: h = 1.0 - std::ldexp(static_cast<double>(below(8)), -53); break;
    case 1: h = 0x1.6a09e667f3bcdp-1 + std::ldexp(static_cast<double>(below(17)) - 8, -53); break; // near √½
    case 2: h = std::ldexp(unit01(), -below(80)); break;
    case 3: h = static_cast<double>(below(129)) / 128; break;
    default: break;
    }
    double l{(2 * unit01() - 1) * std::ldexp(h, -54)};
    if (rng() % 4 == 0 || h == 1.0)
      l = h == 1.0 ? -std::fabs(l) : 0.0;
    const ddk::dd x{rng() % 2 ? ddk::dd{-h, -l} : ddk::dd{h, l}};
    const ddk::dd v{Set::asin(x)}, w{Set::acos(x)};
    std::cout << "asin_dd";
    put(std::int64_t{0}), put(set), put(x.Hi), put(x.Lo), put(v.Hi), put(v.Lo);
    std::cout << '\n' << "asin_dd";
    put(std::int64_t{1}), put(set), put(x.Hi), put(x.Lo), put(w.Hi), put(w.Lo);
    std::cout << '\n';
  }
}

// pi_trig_core  sin (Fn 0) or cos (1) of t = num/den half turns at W: the approximation, and exact() ("-" for none).
// pi_tan_core   tan of t = num/den half turns at W with KMax: the approximation, and exact() ("-" for none).
// pi_scale_core t·π (Fn 1) or t/π (0) at W for |t| ≤ 2^Bits: the approximation.
template <int W>
void pi_core_lines(const wide_rational<1>& x, std::uint64_t n, std::uint64_t d, bool neg)
{
  using J = wide_sint<3>;
  const J num{J{x.Num} * J{n} * J{neg ? -1 : 1}}, den{J{x.Den} * J{d}};
  [&]<bool... C>(std::integer_sequence<bool, C...>)
  {
    ((
       [&]
       {
         const engine::pi_trig_core<1, C, 1, 64> core{x, n, d, neg};
         const auto a{core.template run<W>()};
         std::cout << "pi_trig_core", put(std::int64_t{C}), put(num), put(den), put(std::int64_t{W});
         put(static_cast<wide_sint<5>>(a.Value)), put(static_cast<std::int64_t>(a.Scale)), put(static_cast<std::int64_t>(a.Error));
         if (const auto e{core.exact()})
           put(static_cast<J>(e->Num)), put(static_cast<J>(e->Den));
         else
           std::cout << " - -";
         std::cout << '\n';
       }()),
     ...);
  }(std::integer_sequence<bool, false, true>{});
  [&]<int... K>(std::integer_sequence<int, K...>)
  {
    ((
       [&]
       {
         const engine::pi_tan_core<1, K, 64> core{x, n, d, neg};
         const auto a{core.template run<W>()};
         std::cout << "pi_tan_core", put(std::int64_t{K}), put(num), put(den), put(std::int64_t{W});
         put(static_cast<wide_sint<6>>(a.Value)), put(static_cast<std::int64_t>(a.Scale));
         put(static_cast<wide_sint<2>>(wide_uint<1>{a.Error}));
         if (const auto e{core.exact()})
           put(static_cast<J>(e->Num)), put(static_cast<J>(e->Den));
         else
           std::cout << " - -";
         std::cout << '\n';
       }()),
     ...);
  }(std::integer_sequence<int, 2, 12, 40>{});
  [&]<int... P>(std::integer_sequence<int, P...>)
  {
    ((
       [&]
       {
         const engine::pi_scale_core<1, 80, P, 1, 64> core{x, n, d, neg};
         const auto a{core.template run<W>()};
         std::cout << "pi_scale_core", put(std::int64_t{P > 0}), put(std::int64_t{80}), put(num), put(den);
         put(std::int64_t{W}), put(static_cast<wide_sint<5>>(a.Value)), put(static_cast<std::int64_t>(a.Scale));
         put(static_cast<std::int64_t>(a.Error)), std::cout << '\n';
       }()),
     ...);
  }(std::integer_sequence<int, 1, -1>{});
}
void pi_cores(int n)
{
  for (std::int64_t k = -48; k <= 48; ++k) // every multiple of 15°: each of Niven's values and its neighbours
    pi_core_lines<16>({wide_sint<1>{15 * k}, wide_sint<1>{1}}, 1, 180, false);
  while (n-- > 0)
  {
    wide_rational<1> x{wide_sint<1>{static_cast<std::int64_t>(rng() >> (24 + below(30))) - (1LL << 20)},
                       wide_sint<1>{static_cast<std::int64_t>((rng() >> (40 + below(20))) | 1)}};
    std::uint64_t f{(rng() >> (44 + below(18))) | 1}, d{(rng() >> (44 + below(18))) | 1};
    if (rng() % 3 == 0) // whole degrees: Niven's values at multiples of 30°
      x = {wide_sint<1>{15 * (static_cast<std::int64_t>(below(97)) - 48)}, wide_sint<1>{1}}, f = 1, d = 180;
    const bool neg{rng() % 4 == 0};
    pi_core_lines<16>(x, f, d, neg), pi_core_lines<40>(x, f, d, neg), pi_core_lines<64>(x, f, d, neg);
    pi_core_lines<200>(x, f, d, neg);
  }
}

// pi_trig_path  the integer path's slot of sin (Fn 0) or cos (1) of In in a unit of factor N/D·π: near, the start and
//               deep precisions, t as num/den, the slot.
// pi_cast_path  value_cast's: up, Bits, near, the start and deep precisions, num, den, the slot.
template <bool Cos, class Out, class In, std::int64_t N, std::int64_t D>
void pi_trig_paths(int n)
{
  constexpr int W{engine::start_bits<Out>}, near{engine::input_bits<In> + std::bit_width(std::uint64_t{N})
                                                                       + std::bit_width(std::uint64_t{D})};
  using core = engine::pi_trig_core<engine::input_limbs<In>, Cos, 1, near>;
  using J    = wide_sint<engine::input_limbs<In> + 2>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(n % 9 == 0 ? In{0} : random_num<In>())};
    const core c{x, static_cast<std::uint64_t>(N), static_cast<std::uint64_t>(D), false};
    output<Out>("pi_trig_path");
    put(std::int64_t{Cos}), put(std::int64_t{near}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(static_cast<wide_sint<4>>(J{x.Num} * J{N})), put(static_cast<wide_sint<4>>(J{x.Den} * J{D}));
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(c))), std::cout << '\n';
  }
}
template <bool Up, class Out, class In, std::int64_t N, std::int64_t D>
void pi_cast_paths(int n)
{
  constexpr int W{engine::start_bits<Out>}, near{engine::input_bits<In> + std::bit_width(std::uint64_t{N})
                                                                       + std::bit_width(std::uint64_t{D})};
  constexpr int bits{engine::in_mag<In> + std::bit_width(std::uint64_t{N}) + 4};
  using core = engine::pi_scale_core<engine::input_limbs<In>, bits, Up ? 1 : -1, 1, near>;
  using J    = wide_sint<engine::input_limbs<In> + 2>;
  while (n-- > 0)
  {
    const auto x{engine::exact_input(n % 9 == 0 ? In{0} : random_num<In>())};
    const core c{x, static_cast<std::uint64_t>(N), static_cast<std::uint64_t>(D), false};
    output<Out>("pi_cast_path");
    put(std::int64_t{Up}), put(std::int64_t{bits}), put(std::int64_t{near}), put(std::int64_t{W});
    put(std::int64_t{engine::deep_bits<core, W>});
    put(static_cast<wide_sint<4>>(J{x.Num} * J{N})), put(static_cast<wide_sint<4>>(J{x.Den} * J{D}));
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(c))), std::cout << '\n';
  }
}

// pi_tan_path  the integer path's slot of tan of a QR (a π unit of factor N/D): KMax (pi_tan_facts), near, the start and
//              deep precisions, t as num/den, the slot. Niven: some inputs are 0 and ±45 (a degree grid that holds them);
//              n < 0: every value of the grid.
template <class Out, class QR, bool Niven = false>
void pi_tan_paths(int n)
{
  using V = typename QR::rep;
  constexpr q::grid_number f{q::magnitude_of(QR::reference.unit()).Ratio};
  using T = q::detail::pi_tan_facts<f, V>;
  constexpr std::int64_t N{static_cast<std::int64_t>(q::detail::grid_numerator(f))};
  constexpr std::int64_t D{static_cast<std::int64_t>(q::detail::grid_denominator(f))};
  constexpr int          W{engine::start_bits<Out>};
  constexpr int near{T::near};
  using core = engine::pi_tan_core<engine::input_limbs<V>, T::kmax, near>;
  using J    = wide_sint<engine::input_limbs<V> + 2>;
  const auto one = [&](const V& v)
  {
    const auto x{engine::exact_input(v)};
    const core c{x, static_cast<std::uint64_t>(N), static_cast<std::uint64_t>(D), false};
    output<Out>("pi_tan_path");
    put(std::int64_t{T::kmax}), put(std::int64_t{near}), put(std::int64_t{W}), put(std::int64_t{engine::deep_bits<core, W>});
    put(static_cast<wide_sint<4>>(J{x.Num} * J{N})), put(static_cast<wide_sint<4>>(J{x.Den} * J{D}));
    put(value_index<std::int64_t>(engine::evaluate<Out, W>(c))), std::cout << '\n';
  };
  if (n < 0)
    for (const V v : values<V>)
      one(v);
  while (n-- > 0)
  {
    V v{random_num<V>()};
    if constexpr (Niven)
      if (n % 9 == 0)
        v = n % 27 == 0 ? V{0} : n % 27 == 9 ? V{45} : V{-45};
    one(v);
  }
}

// pi_trig_fp  pi_trig_double onto Out of sin (Fn 0) or cos (1) of a QR (a π unit): trig_k's sizes and Rel, j·A and B,
//             the value, the bound, the slot.
// pi_cast_fp  value_cast's double tier: up, j·A, B, the value, the bound, the slot.
template <bool Cos, class Out, class QR>
void pi_trig_attempts(int n)
{
  namespace fpk = q::math::detail::fp;
  constexpr q::reference R{QR::reference};
  using V = typename QR::rep;
  using S = q::detail::pi_scaled<q::magnitude_of(R.unit()).Ratio, V>;
  using K = fpk::trig_k<engine::fp_target<Out, engine::fp_sin>>;
  static_assert(q::detail::pi_trig_fp<Out, Cos, R, V>);
  while (n-- > 0)
  {
    const V            x{random_num<V>()};
    constexpr double   c2{fpk::pi_double / (2.0 * static_cast<double>(S::b))};
    std::int64_t       rem;
    const std::int64_t k{S::reduce(x, rem)};
    const double       r{static_cast<double>(rem) * c2};
    const unsigned     qd{(static_cast<unsigned>(k) + (Cos ? 1u : 0u)) & 3u};
    const double       p{(qd & 1u) != 0 ? fpk::cos_poly<K::NC>(r) : fpk::sin_poly<K::NS>(r)};
    const double       v{(qd & 2u) != 0 ? -p : p};
    const double       bound{K::Rel * __builtin_fabs(v) + 0x1p-50 * __builtin_fabs(r) + fpk::tiny};
    Out                out{};
    const bool         decided{q::detail::pi_trig_double<Out, Cos, R, V>(x, out)};
    output<Out>("pi_trig_fp");
    put(std::int64_t{Cos}), put(std::int64_t{K::NS}), put(std::int64_t{K::NC}), put(K::Rel);
    put(static_cast<std::int64_t>(S::units(x) * S::a)), put(static_cast<std::int64_t>(S::b));
    put(v), put(bound), put(decided, out), std::cout << '\n';
  }
}
// pi_trig_dd  pi_trig_pair onto Out of sin (Fn 0) or cos (1) of a QR (a π unit): whether the lean kernel goes first and
//             every value is in range, dd_decide's constants, the two kernels' Abs and their Red, j·A and B, the value
//             and the bound of the lean kernel and of the full one, the start precision, the index.
template <bool Cos, class Out, class QR>
void pi_trig_pairs(int n)
{
  constexpr q::reference R{QR::reference};
  using V = typename QR::rep;
  using S = q::detail::pi_scaled<q::magnitude_of(R.unit()).Ratio, V>;
  using J = std::conditional_t<engine::dd_index64<Out>, std::int64_t, wide_sint<2>>;
  static_assert(q::detail::pi_dd<Out, R, V>);
  constexpr J      first{static_cast<J>(slot_base<Out>)}, last{static_cast<J>(slot_base<Out> + grid_of<Out>.step_count())};
  constexpr double slack{engine::dd_index64<Out> ? 1024 : 0x1p60};
  constexpr double lo{static_cast<double>(first) - slack}, hi{static_cast<double>(last) + slack}, most{std::max(-lo, hi)};
  constexpr double margin{(engine::dyadic_notch<Out> ? 0.0 : most * 0x1p-100) + (most * 0x1p-53 + 2) * 0x1p-52};
  while (n-- > 0)
  {
    const V             x{random_num<V>()};
    constexpr ddk::dd   c2{ddk::div(ddk::consts<ddk::dd>::Pi, ddk::dd{2.0 * static_cast<double>(S::b), 0})};
    std::int64_t        rem;
    const std::int64_t  k{S::reduce(x, rem)};
    const ddk::dd       r{ddk::mul(c2, static_cast<double>(rem))};
    const unsigned      qd{(static_cast<unsigned>(k) + (Cos ? 1u : 0u)) & 3u};
    Out                 out{};
    const bool          decided{q::detail::pi_trig_pair<Out, Cos, R, V>(x, out)};
    output<Out>("pi_trig_dd");
    put(std::int64_t{Cos}), put(std::int64_t{engine::lean_first<Out, engine::fp_sin>});
    put(std::int64_t{engine::most_in_range<Out, engine::fp_sin>});
    for (const double d : {lo, hi, margin, ddk::lean_trig::Abs, ddk::full_trig::Abs, ddk::trig_reduce_err})
      put(d);
    put(static_cast<std::int64_t>(S::units(x) * S::a)), put(static_cast<std::int64_t>(S::b));
    const auto one = [&]<class Set>(Set)
    {
      double        bound;
      const ddk::dd v{(qd & 1u) != 0 ? Set::cos(r, bound) : Set::sin(r, bound)};
      const ddk::dd w{(qd & 2u) != 0 ? ddk::neg(v) : v};
      put(w.Hi), put(w.Lo), put(bound + 0x1p-100 * __builtin_fabs(r.Hi));
    };
    one(ddk::lean{}), one(ddk::full{});
    put(std::int64_t{engine::start_bits<Out>});
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(out)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
// pi_tan_fp   pi_tan_double onto Out of a QR (a π unit): trig_k's sizes, TanRel and AbsX, j·A and B, the value, the bound,
//             the slot ("-" where it stops at a pole of its quotient).
template <class Out, class QR>
void pi_tan_attempts(int n)
{
  namespace fpk = q::math::detail::fp;
  constexpr q::reference R{QR::reference};
  using V = typename QR::rep;
  using S = q::detail::pi_scaled<q::magnitude_of(R.unit()).Ratio, V>;
  using K = fpk::trig_k<engine::fp_target<Out, engine::fp_tan>>;
  static_assert(q::detail::pi_tan_fp<Out, R, V>);
  while (n-- > 0)
  {
    const V            x{random_num<V>()};
    constexpr double   c2{fpk::pi_double / (2.0 * static_cast<double>(S::b))};
    std::int64_t       rem;
    const std::int64_t k{S::reduce(x, rem)};
    const double       r{static_cast<double>(rem) * c2};
    const double       sr{fpk::sin_poly<K::NS>(r)}, cr{fpk::cos_poly<K::NC>(r)};
    const bool         pole{(k & 1) != 0 && sr == 0.0};
    const double       t{pole ? 0.0 : (k & 1) != 0 ? -cr / sr : sr / cr};
    const double       bound{(K::TanRel + 0x1p-50) * __builtin_fabs(t) + fpk::tiny};
    Out                out{};
    const bool         decided{q::detail::pi_tan_double<Out, R, V>(x, out)};
    output<Out>("pi_tan_fp");
    put(std::int64_t{K::NS}), put(std::int64_t{K::NC}), put(K::TanRel), put(K::AbsX);
    put(static_cast<std::int64_t>(S::units(x) * S::a)), put(static_cast<std::int64_t>(S::b));
    put(t), put(bound), put(decided, out), std::cout << '\n';
  }
}
// pi_tan_dd   pi_tan_pair onto Out of a QR (a π unit), as Z with the sets' Abs, then their Red, j·A and B, the bits of
//             the deep step, the value and the bound of each set ("- - -" where it has none), the slot.
template <class Out, class QR>
void pi_tan_pairs(int n)
{
  constexpr q::reference R{QR::reference};
  using V = typename QR::rep;
  using S = q::detail::pi_scaled<q::magnitude_of(R.unit()).Ratio, V>;
  static_assert(q::detail::pi_dd<Out, R, V>);
  while (n-- > 0)
  {
    const V            x{random_num<V>()};
    constexpr ddk::dd  c2{ddk::div(ddk::consts<ddk::dd>::Pi, ddk::dd{2.0 * static_cast<double>(S::b), 0})};
    std::int64_t       rem;
    const std::int64_t k{S::reduce(x, rem)};
    const ddk::dd      r{ddk::mul(c2, static_cast<double>(rem))};
    Out                out{};
    const bool         decided{q::detail::pi_tan_pair<Out, R, V>(x, out)};
    output<Out>("pi_tan_dd");
    root_frame<Out>(engine::lean_first<Out, engine::fp_tan>, ddk::lean_trig::Abs, ddk::full_trig::Abs);
    put(ddk::trig_reduce_err);
    put(static_cast<std::int64_t>(S::units(x) * S::a)), put(static_cast<std::int64_t>(S::b));
    put(std::int64_t{q::detail::pi_tan_facts<q::magnitude_of(R.unit()).Ratio, V>::near});
    const auto one = [&]<class Set>(Set)
    {
      const auto    sc{Set::sincos(r)};
      const ddk::dd t{(k & 1) != 0 ? ddk::div(ddk::neg(sc.Cos), sc.Sin) : ddk::div(sc.Sin, sc.Cos)};
      const double  bound{Set::tan_bound(r.Hi, t.Hi) + 0x1p-100 * __builtin_fabs(r.Hi) * (1 + t.Hi * t.Hi)};
      if (bound < 1e300) // (no NaN either)
        put(t.Hi), put(t.Lo), put(bound);
      else
        std::cout << " - - -";
    };
    one(ddk::lean{}), one(ddk::full{});
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(out)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
// pi_cast_dd  value_cast's double-double tier, as Z without sets: up, j·A, B, the value, the bound, the slot.
template <class Out, class QR, auto U>
void pi_cast_pairs(int n)
{
  constexpr q::reference  R{QR::reference};
  constexpr q::unit_value u{decltype(U)::value};
  constexpr q::magnitude  f{q::detail::conversion_factor<R.unit(), u>};
  using V = typename QR::rep;
  using S = q::detail::pi_scaled<f.Ratio, V>;
  static_assert(S::ints && engine::dd_output<Out>);
  while (n-- > 0)
  {
    const V           x{random_num<V>()};
    constexpr double  b{static_cast<double>(S::b)};
    constexpr ddk::dd pi{ddk::consts<ddk::dd>::Pi};
    constexpr ddk::dd c{f.Pi == 1 ? ddk::div(pi, ddk::dd{b, 0}) : ddk::div(ddk::dd{1, 0}, ddk::mul(pi, b))};
    const ddk::dd     y{ddk::mul(c, static_cast<double>(S::units(x) * S::a))};
    const double      bound{0x1p-100 * __builtin_fabs(y.Hi)};
    Out               out{};
    const bool        decided{q::detail::pi_cast_pair<f>(x, out)};
    output<Out>("pi_cast_dd");
    root_frame<Out>(false, 0, 0);
    put(std::int64_t{f.Pi == 1}), put(static_cast<std::int64_t>(S::units(x) * S::a));
    put(static_cast<std::int64_t>(S::b)), put(y.Hi), put(y.Lo), put(bound);
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(out)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}
template <class Out, class QR, auto U>
void pi_cast_attempts(int n)
{
  namespace fpk = q::math::detail::fp;
  constexpr q::reference  R{QR::reference};
  constexpr q::unit_value u{decltype(U)::value};
  constexpr q::magnitude  f{q::detail::conversion_factor<R.unit(), u>};
  using V = typename QR::rep;
  using S = q::detail::pi_scaled<f.Ratio, V>;
  static_assert(S::ints && engine::fp_output<Out>);
  while (n-- > 0)
  {
    const V          x{random_num<V>()};
    constexpr double pi{fpk::pi_double};
    constexpr double c{f.Pi == 1 ? pi / static_cast<double>(S::b) : 1.0 / (pi * static_cast<double>(S::b))};
    const double     y{static_cast<double>(S::units(x) * S::a) * c};
    const double     bound{0x1p-50 * __builtin_fabs(y)};
    Out              out{};
    const bool       decided{q::detail::pi_cast_double<f>(x, out)};
    output<Out>("pi_cast_fp");
    put(std::int64_t{f.Pi == 1}), put(static_cast<std::int64_t>(S::units(x) * S::a)), put(static_cast<std::int64_t>(S::b));
    put(y), put(bound), put(decided, out), std::cout << '\n';
  }
}

// pi_arc_core  pi_arc_core::run<W> of asin (Fn 0), acos (1), atan (2) or atan2 (3) into a unit of factor N/D·π, with Amp
//              and Down as pi_arc_facts takes them: y and x as held (y = 0/1 but for atan2), N, D, Amp, Down, W, and
//              exact(), or "- -" and the approximation (evaluate runs the core only where exact() has no answer).
template <std::uint64_t N, std::uint64_t D>
struct arc_unit
{
  static constexpr int amp{std::max(std::bit_width(D) - std::bit_width(N) + 1, 0)};
  static constexpr int down{std::max(std::bit_width(N) - std::bit_width(D), 0)};
};
template <int Fn, std::uint64_t N, std::uint64_t D>
void pi_arc_core_lines(const wide_rational<1>& y, const wide_rational<1>& x)
{
  using U = arc_unit<N, D>;
  engine::pi_arc_core<static_cast<engine::arc_fn>(Fn), 1, 64, U::amp, U::down, 64> core{};
  core.Y = y, core.X = x, core.N = N, core.D = D;
  const auto one = [&]<int P>()
  {
    std::cout << "pi_arc_core", put(std::int64_t{Fn}), put(y.Num), put(y.Den), put(x.Num), put(x.Den);
    put(static_cast<std::int64_t>(N)), put(static_cast<std::int64_t>(D)), put(std::int64_t{U::amp});
    put(std::int64_t{U::down}), put(std::int64_t{P});
    if (const auto e{core.exact()})
      put(static_cast<wide_sint<4>>(e->Num)), put(static_cast<wide_sint<4>>(e->Den));
    else
    {
      const auto a{core.template run<P>()};
      std::cout << " - -", put(static_cast<wide_sint<6>>(a.Value)), put(static_cast<std::int64_t>(a.Scale));
      put(static_cast<wide_sint<2>>(wide_uint<1>{a.Error}));
    }
    std::cout << '\n';
  };
  one.template operator()<16>(), one.template operator()<40>(), one.template operator()<64>();
  one.template operator()<200>();
}
template <std::uint64_t N, std::uint64_t D>
void pi_arc_unit_cores(int n)
{
  using R = wide_rational<1>;
  const auto r = [](std::int64_t a, std::int64_t b) { return R{wide_sint<1>{a}, wide_sint<1>{b}}; };
  for (const R x : {r(-1, 1), r(-1, 2), r(0, 1), r(1, 2), r(1, 1), r(2, 4), r(-3, 3)}) // Niven's values, held unreduced too
    pi_arc_core_lines<0, N, D>(r(0, 1), x), pi_arc_core_lines<1, N, D>(r(0, 1), x);
  for (const R x : {r(0, 1), r(1, 1), r(-1, 1), r(2, 2), r(-3, 3), r(1, 3)})
    pi_arc_core_lines<2, N, D>(r(0, 1), x);
  for (const R y : {r(0, 1), r(1, 1), r(-1, 1), r(2, 3)})
    for (const R x : {r(0, 1), r(1, 1), r(-1, 1), r(4, 6), r(-2, 3), r(1, 2)})
      pi_arc_core_lines<3, N, D>(y, x);
  while (n-- > 0)
  {
    const R a{arcsin_fraction()};
    pi_arc_core_lines<0, N, D>(r(0, 1), a), pi_arc_core_lines<1, N, D>(r(0, 1), a);
    pi_arc_core_lines<2, N, D>(r(0, 1), atan_fraction());
    pi_arc_core_lines<3, N, D>(atan_fraction(), atan_fraction());
  }
}

// pi_arc_path  the integer path's slot of asin (Fn 0), acos (1), atan (2) or atan2 (3) of In… into C (a π unit), as
//              pi_arc_core_of builds it: Amp, Down, N, D, near, the start and deep precisions, y and x as held (y = 0/1
//              but for atan2), input_bits of y and of x (0 and near but for atan2), the slot. Special inputs first.
template <int Fn>
using arc_entry = std::conditional_t<
  Fn == 0, q::math::detail::entry::asin_fn,
  std::conditional_t<Fn == 1, q::math::detail::entry::acos_fn,
                     std::conditional_t<Fn == 2, q::math::detail::entry::atan_fn, q::math::detail::entry::atan2_fn>>>;
template <int Fn, class C, class InY, class InX>
void pi_arc_paths(int n, std::initializer_list<std::pair<InY, InX>> special = {})
{
  using NO = typename C::rep;
  using P  = q::detail::pi_arc_facts<arc_entry<Fn>, C>;
  constexpr int W{engine::start_bits<NO>};
  const auto    one = [&](const InY& yi, const InX& xi)
  {
    const auto core{[&]
                    {
                      if constexpr (Fn == 3)
                        return q::detail::pi_arc_core_of<arc_entry<Fn>, C>(yi, xi);
                      else
                        return q::detail::pi_arc_core_of<arc_entry<Fn>, C>(xi);
                    }()};
    using core_t = std::remove_cvref_t<decltype(core)>;
    constexpr int near{Fn == 3 ? engine::input_bits<InY> + engine::input_bits<InX> : engine::input_bits<InX>};
    using J = wide_sint<4>;
    output<NO>("pi_arc_path");
    put(std::int64_t{Fn}), put(std::int64_t{P::amp}), put(std::int64_t{P::down}), put(static_cast<std::int64_t>(P::n));
    put(static_cast<std::int64_t>(P::d)), put(std::int64_t{near}), put(std::int64_t{W});
    put(std::int64_t{engine::deep_bits<core_t, W>});
    if constexpr (Fn == 3)
      put(static_cast<J>(core.Y.Num)), put(static_cast<J>(core.Y.Den));
    else
      put(std::int64_t{0}), put(std::int64_t{1});
    put(static_cast<J>(core.X.Num)), put(static_cast<J>(core.X.Den));
    put(std::int64_t{Fn == 3 ? engine::input_bits<InY> : 0}), put(std::int64_t{Fn == 3 ? engine::input_bits<InX> : near});
    put(value_index<std::int64_t>(engine::evaluate<NO, W>(core))), std::cout << '\n';
  };
  for (const auto& [yi, xi] : special)
    one(yi, xi);
  while (n-- > 0)
    one(random_num<InY>(), random_num<InX>());
}

// pi_arc_dd   pi_arc_pair of the same, as Z with the sets' errors: Fn, N, D, both readings, the value and the bound of
//             each set in the unit ("- - -" where it has no bound), the slot.
template <int Fn, class C, class InY, class InX>
void pi_arc_pairs(int n)
{
  using NO = typename C::rep;
  using P  = q::detail::pi_arc_facts<arc_entry<Fn>, C>;
  while (n-- > 0)
  {
    constexpr auto F{static_cast<engine::arc_fn>(Fn)};
    using K    = q::detail::pi_arc_kernel<F>;
    using unit = q::detail::pi_arc_bits<K, std::bit_width(P::d) - std::bit_width(P::n)>;
    const InY     yi{random_num<InY>()};
    const InX     xi{random_num<InX>()};
    const ddk::dd y{engine::dd_read(yi)}, x{engine::dd_read(xi)};
    NO            out{};
    bool          decided;
    if constexpr (Fn == 3)
      decided = q::detail::pi_arc_pair<F, P::n, P::d>(out, yi, xi);
    else
      decided = q::detail::pi_arc_pair<F, P::n, P::d>(out, xi);
    output<NO>("pi_arc_dd");
    if constexpr (Fn <= 1)
      root_frame<NO>(engine::lean_first<NO, unit>, ddk::kernels<ddk::lean>::asin_err(),
                     ddk::kernels<ddk::full>::asin_err());
    else
      root_frame<NO>(engine::lean_first<NO, unit>, ddk::kernels<ddk::lean>::atan_err(),
                     ddk::kernels<ddk::full>::atan_err());
    put(std::int64_t{Fn}), put(static_cast<std::int64_t>(P::n)), put(static_cast<std::int64_t>(P::d));
    if constexpr (Fn == 3)
      reading(yi);
    else
      reading(xi);
    reading(xi);
    const auto one = [&]<class Set>(Set)
    {
      double  bound;
      ddk::dd v;
      if constexpr (Fn == 3)
      {
        v = Set::atan2(y, x, bound);
        bound += engine::dd_input_rel<InY> + engine::dd_input_rel<InX>;
      }
      else
      {
        v = K::template dd_value<Set>(x, bound);
        if constexpr (engine::dd_input_rel<InX> != 0)
          bound += engine::dd_input_rel<InX> * __builtin_fabs(x.Hi) * K::slope(x.Hi, v.Hi);
      }
      constexpr ddk::dd c{q::detail::pi_arc_scale<P::n, P::d>};
      const ddk::dd     w{ddk::mul(v, c)};
      bound = bound * c.Hi * (1 + 0x1p-50) + 0x1p-100 * __builtin_fabs(w.Hi);
      if (bound < 1e300) // (no NaN either)
        put(w.Hi), put(w.Lo), put(bound);
      else
        std::cout << " - - -";
    };
    one(ddk::lean{}), one(ddk::full{});
    if (decided)
      put(static_cast<wide_sint<4>>(value_index<wide_sint<2>>(out)));
    else
      std::cout << " -";
    std::cout << '\n';
  }
}

// pi_arc_fp    pi_arc_double onto C's number of asin (Fn 0), acos (1), atan (2) or atan2 (3): the full kernel's size and
//              constants (asin_k: Rel, AcosRel, 0, 0; atan_k: Rel, Abs, Atan2Rel, Atan2Abs), N, D, the readings of y and
//              x (x twice but for atan2), the radian value and bound, the slot.
template <int Fn, class C, class InY, class InX>
void pi_arc_attempts(int n, std::initializer_list<std::pair<InY, InX>> special = {})
{
  using NO = typename C::rep;
  using P  = q::detail::pi_arc_facts<arc_entry<Fn>, C>;
  using A  = std::conditional_t<Fn <= 1, fpk::asin_k<fpk::full_bits>, fpk::atan_k<fpk::full_bits>>;
  constexpr double c{static_cast<double>(P::d) / (static_cast<double>(P::n) * fpk::pi_double)};
  const auto       one = [&](const InY& yi, const InX& xi)
  {
    const double y{engine::input_double(yi)}, x{engine::input_double(xi)};
    double       bound{0}, v{0};
    NO           out{};
    bool         decided;
    if constexpr (Fn == 3)
    {
      v = A::atan2(y, x, bound);
      bound += engine::input_rel<InY> + engine::input_rel<InX>;
      decided = q::detail::pi_arc_double<engine::arc_fn::atan2>(c, out, yi, xi);
    }
    else
    {
      if constexpr (Fn == 0)
        v = A::asin(x, bound);
      else if constexpr (Fn == 1)
        v = A::acos(x, bound);
      else
        v = A::atan(x, bound);
      if constexpr (!engine::fp_exact_input<InX>)
        bound += engine::input_rel<InX> * __builtin_fabs(x)
                   * q::detail::pi_arc_kernel<static_cast<engine::arc_fn>(Fn)>::slope(x, v);
      decided = q::detail::pi_arc_double<static_cast<engine::arc_fn>(Fn)>(c, out, xi);
    }
    output<NO>("pi_arc_fp");
    put(std::int64_t{Fn}), put(std::int64_t{A::N});
    if constexpr (Fn <= 1)
      put(A::Rel), put(A::AcosRel), put(0.0), put(0.0);
    else
      put(A::Rel), put(A::Abs), put(A::Atan2Rel), put(A::Atan2Abs);
    put(static_cast<std::int64_t>(P::n)), put(static_cast<std::int64_t>(P::d));
    if constexpr (Fn == 3)
      reading(yi);
    else
      reading(xi);
    reading(xi);
    put(v), put(bound), put(decided, out), std::cout << '\n';
  };
  for (const auto& [yi, xi] : special)
    one(yi, xi);
  while (n-- > 0)
    one(random_num<InY>(), random_num<InX>());
}

void pi_arcs()
{
  pi_arc_unit_cores<1, 180>(30);        // a degree
  pi_arc_unit_cores<2, 1>(30);          // a turn
  pi_arc_unit_cores<1, 200>(15);        // a gon
  pi_arc_unit_cores<2000000000, 1>(15); // 10⁹ turns
  using unit_x = id<"[-1..1] 1/4">;     // Niven's values often
  using fine_x = id<"[-1..1] 1/1048576">;
  using wide_x = id<"[-1000..1000] 1/1024">;
  using deg_s  = id<"[-90..90] 1/4096 [deg] round_half_even|clamp">;
  using deg_c  = id<"[0..180] 1/1048576 [deg] round_floor|clamp">;
  using deg_2  = id<"[-180..180] 1/65536 [deg] round_ceil|clamp">;
  using tr_s   = id<"[-0.25..0.25] 1/1048576 [tr] round_half_away|clamp">;
  using gon_c  = id<"[0..200] 1/1000 [gon] round_half_even|clamp">;
  using gtr_s  = id<"[-1/2147483648..1/2147483648] 1/1208925819614629174706176 [Gtr] round_half_even|clamp">;
  using sp1    = std::initializer_list<std::pair<unit_x, unit_x>>;
  const sp1 niven{{unit_x{0}, unit_x{-1}}, {unit_x{0}, unit_x{0}}, {unit_x{0}, unit_x{1}}};
  pi_arc_paths<0, deg_s, unit_x, unit_x>(60, niven), pi_arc_paths<1, deg_c, unit_x, unit_x>(60, niven);
  pi_arc_paths<0, tr_s, fine_x, fine_x>(80), pi_arc_paths<1, gon_c, fine_x, fine_x>(80);
  pi_arc_paths<2, tr_s, wide_x, wide_x>(80), pi_arc_paths<2, gtr_s, wide_x, wide_x>(60);
  pi_arc_paths<2, deg_s, unit_x, unit_x>(30, niven);
  pi_arc_paths<3, deg_2, unit_x, unit_x>(80, niven), pi_arc_paths<3, deg_2, wide_x, wide_x>(80);
  pi_arc_attempts<0, deg_s, fine_x, fine_x>(200), pi_arc_attempts<1, deg_c, fine_x, fine_x>(200);
  pi_arc_attempts<0, tr_s, unit_x, unit_x>(40, niven), pi_arc_attempts<1, gon_c, fine_x, fine_x>(200);
  pi_arc_attempts<2, tr_s, wide_x, wide_x>(200), pi_arc_attempts<2, gtr_s, wide_x, wide_x>(200);
  pi_arc_attempts<3, deg_2, wide_x, wide_x>(300), pi_arc_attempts<3, deg_2, unit_x, unit_x>(60, niven);
  // Inputs that are no doubles, and outputs past the double's.
  using third_x = id<"[-1..1] 1/3000">;
  using deci_x  = id<"[-1000..1000] 1/1000000000000000">;
  using pico_x  = id<"[-1000..1000] 1/1000000000000">; // (the double tier's: an index below 2^53)
  using bits_x  = id<"[-1..1] 1/1152921504606846976">;
  pi_arc_attempts<0, deg_s, third_x, third_x>(150), pi_arc_attempts<1, gon_c, third_x, third_x>(150);
  pi_arc_attempts<2, tr_s, pico_x, pico_x>(150), pi_arc_attempts<3, deg_2, pico_x, third_x>(150);
  using deg_s46 = id<"[-90..90] 1/70368744177664 [deg] round_half_even|clamp">;
  using deg_c15 = id<"[0..180] 1/1000000000000000 [deg] round_floor|clamp">;
  using deg_280 = id<"[-180..180] 1/1208925819614629174706176 [deg] round_ceil|clamp">;
  using tr_s60  = id<"[-0.25..0.25] 1/1152921504606846976 [tr] round_half_away|clamp">;
  using gon_c20 = id<"[0..200] 1/100000000000000000000 [gon] round_half_even|clamp">;
  pi_arc_pairs<0, deg_s46, fine_x, fine_x>(150), pi_arc_pairs<1, deg_c15, bits_x, bits_x>(150);
  pi_arc_pairs<0, tr_s60, bits_x, bits_x>(150), pi_arc_pairs<1, gon_c20, third_x, third_x>(150);
  pi_arc_pairs<2, tr_s60, wide_x, wide_x>(150), pi_arc_pairs<2, deg_s46, deci_x, deci_x>(150);
  pi_arc_pairs<3, deg_280, wide_x, wide_x>(150), pi_arc_pairs<3, deg_280, deci_x, third_x>(150);
}

void pi_functions()
{
  pi_cores(60);
  pi_trig_paths<false, id<"[-1..1] 1/1024 round_floor|clamp">, id<"[-1000..1000] 1/4">, 1, 180>(150);
  pi_trig_paths<true, id<"[-1..1] 1/65536 round_half_even|clamp">, id<"[-1000..1000] 1/100">, 1, 180>(150);
  pi_trig_paths<false, id<"[-1..1] 1/1024 round_ceil|clamp">, id<"[-4..4] 1/4096">, 2, 1>(150);
  pi_trig_paths<true, id<"[-1..1] 1/1048576 round_half_away|clamp">, id<"[-1000000..1000000] 1/1000">, 1, 180>(100);
  pi_cast_paths<true, id<"[-8..8] 1/1048576 round_half_even|clamp">, id<"[-360..360] 1/4">, 1, 180>(150);
  pi_cast_paths<false, id<"[-1000..1000] 1/1024 round_floor|clamp">, id<"[-4..4] 1/4096">, 1, 1>(150);
  pi_trig_attempts<false, id<"[-1..1] 1/1048576 round_half_even|clamp">, id<"[-1000..1000] 1/4 [deg]">>(300);
  pi_trig_attempts<true, id<"[-1..1] 1/1099511627776 round_floor|clamp">, id<"[-1000..1000] 1/100 [deg]">>(300);
  pi_trig_attempts<true, id<"[-1..1] 1/1024 round_ceil|clamp">, id<"[-360..360] [deg]">>(200);
  pi_trig_pairs<false, id<"[-1..1] 0x1p-50 round_half_away|clamp">, id<"[0..1) 0x1p-50 [tr]">>(120);
  pi_trig_pairs<true, id<"[-1..1] 0x1p-60 round_floor|clamp">, id<"[-1000..1000] 1/1000 [deg]">>(120);
  pi_trig_pairs<false, id<"[-1/2..1/2] 0x1p-52 round_toward_zero|clamp">, id<"[-1000..1000] 1/4 [deg]">>(120);
  pi_trig_pairs<true, id<"[-1..1] 1/1000000000000000000000000 round_half_even|clamp">, id<"[-400..400] 1/1000000000 [gon]">>(120);
  pi_tan_paths<id<"[-512..512] 1/4096 round_half_away|clamp">, id<"[-89.75..89.75] 1/4 [deg]">, true>(150);
  pi_tan_paths<id<"[-8..8] 1/1048576 round_half_even|clamp">, id<"[-80..80] 1/64 [deg]">, true>(150);
  pi_tan_paths<id<"[-512..512] 1/65536 round_floor|clamp">, id<"[-3..3] 1/1002 [tr]">>(150);
  pi_tan_paths<id<"[-4..4] 1/1000 round_half_away|clamp">, id<"[-700.25..700.25] 1/2 [deg]">>(100);
  pi_tan_paths<id<"[-1024..1024] 1/4096 round_ceil|clamp">, id<"[-99.9..99.9] 1/10 [gon]">>(100);
  pi_tan_paths<id<"[-512..512] 1/4096 round_half_even|clamp">, id<"[-100.2..100.05] 1/4 [deg]">>(-1); // poles 0.05° off
  pi_tan_attempts<id<"[-512..512] 1/1048576 round_half_even|clamp">, id<"[-89.75..89.75] 1/4 [deg]">>(300);
  pi_tan_attempts<id<"[-8..8] 1/1073741824 round_ceil|clamp">, id<"[-80..80] 1/64 [deg]">>(300);
  pi_tan_attempts<id<"[-32..32] 1/1048576 round_floor|clamp">, id<"[-0.234375..0.234375] 1/4096 [tr]">>(300);
  pi_tan_attempts<id<"[-1024..1024] 1/4096 round_half_even|clamp">, id<"[-99.9..99.9] 1/10 [gon]">>(200);
  pi_tan_attempts<id<"[-4..4] 1/1000 round_half_away|clamp">, id<"[-700.25..700.25] 1/2 [deg]">>(200);
  // a notch of 2^-43: the bound's 2^-50·|t| is a few percent of it
  pi_tan_attempts<id<"[-4..4] 1/8796093022208 round_half_even|clamp">, id<"[-75..75] 1/64 [deg]">>(1000);
  pi_cast_attempts<id<"[-8..8] 1/1048576 round_half_even|clamp">, id<"[-360..360] 1/4 [deg]">, si::radian>(300);
  pi_cast_attempts<id<"[-1000..1000] 1/1024 round_floor|clamp">, id<"[-8..8] 1/4096 [rad]">, si::degree>(300);
  pi_tan_pairs<id<"[-512..512] 1/4503599627370496 round_half_even|clamp">, id<"[-89.75..89.75] 1/4 [deg]">>(200);
  pi_tan_pairs<id<"[-8..8] 1/1152921504606846976 round_ceil|clamp">, id<"[-80..80] 1/1048576 [deg]">>(200);
  pi_tan_pairs<id<"[-100000..100000] 1/1000000000000000000 round_floor|clamp">,
               id<"[-89.999..89.999] 1/1000 [deg]">>(200);
  pi_tan_pairs<id<"[-4..4] 1/1208925819614629174706176 round_half_away|clamp">, id<"[-3..3] 1/1002 [tr]">>(200);
  pi_tan_pairs<id<"[-1000000000000..1000000000000] 1/16 round_half_even|clamp">,
               id<"[-99.99999..99.99999] 1/100000 [gon]">>(200);
  pi_cast_pairs<id<"[-8..8] 1/4503599627370496 round_half_even|clamp">,
                id<"[-360..360] 1/1048576 [deg]">, si::radian>(200);
  pi_cast_pairs<id<"[-8..8] 1/1000000000000000000000000 round_ceil|clamp">,
                id<"[-360..360] 1/1000 [deg]">, si::radian>(200);
  pi_cast_pairs<id<"[-1000..1000] 1/1152921504606846976 round_floor|clamp">,
                id<"[-8..8] 1/1099511627776 [rad]">, si::degree>(200);
}

void arcsines()
{
  coefs("lean_asin", ddk::lean_asin_c);
  for (std::size_t k = 0; k < ddk::consts<ddk::dd>::AsinStep.size(); ++k)
    std::cout << "asin_step", put(static_cast<std::int64_t>(k)), put(static_cast<std::int64_t>(ddk::consts<ddk::dd>::AsinStep[k])), std::cout << '\n';
  entry("pi_step", 0, ddk::consts<ddk::dd>::PiStep);
  dd_arcs<ddk::lean>(0, 500), dd_arcs<ddk::full>(1, 500);
  []<int... I>(std::integer_sequence<int, I...>) { (fit("asin", fpk::minimax::asin_fit<2 + I>), ...); }(
    std::make_integer_sequence<int, fpk::minimax::asin_max - 1>{});
  asin_cores<16, 17, 40, 64, 200>(150);
  []<int... T>(std::integer_sequence<int, T...>) { (asins<11 + T>(40), ...); }(std::make_integer_sequence<int, fpk::full_bits - 10>{});
  asin_attempts<0, id<"[-2..2] 1/4294967296 round_half_even|clamp">, id<"[-1..1] 1/1000">>(300);
  asin_attempts<0, id<"[-2..2] 1/1099511627776 round_ceil|clamp">, id<"[-1..1] 1/1048576">>(300);
  asin_attempts<0, id<"[-1..1] 1/1024 round_floor|clamp">, id<"[-1..1] 1/3">>(100);
  asin_attempts<1, id<"[0..4] 1/4294967296 round_half_away|clamp">, id<"[-1..1] 1/1000">>(300);
  asin_attempts<1, id<"[-4..4] 1/1099511627776 round_floor|clamp">, id<"[-1..1] 1/1048576">>(300);
  asin_attempts<1, id<"[0..4] 1/1024 round_ceil|clamp">, id<"[-1..1] 1/7">>(100);
  asin_paths<0, id<"[-2..2] 1/1024 round_floor|clamp">, id<"[-1..1] 1/1000">>(120);
  asin_paths<0, id<"[-2..2] 1/65536 round_half_even|clamp">, id<"[-1..1] 1/1048576">>(120);
  asin_paths<1, id<"[0..4] 1/1024 round_ceil|clamp">, id<"[-1..1] 1/1000">>(120);
  asin_paths<1, id<"[-4..4] 1/65536 round_half_away|clamp">, id<"[-1..1] 1/3">>(120);
  asin_paths<0, id<"[-2..2] 1/1024 round_toward_zero|clamp">, id<"[-1..1] 1/1000000000000000000000000000000">>(60);
  asin_paths<1, id<"[0..4] 1/1024 round_floor|clamp">, id<"[-1..1] 1/1000000000000000000000000000000">>(60);
  asin_dd_attempts<0, id<"[-2..2] 1/1000000000000000 round_floor|clamp">, id<"[-1..1] 1/1000">>(150);
  // where the quick kernels go first
  asin_dd_attempts<0, id<"[-2..2] 1/4294967296 round_floor|clamp">, id<"[-1..1] 1/65536">>(100);
  asin_dd_attempts<0, id<"[-1..1] 1/1099511627776 round_ceil|clamp">, id<"[-1..1] 1/1048576">>(100);
  asin_dd_attempts<1, id<"[0..4] 1/4294967296 round_half_away|clamp">, id<"[-1..1] 1/65536">>(100);
  asin_dd_attempts<1, id<"[0..3] 1/10000000000 round_floor|clamp">, id<"[-1..1] 1/1048576">>(100);
  ahyp_dd_attempts<id<"[-50..50] 1/4294967296 round_floor|clamp">, 0, id<"[-1000000..1000000] 1/1024">>(100);
  ahyp_dd_attempts<id<"[-3..3] 1/10000000000 round_half_even|clamp">, 0, id<"[-100..100] 1/1048576">>(100);
  ahyp_dd_attempts<id<"[0..50] 1/4294967296 round_ceil|clamp">, 1, id<"[1..1000000] 1/1024">>(100);
  ahyp_dd_attempts<id<"[0..3] 1/10000000000 round_half_away|clamp">, 1, id<"[1..100] 1/1048576">>(100);
  ahyp_dd_attempts<id<"[-50..50] 1/4294967296 round_floor|clamp">, 2, id<"[-65535/65536..65535/65536] 1/65536">>(100);
  ahyp_dd_attempts<id<"[-3..3] 1/10000000000 round_ceil|clamp">, 2, id<"[-65535/65536..65535/65536] 1/65536">>(100);
  pow_dd_attempts<id<"[0..1000] 1/4294967296 round_floor|clamp">, id<"[1/1024..100] 1/1024">, id<"[-5..5] 1/64">>(150);
  pow_dd_attempts<id<"[0..100000] 1/1048576 round_half_away|clamp">, id<"[1/4..4] 1/65536">, id<"[-20..20] 1/1024">>(150);
  pow_dd_attempts<id<"[0..1000] 1/4294967296 round_ceil|clamp">, id<"[1/4..16] 1/4">, id<"[-4..4] 1/2">>(100); // many exact
  asin_dd_attempts<0, id<"[-1..1] 1/1208925819614629174706176 round_ceil|clamp">, id<"[-1..1] 1/1208925819614629174706176">>(150);
  asin_dd_attempts<0, id<"[-2..2] 1/1000000000000000 round_half_even|clamp">, id<"[-1..1] 1/1024">>(100);
  asin_dd_attempts<1, id<"[0..4] 1/1000000000000000 round_half_away|clamp">, id<"[-1..1] 1/1000">>(150);
  asin_dd_attempts<1, id<"[-4..4] 1/1208925819614629174706176 round_floor|clamp">, id<"[-1..1] 1/1208925819614629174706176">>(150);
  asin_dd_attempts<1, id<"[0..4] 1/1000000000000000 round_ceil|clamp">, id<"[-1..1] 1/1024">>(100);
}

// terms: series_terms, the length of a series' sum at scale S, for every S of 18 to 317 and some larger ones.
template <engine::series Kind, int From, int... I>
void terms(std::integer_sequence<int, I...>)
{
  ((std::cout << "terms", put(static_cast<std::int64_t>(Kind)), put(std::int64_t{From + I}),
    put(std::int64_t{engine::series_terms<Kind, From + I>}), std::cout << '\n'), ...);
}
template <engine::series... Kind>
void all_terms()
{
  (terms<Kind, 18>(std::make_integer_sequence<int, 300>{}), ...);
  (terms<Kind, 1200>(std::make_integer_sequence<int, 12>{}), ...);
}

// ga_exp: ga_exp_core at precision W for a scalar part a, |a| ≤ AMax (none for 0), and one part yⱼ, |yⱼ| ≤ YMax, for
// each square in Sq: the scalar part of e^x, then the coefficient of each blade.
template <int AMax, int YMax, auto Sq, int... W>
void ga_exp_cores(int n)
{
  namespace ga = q::detail::gaexp;
  constexpr std::size_t N    {Sq.size()};
  constexpr bool        HasA {AMax > 0};
  constexpr int         MagA {std::max(1, static_cast<int>(std::bit_width(static_cast<unsigned>(AMax))))};
  constexpr int         MagY {static_cast<int>(std::bit_width(static_cast<unsigned>(YMax)))};
  constexpr int         MagL {MagY + static_cast<int>(std::bit_width(N)) + 1};
  constexpr int         KE   {HasA ? static_cast<int>(AMax * 1.4427) + 3 : 2};
  constexpr auto        plus {std::ranges::count(Sq, 1)};
  constexpr int         H    {plus > 0 ? static_cast<int>(__builtin_sqrt(static_cast<double>(plus)) * YMax * 1.4427) + 3 : 2};
  const auto part = [](int most)
  {
    const auto den{static_cast<std::int64_t>(rng() >> (24 + below(40))) + 1};
    const auto x  {(2 * unit01() - 1) * std::ldexp(most, -(below(3) == 0 ? below(40) : 0))};
    return below(12) == 0 ? wide_rational<1>{wide_sint<1>{0}, wide_sint<1>{1}}
                          : wide_rational<1>{wide_sint<1>{static_cast<std::int64_t>(x * static_cast<double>(den))}, wide_sint<1>{den}};
  };
  const auto put_ratio = [](const auto& v) { put(v.Num); put(v.Den); };
  while (n-- > 0)
  {
    using core = ga::ga_exp_core<1, N, Sq, HasA, MagA, MagY, MagL, KE, H>;
    core c{};
    c.A = HasA ? part(AMax) : wide_rational<1>{wide_sint<1>{0}, wide_sint<1>{1}};
    for (auto& y : c.Y)
      y = part(YMax);
    c.Part   = static_cast<std::size_t>(below(static_cast<int>(N)));
    c.Scalar = below(2) == 0;
    c.Sign   = below(2) == 0 ? 1 : -1;
    const auto one = [&]<int P>()
    {
      const auto a{c.template run<P>()};
      std::cout << "ga_exp";
      for (const std::int64_t i : {std::int64_t{MagY}, std::int64_t{MagL}, std::int64_t{KE}, std::int64_t{H}, std::int64_t{HasA}})
        put(i);
      put_ratio(c.A);
      put_ratio(c.z_exact());
      put(std::int64_t{c.Scalar});
      put_ratio(c.Y[c.Part]);
      for (const std::int64_t i : {std::int64_t{c.Sign}, std::int64_t{P}})
        put(i);
      put(a.Value);
      put(std::int64_t{a.Scale});
      put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    (one.template operator()<W>(), ...);
  }
}

// ga_root, ga_logc: ga_sqrt_core and ga_log_core at precision W for s, |s| ≤ SMax, and yⱼ, |yⱼ| ≤ YMax, over
// denominators up to 2^Den, for each square in Sq: G, s, q = s² + z, z, whether it is the principal value,
// whether it is the scalar part, y, its sign, W; the result. Only inputs in the function's domain, and results that are
// not "unresolved".
template <int SMax, int YMax, int Den, auto Sq, int... W>
void ga_log_cores(int n)
{
  namespace ga = q::detail::gaexp;
  constexpr std::size_t N        {Sq.size()};
  constexpr bool        Principal{N == 1 && Sq[0] < 0};
  constexpr int         Ms       {static_cast<int>(std::bit_width(static_cast<unsigned>(SMax)))};
  constexpr int         Mb       {static_cast<int>(std::bit_width(static_cast<unsigned>(YMax)))};
  constexpr int         Rs       {Den + 1};
  constexpr int         Rz       {2 * Rs * static_cast<int>(N)};
  constexpr int         G        {Mb + Rs + Rz + 2 * Rs + Rz + 2 * Ms + 24}; // log_facts::G
  const auto part = [](int most)
  {
    const auto den{(std::int64_t{1} << below(Den)) + below(3)};
    const auto x  {below(8) == 0 ? 0.0 : (2 * unit01() - 1) * most};
    return wide_rational<1>{wide_sint<1>{static_cast<std::int64_t>(x * static_cast<double>(den))}, wide_sint<1>{den}};
  };
  const auto put_ratio = [](const auto& v) { put(v.Num); put(v.Den); };
  while (n > 0)
  {
    using log_core  = ga::ga_log_core<1, N, Sq, G, Mb, Principal>;
    using sqrt_core = ga::ga_sqrt_core<1, N, Sq, G, Mb, Principal>;
    log_core c{};
    c.A = part(SMax);
    for (auto& y : c.Y)
      y = part(YMax);
    c.Part   = static_cast<std::size_t>(below(static_cast<int>(N)));
    c.Scalar = below(3) == 0;
    c.Sign   = below(2) == 0 ? 1 : -1;
    const auto q{c.q_exact()};
    const auto z{c.z_exact()};
    const bool z0       {z.Num.is_zero()};
    const bool principal{Principal && z0 && c.A.Num.negative()};
    if (q.Num.negative() || q.Num.is_zero() || ((z0 || z.Num.negative()) && c.A.Num.negative() && !principal))
      continue;
    --n;
    const auto line = [&](const char* name, const auto& a, int P, bool pr)
    {
      if (a.Error == ~std::uint64_t{0})
        return;
      std::cout << name;
      put(std::int64_t{G});
      put_ratio(c.A), put_ratio(q), put_ratio(z);
      put(std::int64_t{pr}), put(std::int64_t{c.Scalar});
      put_ratio(c.Y[c.Part]);
      put(std::int64_t{c.Sign}), put(std::int64_t{P});
      put(a.Value), put(std::int64_t{a.Scale}), put(static_cast<std::int64_t>(a.Error));
      std::cout << '\n';
    };
    const auto one = [&]<int P>()
    {
      if (!principal || !c.Scalar) // (the scalar part of √(-r) is 0, by exact())
        line("ga_root", sqrt_core{{c.A, c.Y, c.Scalar, c.Part, c.Sign}}.template run<P>(), P, principal);
      if (c.Scalar || !z0 || principal) // (y/s at z = 0, by exact())
        line("ga_logc", c.template run<P>(), P, principal && !c.Scalar);
    };
    (one.template operator()<W>(), ...);
  }
}

int main(int argc, char** argv)
{
  rng.seed(argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 1);
  constants(), tables(), operations(200);
  dd_trig<ddk::lean>(0, ddk::lean_trig::Abs, 500), dd_trig<ddk::full>(1, ddk::full_trig::Abs, 500);
  quick_kernels(4000), quick_powers(400), exact_doubles(300);
  {
    using one = std::array<signed char, 1>;
    using two = std::array<signed char, 2>;
    ga_fp<53, true, false, false, one{-1}>(150), ga_fp<40, false, true, false, one{-1}>(100);
    ga_fp<53, true, false, false, one{1}>(150), ga_fp<30, false, true, false, one{1}>(100);
    ga_fp<45, true, false, false, one{0}>(60);
    ga_fp<53, true, false, false, two{-1, -1}>(150), ga_fp<35, true, true, true, two{-1, -1}>(150);
    ga_fp<53, true, false, false, two{1, 1}>(100);
    ga_fp<53, false, false, false, std::array<signed char, 4>{-1, 1, 0, -1}>(150);
    ga_fp<25, true, true, true, std::array<signed char, 3>{1, 1, -1}>(100);
    ga_pairs<ddk::lean>(40), ga_pairs<ddk::full>(40);
    ga_passes<id<"[-2..2] 1/64">, id<"[-3..3] 1/1024">, id<"[-600..600] 1/1048576 clamp">>(60);
    ga_passes<id<"[-1..1] 1/10">, id<"[-5..5] 1/1000">, id<"[-1000..1000] 1/1000000000 round_floor | clamp">>(60);
    ga_passes<id<"[-1..1] 1/1073741824">, id<"[-1..1] 1/3">,
              id<"[-16..16] 1/2199023255552 wrap | round_half_even">>(60);
    ga_pair_passes<id<"[-2..2] 1/64">, id<"[-3..3] 1/1024">, id<"[-600..600] 1/2251799813685248 clamp">>(15, 15);
    ga_pair_passes<id<"[-1..1] 1/10">, id<"[-5..5] 1/1000">,
                   id<"[-1000..1000] 1/100000000000000000000 round_floor | clamp">>(15, 15);
    ga_pair_passes<id<"[-1..1] 1/1073741824">, id<"[-1..1] 1/3">,
                   id<"[-1..1] 1/4951760157141521099596496896 clamp">>(25, 250);
    ga_pair_passes<id<"[-1..1] 1/3">, id<"[-1..1] 1/1073741824">,
                   id<"[-1..1] 1/4951760157141521099596496896 clamp">>(0, 250);
    ga_pair_passes<id<"[-1..1] 1/10">, id<"[-3..3] 1/1000">, id<"[-1..1] 1/147573952589676412928 clamp">>(25, 25);
  }
  ga_quick<false, 1>(100), ga_quick<false, 2>(200), ga_quick<false, 3>(300);
  ga_quick<true, 1>(200), ga_quick<true, 2>(200), ga_quick<true, 3>(300);
  ga_logs<1>(400), ga_logs<2>(300), ga_logs<3>(300);
  std::cout << "ga_log_bounds";
  put(gaexp::quick_log_bounds::Scalar), put(gaexp::quick_log_bounds::Blade);
  put(gaexp::quick_sqrt_rel<1>), put(gaexp::quick_sqrt_rel<2>), put(gaexp::quick_sqrt_rel<12>);
  std::cout << '\n';
  [&]<double... Lam>()
  {
    (ga_bounds<false, 1, Lam>(), ...), (ga_bounds<false, 2, Lam>(), ...);
    (ga_bounds<true, 1, Lam>(), ...), (ga_bounds<true, 3, Lam>(), ...);
  }.template operator()<0.0, 1.0, 7.0, 0x1p10>();
  dd_exp<ddk::lean>(0, ddk::lean_exp::Rel, 0, 500), dd_exp<ddk::full>(1, ddk::full_exp::Rel, ddk::full_exp::RelX, 500);
  dd_log<ddk::lean>(0, ddk::lean_log::Abs, ddk::lean_log::Per, 500);
  dd_log<ddk::full>(1, ddk::full_log::Abs, ddk::full_log::Per, 500);
  dd_hyp<ddk::lean>(0, ddk::lean_exp::Rel, 0, 300), dd_hyp<ddk::full>(1, ddk::full_exp::Rel, ddk::full_exp::RelX, 300);
  decisions<round_toward_zero>(200), decisions<round_half_away>(200), decisions<round_floor>(200);
  decisions<round_ceil>(200), decisions<round_half_even>(200);
  // Every target from the coarsest output's to the full kernels'.
  []<int... T>(std::integer_sequence<int, T...>) { (trig<11 + T>(40), ...), (exps<11 + T>(20), ...), (logs<11 + T>(20), ...), (exps_logs_base<11 + T>(20), ...), (hyperbolics<11 + T>(T > 44 ? 60 : 10), ...); }(
   
    std::make_integer_sequence<int, fpk::full_bits - 10>{});
  inputs<id<"[-1000..1000] 1/1000">>(200), inputs<id<"[-30..30] 3/7">>(200), inputs<id<"[0..1] 1/1000000007">>(200);
  cores<1, 16, 17, 40, 64, 144, 208>(30), cores<21, 16, 33, 64, 100, 256>(30);
  results<id<"[-1..1] 1/16 round_floor">>(40), results<id<"[-1..1] 1/1000 round_half_away">>(40);
  results<id<"[-2..2] 1/1099511627776 round_ceil">>(40), results<id<"[0..3/8] 3/1024 round_half_even|clamp">>(40);
  exp_cores<10, 2, 16, 40, 64, 1200>(40), exp_cores<10, 20, 16, 33, 144>(40);
  exp_results<id<"[0..1] 1/1024 round_ceil|clamp">, id<"[-600..600] 1/8">>(100);
  exp_results<id<"[0..1] 1/1024 round_ceil|clamp">, id<"[-200..0] 1/8">>(100);
  level_sums<16, 24, 64, 130>(150);
  log_cores<66, 16, 17, 40, 64, 144>(60), log_cores<130, 16, 64, 300>(60);
  log_results<id<"[-50..50] 1/1024 round_ceil">, id<"[1/1048576..2] 1/1048576">>(100);
  log_results<id<"[-60..60] 3/1000 round_floor">, id<"[1..1000000] 1/10">>(100);
  log_results<id<"[-50..50] 2 round_half_even">, id<"[1/1000..1001/1000] 1/1000">>(100);
  log_results_near_one<id<"[-50..50] 1/1024 round_ceil">>(20);
  log_results_near_one<id<"[-50..50] 1/1024 round_floor">>(20);
  dd_inputs<id<"[-4..4] 1/1024">>(50), dd_inputs<id<"[-1000000..1000000] 1/1000">>(200);
  dd_inputs<id<"[-3000000..3000000] 3/1000000000007">>(200), dd_inputs<id<"[-1..1] 1/1152921504606846976">>(100);
  dd_inputs<id<"[-1..1] 1/1208925819614629174706176">>(100), dd_inputs<id<"[-1..1] 1/1000000000000000000000000">>(200);
  dd_inputs<id<"[-100..100] <1000>">>(200), dd_inputs<id<"[0..100000000000000000007/1000000000000] 100000000000000000007/1000000000000000000000000">>(100);
  using engine::fp_sin, engine::fp_cos, engine::fp_exp, engine::fp_log;
  dd_attempts<0, fp_sin, id<"[-1..1] 1/1099511627776 round_ceil">>(20);
  dd_attempts<1, fp_cos, id<"[-1..1] 1/1000000000000000 round_half_away">>(20);
  dd_attempts<0, fp_sin, id<"[-1..1] 1/4503599627370496 round_half_even">, id<"[-4..4] 1/1048576">>(200);
  dd_attempts<1, fp_cos, id<"[-1/2..1/2] 1/144115188075855872 round_floor|clamp">, id<"[-4..4] 1/1048576">>(200);
  dd_attempts<1, fp_cos, id<"[-1..1] 1/1125899906842624 round_toward_zero">, id<"[-1000..1000] 1/4096">>(200);
  dd_attempts<0, fp_sin, id<"[-1000..1000] 1/100000000000000 round_ceil">, id<"[-100..100] 1/1099511627776">>(200);
  dd_attempts<0, fp_sin, id<"[-1/2..1/2] 1/1208925819614629174706176 round_floor|clamp">>(20);
  dd_attempts<1, fp_cos, id<"[-2..2] 1/1000000000000000000000000 round_half_even">>(20);
  dd_attempts<2, fp_exp, id<"[0..1000000] 1/1099511627776 round_half_away|clamp">>(20);
  // The quick kernels, and values past an end by more than the range check's slack, which a clamp decides.
  dd_attempts<2, fp_exp, id<"[0..60] 1/4503599627370496 round_half_even">, id<"[-4..4] 1/1048576">>(200);
  dd_attempts<2, fp_exp, id<"[1/2..2] 1/4503599627370496 round_floor|clamp">, id<"[-4..4] 1/1048576">>(200);
  dd_attempts<2, fp_exp, id<"[0..5] 1/1000000000000000 round_ceil|clamp">, id<"[-300..300] 1/1024">>(200);
  dd_attempts<0, fp_sin, id<"[-1/2..1/4] 1/4503599627370496 round_half_away|clamp">, id<"[-4..4] 1/1048576">>(200);
  // Outputs that hold every value of the input's range: no range check.
  dd_attempts<2, fp_exp, id<"[0..60] 1/4503599627370496 round_half_away">, id<"[-4..4] 1/1125899906842624">>(200);
  dd_attempts<2, fp_exp, id<"[1..8] 1/1125899906842624 round_floor">, id<"[0..2] 1/1048576">>(200);
  dd_attempts<2, fp_exp, id<"[0..1000000] 1/1099511627776 round_half_even|clamp">, id<"[-700..700] 1/1024">>(200);
  // Next to asin(1/2), where the kernel's high part passes the end and its low part does not.
  dd_attempts<0, fp_sin, id<"[-1/2..1/2] 1/4503599627370496 round_half_even|clamp">, id<"[1072/2048..1073/2048] 1/1073741824">>(300);
  dd_attempts<1, fp_cos, id<"[1/4..1/2] 1/1208925819614629174706176 round_toward_zero|clamp">, id<"[-4..4] 1/1000">>(100);
  dd_attempts<3, fp_log, id<"[-1/8..1/8] 1/1000000000000000 round_half_even|clamp">, id<"[1/1000..20] 1/1000">>(100);
  atan_dd_attempts<id<"[-2..2] 1/4503599627370496 round_half_even">, id<"[-4..4] 1/1048576">>(200);
  atan_dd_attempts<id<"[-1..1/2] 1/1152921504606846976 round_floor|clamp">, id<"[-1000..1000] 1/1048576">>(200);
  atan_dd_attempts<id<"[-2..2] 1/1000000000000000 round_ceil">, id<"[-1..1] 1/1125899906842624">>(200);
  atan_dd_attempts<id<"[-2..2] 1/18014398509481984 round_half_away">,
                   id<"[-1099511627776..1099511627776] 1/4096">>(200);
  atan_dd_attempts<id<"[-2..2] 1/4503599627370496 round_half_even">, id<"[-1/64..1/64] 1/1152921504606846976">>(200);
  dd_attempts<2, fp_exp, id<"[0..1000] 1/10000000000000 round_ceil">>(20);
  dd_attempts<2, fp_exp, id<"[0..1000000] 1/1000000000000000000 round_floor|clamp">>(20);
  dd_attempts<3, fp_log, id<"[-50..50] 1/1099511627776 round_half_even">>(20);
  dd_attempts<3, fp_log, id<"[-50..50] 1/10000000000000000 round_toward_zero">>(20);
  dd_attempts<3, fp_log, id<"[-1..2] 1/1208925819614629174706176 round_ceil|clamp">>(20);
  using engine::fp_exp2, engine::fp_log2, engine::fp_log10;
  dd_attempts<4, fp_exp2, id<"[0..1000000] 1/1099511627776 round_floor|clamp">>(20);
  dd_attempts<4, fp_exp2, id<"[0..1000000] 1/1000000000000000000 round_half_away|clamp">>(20);
  dd_attempts<5, fp_log2, id<"[-64..64] 1/1099511627776 round_ceil">>(20);
  dd_attempts<5, fp_log2, id<"[-64..64] 1/1000000000000000000000000 round_half_even">>(20);
  dd_attempts<6, fp_log10, id<"[-20..20] 1/10000000000000000 round_half_away">>(20);
  dd_attempts<6, fp_log10, id<"[-20..20] 1/1208925819614629174706176 round_toward_zero">>(20);
  using engine::fp_sinh, engine::fp_cosh, engine::fp_tanh;
  dd_attempts_signed<7, fp_sinh, id<"[-100000..100000] 1/1099511627776 round_ceil">>(20);
  dd_attempts_signed<7, fp_sinh, id<"[-1..1] 1/1208925819614629174706176 round_floor|clamp">>(20);
  dd_attempts_signed<8, fp_cosh, id<"[0..100000] 1/1000000000000000000 round_half_away|clamp">>(20);
  dd_attempts_signed<8, fp_cosh, id<"[0..20] 1/1000000000000000000000000 round_half_even|clamp">>(20);
  dd_attempts_signed<9, fp_tanh, id<"[-1..1] 1/1099511627776 round_toward_zero">>(20);
  dd_attempts_signed<9, fp_tanh, id<"[-2..2] 1/1000000000000000000000000 round_half_even">>(20);
  using squares = std::array<signed char, 1>;
  ga_exp_cores<0, 7, squares{-1}, 16, 40, 200>(60), ga_exp_cores<8, 7, squares{-1}, 16, 40>(60); // sin and cos
  ga_exp_cores<0, 3, squares{1}, 16, 60>(60), ga_exp_cores<20, 20, squares{1}, 16, 33>(60);      // sinh and cosh
  ga_exp_cores<2, 100, std::array<signed char, 3>{-1, -1, -1}, 16, 40>(60);
  ga_exp_cores<2, 5, std::array<signed char, 4>{1, -1, -1, 0}, 16, 40>(120);
  ga_log_cores<8, 7, 12, squares{-1}, 16, 40, 200>(80), ga_log_cores<100, 60, 12, squares{1}, 16, 40>(120);
  ga_log_cores<2, 3, 20, std::array<signed char, 3>{-1, -1, -1}, 16, 40>(100);
  ga_log_cores<6, 5, 12, std::array<signed char, 4>{1, -1, -1, 0}, 16, 40>(150);
  ga_exp_cores<350, 354, squares{1}, 16>(30), ga_exp_cores<700, 9, squares{-1}, 16>(20);         // near the largest double
  hyp_cores<10, 1, 16, 40, 64, 1200>(40), hyp_cores<10, 8, 16, 33, 144>(80), hyp_cores<10, 17, 16, 33, 144>(80);
  using engine::hyp;
  hyp_results<hyp::sinh, id<"[-60..60] 1/1000 round_floor|clamp">, id<"[-6..6] 1/1000">>(100);
  hyp_results<hyp::sinh, id<"[-1..1] 1/1024 round_ceil|clamp">, id<"[-600..600] 1/8">>(100);
  hyp_results<hyp::sinh, id<"[-1/4..1/2] 1/65536 round_toward_zero|clamp">, id<"[-1..1] 1/1048576">>(100);
  hyp_results<hyp::cosh, id<"[0..1000000] 1/10 round_half_away">, id<"[-13..13] 1/64">>(100);
  hyp_results<hyp::cosh, id<"[1..2] 1/1099511627776 round_ceil|clamp">, id<"[-1/1000..1/1000] 1/1048576000">>(100);
  hyp_results<hyp::tanh, id<"[-1..1] 1/1024 round_floor">, id<"[-200..200] 1/16">>(100);
  hyp_results<hyp::tanh, id<"[-1..1] 1/1000 round_half_even">, id<"[-3..3] 1/1000000">>(100);
  exact_logs(300);
  dd_attempts<3, fp_log, id<"[-60..60] 3/1000000000000000000000000 round_half_away">>(20);
  // the quick kernels' calls: a power of two as the notch, another, and a range that a result can miss
  using small  = id<"[1/64..8] 1/1048576">;
  using around = id<"[-4..4] 1/1048576">;
  dd_attempts<3, fp_log, id<"[-8..8] 0x1p-48 round_half_even">, small>(150), dd_attempts<3, fp_log, id<"[-1..1] 1/1000000000000000 round_floor|clamp">, small>(150);
  dd_attempts<4, fp_exp2, id<"[0..16] 0x1p-48 round_half_even">, around>(150), dd_attempts<4, fp_exp2, id<"[1/2..2] 1/1000000000000000 round_ceil|clamp">, around>(150);
  dd_attempts<4, fp_exp2, id<"[0..4] 0x1p-56 round_floor|clamp">, around>(150);
  dd_attempts<5, fp_log2, id<"[-8..8] 0x1p-48 round_half_even">, small>(150), dd_attempts<5, fp_log2, id<"[-1..1] 1/1000000000000000 round_floor|clamp">, small>(150);
  dd_attempts<6, fp_log10, id<"[-8..8] 0x1p-50 round_ceil">, small>(150), dd_attempts<6, fp_log10, id<"[-1/4..1/4] 1/1000000000000000 round_half_away|clamp">, small>(150);
  tan_dd_attempts<id<"[-64..64] 0x1p-46 round_half_even|clamp">, id<"[-1.5..1.5] 1/1048576">>(200);
  tan_dd_attempts<id<"[-2..2] 1/100000000000000 round_floor|clamp">, id<"[-1000..1000] 1/1048576">>(200);
  exp_results<id<"[0..60] 1/1000 round_floor|clamp">, id<"[-4..6] 1/1000">>(100);
  exp_results<id<"[0..1000000] 1/10 round_half_away">, id<"[-20..13] 1/64">>(100);
  tangents();
  powers();
  roots();
  inverse_hyperbolics();
  arctangents();
  arcsines();
  pi_functions();
  pi_arcs();
  using enum engine::series;
  all_terms<exp, sin, cos, sinh, cosh, log1p, atanh>();
}
