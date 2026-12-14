// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Results of the library's own functions on random inputs, one case per line, for Check.lean to compute again with the
// definitions that the proofs are about. check.sh builds and runs it. Doubles print as their bits.
#include <q/math.hpp>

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

std::mt19937_64 rng;

double unit() { return std::ldexp(static_cast<double>(rng() >> 11), -53); } // in [0, 1)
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

// The output: its mode, notch p/q, first and last index, and policy (0 clamp, 1 wrap, 2 report).
template <class Out>
void output(char tag)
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
  const double notch{static_cast<double>(notch_of<Out>)}, v{lo + (hi - lo) * (1.1 * unit() - 0.05)};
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
    double       h{value<Out>()}, l{std::ldexp(h * (2 * unit() - 1), -54 - below(8))};
    double       bound{std::ldexp(notch, -1 - below(60))};
    if (rng() % 2) // about the margin away from a boundary, where the margin alone decides
    {
      h     = std::nearbyint(h / notch * 2) * notch / 2;
      l     = (2 * unit() - 1) * 3 * margin * notch;
      bound = std::ldexp(notch, -70);
    }
    const ddk::dd v{ddk::fast_two_sum(h, l)};
    Out           r{};
    const bool    decided{engine::dd_decide<Out>(v, bound, r)};
    const ddk::dd t{engine::dyadic_notch<Out> ? ddk::dd{v.Hi * s.Hi, v.Lo * s.Hi} : ddk::mul(v, s)};
    output<Out>('D');
    for (const double d : {lo, hi, margin, 1.5 * s.Hi, bound, t.Hi, t.Lo})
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
}

// T: the double tier's sin (shift 0) and cos (1) at the target T, with its sizes, constants and bound.
template <int T>
void trig(int n)
{
  using K = fpk::trig_k<T>;
  while (n-- > 0)
  {
    double x{(2 * unit() - 1) * std::ldexp(1.0, 20 - below(40))};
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

int main(int argc, char** argv)
{
  rng.seed(argc > 1 ? std::strtoull(argv[1], nullptr, 10) : 1);
  decisions<round_toward_zero>(200), decisions<round_half_away>(200), decisions<round_floor>(200);
  decisions<round_ceil>(200), decisions<round_half_even>(200);
  // Every target from the coarsest output's to the full kernels'.
  []<int... T>(std::integer_sequence<int, T...>) { (trig<11 + T>(40), ...); }(
    std::make_integer_sequence<int, fpk::full_bits - 10>{});
  inputs<id<"[-1000..1000] 1/1000">>(200), inputs<id<"[-30..30] 3/7">>(200), inputs<id<"[0..1] 1/1000000007">>(200);
}
