// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// A 4-channel audio mixer on Q1.14 samples: gains in dB, an exact mix that clips once at the bus and counts its clips,
// peaks in dBFS, a reference level of our own, and test tones whose phases in turns are exact.

#include <iostream>

#include <q/id.hpp>
#include <q/id/io.hpp>
#include <q/id/formats.hpp>
#include <q/units/io.hpp>
#include <q/units/levels.hpp>
#include <q/units/math.hpp>

using namespace q;
using namespace q::formats;

namespace q::units
{
  inline constexpr auto turn = unit<"tr", 2_q * pi * si::radian>;
  inline constexpr auto FS   = base_unit<"FS", "amplitude">;  // full scale: a sample's peak
  inline constexpr auto clip = base_unit<"clip", "clipping">; // one clipped frame

  // dBFS, the level from full scale: 0 dBFS is 1 FS.
  inline constexpr origin_def full_scale_def{"full_scale", isq::field_level};
  inline constexpr auto       full_scale = defined_by<full_scale_def>;
  inline constexpr unit_def   dBFS_def{"dBFS", isq::field_level, {.origin = full_scale}};
  inline constexpr auto       dBFS = defined_by<dBFS_def>;
  template <>
  struct level_reference<&full_scale_def>
  {
    static constexpr auto        quantity = 1_q * FS;
    static constexpr grid_number coherent{1};
  };
} // namespace q::units

inline constexpr auto dB = isq::field_level[decibel]; // an amplitude's level

using sample = id<"[-1..1] 1/16384 [FS] round_half_away|clamp">; // Q1.14 in FS
static_assert(sizeof(sample) == 2);

using decibels    = id<"[-24..12] 1/2 [dB]{field_level} round_half_away">; // 0.5 dB steps, one byte
using linear_gain = id<"[0..4] 1/65536 round_half_away">;                  // 10^(L / 20 dB), at most 3.98

int main()
{
  // Vocals hot, drums normal, bass quiet, pad ducked.
  const decibels level[4] = {decibels{2.5, dB}, decibels{0.0, dB}, decibels{-6.0, dB}, decibels{-12.0, dB}};
  linear_gain    gain[4];
  for (int ch = 0; ch < 4; ++ch)
    gain[ch] = to_linear<linear_gain>(level[ch]);

  // 16 frames of four sines. The phase is exact; sin rounds onto 2^-14, and mul<sample> rounds the scaled sample.
  constexpr std::size_t N{16};
  using frame     = id<key{grid{0, N - 1}}>;
  using seconds   = id<quantity_key<si::second, id<key{grid{{0, 1}, per<N>}}>>>;
  using cycles    = id<key{grid{{0, 1}, per<N>}}>;
  using turns     = id<"[-1..1] 1/24 [tr]">;
  using amplitude = id<"(0..1] 1/1024 [FS] round_half_away">;

  constexpr auto  tone{1_q * si::hertz}; // one cycle over the 1 s buffer
  constexpr turns offsets[4] = {
    turns{0, turn},
    0.125_q * turn,  // +π/4
    "-1/6"_q * turn, // -π/3
    -0.25_q * turn,  // -π/2
  };
  constexpr amplitude amplitudes[4] = {0.9_q * FS, 0.7_q * FS, 0.6_q * FS, 0.4_q * FS};

  sample channels[4][N];
  for (frame i : values<frame>)
  {
    const seconds t = (i / std::cw<N>) * si::second;
    const cycles  c = tone * t; // Hz · s is a plain number
    for (int ch = 0; ch < 4; ++ch)
    {
      const auto a{c * turn + offsets[ch]};
      channels[ch][i] = mul<sample>(amplitudes[ch], math::sin<per<(1 << 14)>>(a));
    }
  }

  // The mix is exact: each product and the sum widen their grids. The store onto the bus clips, and on_clamp counts.
  id<quantity_key<clip, clamp_counter<1'000'000>>> clip_events{0, clip};
  const auto fs{[](const sample& x) { return x.numerical_value_in(FS); }};
  std::cout << "frame  c0, c1, c2, c3 and the mix, in FS\n";
  for (frame i : values<frame>)
  {
    auto mix{(gain[0] * channels[0][i]) + (gain[1] * channels[1][i]) + (gain[2] * channels[2][i])
             + (gain[3] * channels[3][i])};
    sample bus{0, FS};
    bus.on_clamp([&](auto&, auto) { ++clip_events; }) = mix;

    std::cout << i << (i < 10 ? "      " : "     ") << fs(channels[0][i]) << "   " << fs(channels[1][i]) << "   "
              << fs(channels[2][i]) << "   " << fs(channels[3][i]) << "   " << fs(bus) << "\n";
  }
  std::cout << "\nclip events:     " << clip_events << "\n";

  // Each channel's peak: 20·lg of the amplitude over full scale, rounded once.
  using dbfs = id<"[-70..0] 1/10 [dBFS] @full_scale round_half_away">;
  std::cout << "peaks:           ";
  for (int ch = 0; ch < 4; ++ch)
    std::cout << to_level<dbfs>(amplitudes[ch]) << (ch < 3 ? ", " : "\n");

  if (clip_events != 10_q * clip || gain[2] != "32846/65536"_q
      || to_level<dbfs>(amplitudes[0]) != dbfs{"-0.9"_q, dBFS})
    return 1;
  return 0;
}
