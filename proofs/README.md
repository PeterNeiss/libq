# Proofs

Lean 4 proofs that the math engine gives the same result in every build, and that its kernels keep their error bounds.
They are in progress: this table says what is proved and what is still assumed.

| Claim | `sin`, `cos`, `exp`, `log` | other functions |
|---|---|---|
| The decision steps are right: where one decides, the slot is the one the true value rounds to | **proved** | **proved** |
| The kernel of the `double` tier stays within its bound, in every build | **proved**, for arguments up to 2²⁰ (`exp`: 700; `log`: from 2⁻⁶⁴ to 2⁶⁴) and at every polynomial size | assumed |
| The integer path's core stays within its error, at every precision | **proved** (`log`: up to 2¹⁴ bits) | assumed |
| The integer path decides every result that the `double` tier decides, so it does not guess there | **proved** | assumed |
| The kernels of the double-double tier stay within their bounds | assumed | assumed |
| Two builds store the same result | **proved** for outputs that the double-double tier does not take | proved from the claims above, as hypotheses (`Call.Proved`) |

The double-double tier takes outputs that need more than 36 bits for their largest value and their notch together. The
proofs (`trig_determinism`, `exp_determinism`, `log_determinism`) are about angles in radians, inputs whose numerator and
denominator fit 64 bits, and outputs whose grid passes through 0. `log`'s table has 16 guard bits at every precision, so
its error does not stay within the stated one without end; outputs of this kind need at most a few hundred bits.

## Run it

```sh
proofs/check.sh
```

It checks the proofs, then compares the Lean definitions with the C++. It needs
[elan](https://github.com/leanprover/elan), Lean's version manager, and GCC 16 for the comparison. The first run
downloads about 2.5 GB into `proofs/.lake`, which git ignores; after that it takes about 25 seconds (three minutes when all proofs are built again). `-DLIBQ_PROOFS=ON`
runs it as the ctest `libq.tests.proofs`. A `sorry`, any warning, or an axiom besides Lean's three standard ones fails it.

## What is where

| File | Proves | C++ |
|---|---|---|
| `Libq/Round.lean` | the five rounding modes and where each is constant; `roundedDiv_eq` | `rounds_away`, `classify_remainder`, `rounded_div` |
| `Libq/Decide.lean` | `decide_sound`, `decideFast_sound`, `fastIndex_eq_exactIndex` | `decide`, `decide_fast`, `fast_index`, `exact_index`, `store` |
| `Libq/Float.lean` | doubles, the rounding error, what a build may change (`Build`), and that such a build exists | the build rules of [determinism.md](../docs/advanced/determinism.md) |
| `Libq/FpDecide.lean` | `fpDecide_sound`, `ddDecide_sound` | `fp_decide`, `dd_decide`, `decided_past_end` |
| `Libq/Determinism.lean` | `escalate_correct`, `determinism` | `escalate`, `evaluate`, `slot_of`, `tiers` |
| `Libq/Taylor.lean` | the error of the Taylor sums of sin and cos; π/2 to 2⁻¹⁰⁹ | `sin_trunc`, `cos_trunc`, `half_pi_res` |
| `Libq/Horner.lean` | `horner_err` | `horner`, `horner_error` |
| `Libq/Trig.lean` | `trig_bound` | `reduce_quadrant`, `trig_k` |
| `Libq/Pi.lean` | `piQ_err`: π within one unit at every precision | `inverse_series`, `pi_q`, `two_over_pi_q` |
| `Libq/Fixed.lean` | `trigCore_holds` | `series_coef`, `series_terms`, `horner`, `sin_series`, `cos_series`, `trig_core` |
| `Libq/OneInput.lean` | `one_input`, `inputDouble_err`: what every function of one input shares | `fp_attempt`, `input_double`, `start_bits`, `precision_cap`, `deep_bits` |
| `Libq/SinCos.lean` | `trig_determinism` | `sin_fn`, `cos_fn` |
| `Libq/Ln2.lean` | `ln2Q_err`: ln 2 within one unit at every precision | `ln2_q`, `log2e_q`, `ln2_res` |
| `Libq/Poly.lean`, `Fits.lean` | `nonnegOn_sound`: a certificate for polynomials on an interval | `minimax.hpp`: each fit's error is proved again |
| `Libq/ExpKernel.lean`, `Exp.lean` | `exp_kernel`, `expCore_spec` | `exp_k`, `exp_core`, `exp_fixed` |
| `Libq/ExpCall.lean` | `exp_determinism` | `exp_fn`, `deep_scaled` |
| `Libq/LogKernel.lean`, `LogCore.lean` | `logValue_err`, `logCore_holds` | `log_k::value`, `log_table`, `log_series`, `log_exact`, `log_core` |
| `Libq/LogCall.lean` | `log_determinism` | `log_fn` |

A `Build` rounds every operation to a nearest double, with any rule for ties, and fuses any set of products into the sums
after them (`-ffp-contract=fast`). The theorems hold for every `Build`.

## The definitions and the C++

The Lean definitions are written by hand. `cases.cpp` prints what the library's own functions give on random inputs, and
`Check.lean` computes each result again with the definitions that the proofs are about, on exact fractions: it has to be
the same to the last bit. It also compares the constants and the fits' coefficients themselves, since a last bit of those
rarely changes a result, and checks that the code's bounds are as large as the proofs need. So a change to a
decision step, to a kernel or to a bound in the C++ fails `check.sh` until the Lean side follows. This part is a test,
not a proof.

## What the proofs take for granted

- `wide_int` is an integer: its width holds every value.
- GCC keeps the build rules of [determinism.md](../docs/advanced/determinism.md).
- No overflow, infinity or NaN: a double has no largest exponent here. In the code those fail the decisions' tests.
- An exact result is stored correctly rounded (`store_exact`).
