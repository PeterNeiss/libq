# Proofs

Lean 4 proofs that the math engine gives the same result in every build, and that its kernels keep their error bounds.
They are in progress: this table says what is proved and what is still assumed.

| Claim | State |
|---|---|
| The decision steps are right: where one decides, the slot is the one the true value rounds to | **proved** |
| Two builds store the same result | **proved from the three claims below**, which are its hypotheses (`Call.Proved`) |
| Each kernel of the fast tiers stays within its bound | **proved for `sin` and `cos` in `double`**, up to 2²⁰ and at every polynomial size; the others assumed |
| Each core of the integer path stays within its error | assumed |
| The integer path decides every result that a fast tier decides, so it does not guess there | assumed |

## Run it

```sh
proofs/check.sh
```

It checks the proofs, then compares the Lean definitions with the C++. It needs
[elan](https://github.com/leanprover/elan), Lean's version manager, and GCC 16 for the comparison. The first run
downloads about 2.5 GB into `proofs/.lake`, which git ignores; after that it takes about 15 seconds. `-DLIBQ_PROOFS=ON`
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
| `Libq/Trig.lean` | `trig_proved`, `inputDouble_err` | `reduce_quadrant`, `trig_k`, `fp_attempt`, `input_double` |

A `Build` rounds every operation to a nearest double, with any rule for ties, and fuses any set of products into the sums
after them (`-ffp-contract=fast`). The theorems hold for every `Build`.

## The definitions and the C++

The Lean definitions are written by hand. `cases.cpp` prints what the library's own functions give on random inputs, and
`Check.lean` computes each result again with the definitions that the proofs are about, on exact fractions: it has to be
the same to the last bit. It also checks that the code's constants are as large as the proofs need. So a change to a
decision step, to a kernel or to a bound in the C++ fails `check.sh` until the Lean side follows. This part is a test,
not a proof.

## What the proofs take for granted

- `wide_int` is an integer: its width holds every value.
- GCC keeps the build rules of [determinism.md](../docs/advanced/determinism.md).
- No overflow, infinity or NaN: a double has no largest exponent here. In the code those fail the decisions' tests.
- An exact result is stored correctly rounded (`store_exact`).
