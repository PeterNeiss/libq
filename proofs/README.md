# Proofs

Lean 4 proofs that the math engine gives the same result in every build, and that its kernels keep their error bounds.

They cover every function that rounds a number: the roots and `hypot`, the trigonometric, exponential and hyperbolic
functions, the logarithms, the powers, and all their inverses. They also cover the functions of angles in degrees or
turns, `value_cast` across π, and the sum of two levels.

Of `exp`, `log` and `sqrt` of multivectors whose parts anticommute they cover every step: in the quick passes, in the
two slower fast tiers of `exp`, and in the integer paths, each part stays within the bound that the code computes for
it. What the slower fast tiers of `exp` decide is shown to be the correctly rounded part. Not joined into one theorem
is that two builds store the same multivector; random inputs against MPFR test that.

| Claim | Proved |
|---|---|
| The decision steps are right: where one decides, the slot is the one the true value rounds to | yes |
| The kernels of the `double` tier stay within their bounds, in every build | at every polynomial size |
| The quick, the lean and the full kernels of the double-double tier stay within their bounds, in every build | yes |
| The integer path stays within its error | at every precision; up to 2¹⁴ bits for the logarithms, the inverse hyperbolics and the powers, 8000 for the arctangents, 4096 for `asin` and `acos` |
| The integer path decides every result that a fast tier decides, so it does not guess there | yes |
| **Two builds store the same result** | yes, over the ranges [below](#what-the-theorems-cover) |

## Run it

```sh
proofs/check.sh
```

It checks the proofs, and then compares the Lean definitions with the C++. It needs
[elan](https://github.com/leanprover/elan), Lean's version manager, and GCC 16. The first run downloads about 2.5 GB
into `proofs/.lake`, which git ignores; after that it takes about six minutes, or a quarter of an hour on six cores
when all proofs are built again. `-DLIBQ_PROOFS=ON` runs it as the ctest `libq.tests.proofs`. A `sorry`, any warning, or
an axiom besides Lean's three standard ones fails it.

**The definitions and the C++.** The Lean definitions are written by hand, so a test connects them with the code.
`cases.cpp` prints what the library's own functions give on random inputs, and `Check.lean` computes each result
again, on exact fractions: it has to be the same to the last bit. The tables of the double-double tier, the constants
and the coefficients are compared one by one, and the code's bounds have to be as large as the proofs need. So a
change to a decision step, a kernel or a bound in the C++ fails `check.sh` until the Lean side follows.

**What the proofs take for granted:**

- `wide_int` is an integer: its width holds every value.
- GCC keeps the build rules of [determinism.md](../docs/advanced/determinism.md#the-build-rules).
- No overflow, infinity or NaN: a double has no largest exponent here. In the code those fail the decisions' tests.
- An exact result is stored correctly rounded (`store_exact`, `store_double`).

## What the theorems cover

A `Build` rounds every operation to a nearest double, with any rule for ties, rounds a square root once, and fuses any
set of products into the sums after them (`-ffp-contract=fast`). The theorems hold for every `Build`.

| Function | Theorem | Arguments |
|---|---|---|
| `sin`, `cos`; `tan` | `trig_determinism`; `quickTan_determinism` | up to 2²⁰ |
| `exp`; `exp2` | `exp_determinism`; `exp2_determinism` | up to 700; up to 1000 |
| `log`; `log2`, `log10` | `log_determinism`; `logB_determinism` | from 2⁻⁶⁴ to 2⁶⁴, every input of 64 bits |
| `pow`; `pow_base` | `pow_determinism`; `powBase_determinism` | a base from 2⁻⁶⁴ to 2⁶⁴ and an exponent up to 2⁶⁴, every input of 64 bits; an exponent up to 1000 |
| `sinh`, `cosh`; `tanh` | `hyp_determinism`; `tanh_determinism` | up to 700; up to 300 |
| `asinh`; `acosh`; `atanh` | `asinh_determinism`; `acosh_determinism`; `atanh_determinism` | up to 2⁶⁴; up to 2⁶⁴; all of (−1, 1) |
| `sqrt`, `cbrt`, `hypot` | `sqrt_determinism`, `cbrt_determinism`, `hypot_determinism` | 0 and from 2⁻²⁵⁶ to 2⁴⁰⁰, every input of 64 bits |
| `sqrt` in integers | `exactSqrt_determinism` | wherever the code takes that path |
| `atan`, `atan2` | `atan_determinism`, `atan2_determinism` | any on the double tier (an x of `atan2` 0 or from 2⁻⁶⁴); 0 or from 2⁻²⁵⁶ to 2³⁸⁰ on the double-double tier |
| `asin`, `acos` | `arc_determinism` | all of [−1, 1] on the double tier; 0 or from 2⁻²⁵⁶ on the double-double tier |
| `sin`, `cos` across π; `tan`; `value_cast` | `piTrig_determinism`; `piTan_determinism`; `piCast_determinism` | t = x·n/d half turns with a denominator of at most 2¹⁰³² (2²⁰⁴⁸ for `tan`, of an angle at least 2^-KMax from every pole); on the fast tiers every input that reduces in int64 |
| `asin`, `acos`, `atan`, `atan2` into (n/d)·π | `piArcsin_determinism`, `piAtan_determinism`, `piAtan2_determinism` | as in radians, for n and d below 2⁵³ and d/n below 2⁴⁰, with up to 4096 bits on the integer path |

That is as far as the fast tiers go. `units::power_sum` has none, so there only the integer path is in question:
`lgSumCore_holds` proves it within its error for levels up to 2900 dB apart.

- **Outputs**: every grid through 0 that a fast tier takes, up to 94 bits for an index and 256 for the notch.
- **Inputs**: what the tiers read: doubles, fractions of 64 bits, and indices of up to 126 bits on a notch of up to 256.

A call that no tier answers takes the integer path in every build, so there is nothing to prove (`untiered`): `pow` of
0 or with |e·ln b| past 745, `pow_base` of a base past 64 bits.

## What is where

| File | Proves | C++ |
|---|---|---|
| `Libq/Round.lean` | the five rounding modes and where each is constant; `roundedDiv_eq` | `rounds_away`, `classify_remainder`, `rounded_div` |
| `Libq/Decide.lean` | `decide_sound`, `decideFast_sound`, `fastIndex_eq_exactIndex` | `decide`, `decide_fast`, `fast_index`, `exact_index`, `store` |
| `Libq/Tri.lean` | the tactic `tri`: linear arithmetic with the triangle inequality and the sizes of U and η, for proofs about rounding errors | |
| `Libq/Float.lean` | doubles, the rounding error, what a build may change (`Build`), and that such a build exists | the build rules of [determinism.md](../docs/advanced/determinism.md) |
| `Libq/FpDecide.lean` | `fpDecide_sound`, `ddDecide_sound`, `partsDecide_sound` | `fp_decide`, `dd_decide`, `dd_decide_parts`, `decided_past_end` |
| `Libq/Determinism.lean` | `escalate_correct`, `determinism` | `escalate`, `evaluate`, `slot_of`, `tiers` |
| `Libq/Taylor.lean` | the error of the Taylor sums of sin and cos; π/2 to 2⁻¹⁰⁹ | `sin_trunc`, `cos_trunc`, `half_pi_res` |
| `Libq/Horner.lean` | `horner_err` | `horner`, `horner_error` |
| `Libq/Trig.lean` | `trig_bound` | `reduce_quadrant`, `trig_k` |
| `Libq/Pi.lean` | `piQ_err`: π within one unit at every precision | `inverse_series`, `pi_q`, `two_over_pi_q` |
| `Libq/Fixed.lean` | `trigCore_holds` | `series_coef`, `series_terms`, `horner`, `sin_series`, `cos_series`, `trig_core` |
| `Libq/OneInput.lean` | `inputDouble_err`, `decide_of_fp`: what every function of one input shares | `fp_attempt`, `input_double`, `start_bits`, `precision_cap`, `deep_bits` |
| `Libq/SinCos.lean` | `trig_determinism` | `sin_fn`, `cos_fn` |
| `Libq/Ln2.lean` | `ln2Q_err`: ln 2 within one unit at every precision | `ln2_q`, `log2e_q`, `ln2_res` |
| `Libq/Poly.lean`, `Fits.lean` | `nonnegOn_sound`: a certificate for polynomials on an interval | `minimax.hpp`: each fit's error is proved again |
| `Libq/ExpKernel.lean`, `Exp.lean` | `exp_kernel`, `expCore_spec` | `exp_k`, `exp_core`, `exp_fixed` |
| `Libq/ExpCall.lean` | `exp_determinism` | `exp_fn`, `deep_scaled` |
| `Libq/LogKernel.lean`, `LogCore.lean` | `logValue_err`, `logCore_holds` | `log_k::value`, `log_table`, `log_series`, `log_exact`, `log_core` |
| `Libq/LogCall.lean` | `log_determinism` | `log_fn` |
| `Libq/DD.lean`, `DDSteps.lean` | `twoSum_spec`, `fastTwoSum_spec`, `twoProd_spec`: these lose nothing; the errors of the other operations | `two_sum`, `fast_two_sum`, `two_prod`, `add`, `add_dominant`, `mul`, `sqr`, `div`, `scale` |
| `Libq/DDTables.lean` | every table entry within 2⁻¹⁰⁴ of its value | `of_fixed`, `consts` |
| `Libq/DDReduce.lean` | `ddReduce_err` | `reduce` |
| `Libq/DDTrig.lean`, `DDTrigFull.lean` | `leanTrig_err`, `fullTrig_err` | `trig_reduce`, `lean::sincos`, `full::sincos` |
| `Libq/QuickTrig.lean` | `quickTrigParts_err`, `quickTrig_err`: the kernel that leaves its sum in parts, and as a pair | `quick_sincos`, `quick_rotate`, `quick_trig` |
| `Libq/QuickExp.lean` | `quickExp_all`: its value as a pair, and its parts; `quickExpOf_parts` | `quick_exp_value` |
| `Libq/QuickAtan.lean` | `quickAtanTable_near`, `quickAtanIndex_near`: the points and their choice; `quickAtanParts_err`, `quickAtan_err` | `quick_atan_table`, `quick_atan_value` |
| `Libq/QuickLog.lean` | `quickLogTable_near`, `quickLogRest`: the table, and the reduced argument that is a double; `quickLogParts_err` | `quick_log_table`, `quick_log_value` |
| `Libq/QuickLogB.lean`, `Exp2Call.lean`, `QuickTan.lean` | the quick kernels of `log2` and `log10`, `exp2`, and `tan`, and the calls with them; `quickExp2_all` is in `QuickExp.lean`; `exp2_known`: what the code takes as exact is the integer path's result | `quick_logb_value`, `quick_exp2_value`, `quick_tan_value` |
| `Libq/QuickAHyp.lean` | `quickAsinh_near`, `quickAcosh_near`, `quickAtanh_near`: a logarithm whose argument's error goes into its rest; `QuickUse.answer`: what the calls of these share | `quick_log_of`, `quick_ahyp_value`, `quick_atanh_value` |
| `Libq/QuickArc.lean` | `quick_step_angle`: the angle from the first bits of x² and 1 − x²; `quickArc_near` | `quick_asin_steps`, `quick_arc_value` |
| `Libq/QuickPow.lean` | `quickPowRest_err`: the exponent less its steps of ln 2/4096; `quickPow_near` | `quick_pow_value` |
| `Libq/LgSum.lean` | `lgSumCore_holds` | `lg_sum_core` |
| `Libq/DDExp.lean` | `leanExp_err`, `fullExp_err` | `exp_reduce`, `lean::exp_value`, `full::exp_value` |
| `Libq/DDLog.lean` | `leanLog_err`, `fullLog_err` | `log_reduce`, `lean::log_of`, `full::log_of` |
| `Libq/DDRead.lean`, `DDDecide.lean` | `ddRead_near`; `decide_of_dd`: the integer path decides where `dd_decide` does; `quickTry_input`: a low part past the last place; `ddPast_sound`: a value past an end | `dd_of`, `dd_read`, `dd_decide` |
| `Libq/Tiers.lean`, `ExpLike.lean` | `every_tier`, `one_input`, `one_input_at`: all tiers of a function together, and what similar functions share; `one_input_quick`: with a quick kernel; `quick_answer`, `parts_answer`, `past_answer` | `fp_attempt`, `dd_attempt`, `tiers` |
| `Libq/Exp2.lean` | `exp2_determinism` | `exp_k::exp2`, `kernels::exp2`, `exp2_core` |
| `Libq/Hyperbolic.lean` | the double kernels of `sinh` (both forms), `cosh` and `tanh` | `exp_k::sinh`, `cosh`, `tanh` |
| `Libq/HypCore.lean` | `hypCore_spec`, `tanhCore_spec` | `hyp_core` |
| `Libq/GaExpCore.lean` | `gaExpCore_holds`: each part of `exp` of a multivector, `e^a (C + S y)` | `ga_exp_core`, `approx_within` |
| `Libq/GaExpDouble.lean`, `GaExpDoubleKernel.lean`, `GaExpDoubleMany.lean`, `GaExpDoubleCall.lean` | `gaPartD_proved`: each part of `exp` of a multivector in `double`, within the bound computed for it; `gaPass_decides`: what the tier decides is correct | `shared_values`, `fp_pass` |
| `Libq/GaExpPair.lean`, `GaExpPairKernel.lean`, `GaExpPairMany.lean`, `GaExpPairCall.lean` | `gaPartP_proved`, `gaPairPass_decides`: the same in double-double, with both sets of kernels | `shared_dd_values`, `dd_pass` |
| `Libq/GaExpQuick.lean` | `gaQuick_near`, `gaQuick_scaled`, `gaQuick_one`: the parts of the quick pass; `quickSquares_near`, `gaQuickRoot_near`: λ and 1/λ as pairs | `quick_values_of`, `quick_blade`, `quick_squares`, `sqrt_inv`, `quick_bounds` |
| `Libq/GaLogQuick.lean` | `gaLogScalar_near`, `gaLogAngle_near`, `gaLogBlade_near`: the parts of log; `gaRoots_near`, `gaSqrt_near`: those of sqrt | `quick_logs_of`, `quick_roots_of`, `quick_log_bounds`, `quick_sqrt_rel` |
| `Libq/GaRootCore.lean` | `gaRootCore_holds`: each part of `sqrt` of a multivector, at every precision | `ga_sqrt_core` |
| `Libq/GaLogCore.lean` | `gaLogScalar_holds`, `gaLogBlade_holds`: each part of `log` of a multivector; `gaLogPrincipal_holds`: the principal value | `ga_log_core` |
| `Libq/DDHyp.lean` | `ddHyp_err`, `ddTanh_err`, `ddAnswer_far` | `kernels::sinh`, `cosh`, `tanh` |
| `Libq/HypCall.lean` | `hyp_determinism`, `tanh_determinism` | `sinh_fn`, `cosh_fn`, `tanh_fn` |
| `Libq/Tan.lean` | `tan_quot`, `tan_move`; `tanQuotient_spec`: the integer path's quotient, or its stand-in | `tan_quotient`, `trig_core` for tan |
| `Libq/TanDouble.lean`, `TanDD.lean` | `tan_double`, `ddTan_result`: the bounds hold where a tier decides | `trig_k::tan`, `fp_attempt_tan`, `kernels::tan`, `tan_bound`, `dd_attempt_tan` |
| `Libq/TanCall.lean` | `tan_determinism` | `tan_fn` |
| `Libq/LogHL.lean` | `logHL_err`: ln x as a pair of doubles, within about an eighth of 2⁻⁵³ | `log_k::value_hl` |
| `Libq/PowDouble.lean`, `PowBase.lean` | `pow_kernel`, `powBase_kernel`; `lnBase_near`: ln of the base to 2⁻¹⁰⁴ | `exp_k::value` of a pair, `pow_k`, `fp_attempt_pow`, `ln_base` |
| `Libq/PowDD.lean` | `ddPow_result`, `ddPowBase_result` | `dd_attempt_pow`, `dd_attempt_pow_base` |
| `Libq/PowCore.lean` | `powCore_spec`; `exactPow_spec`: an exact power is the true value | `pow_core`, `exact_pow`, `exact_root` |
| `Libq/PowCall.lean` | `pow_determinism`, `powBase_determinism` | `pow_fn`, `pow_base_fn` |
| `Libq/ExactDouble.lean` | `cbrt_known`, `hypot_known`, `pow_known`: an exact result found in doubles is the integer path's | `double_cbrt`, `double_hypot`, `double_pow` |
| `Libq/Roots.lean` | `iroot_spec`: the integer roots are floor roots, at every size | `isqrt64`, `icbrt64`, `iroot128`, `iroot` |
| `Libq/RootCore.lean` | `sqrtCore_holds`, `cbrtCore_holds`; `rootLike_determinism`, their frame | `sqrt_core`, `cbrt_core`, `sqrt_exact_q` |
| `Libq/Sqrt.lean` | `sqrt_kernel`, `hypot_kernel`, `ddSqrt_err`, `ddHypot_result` | `fp_sqrt`, `fp_hypot`, `dd::sqrt`, `dd::hypot`, their attempts |
| `Libq/SqrtCall.lean` | `sqrt_determinism`, `hypot_determinism` | `sqrt_fn`, `hypot_fn` |
| `Libq/ExactSqrt.lean` | `exactSqrtRoot_eq`: the rounded root is at most one off; `exactSqrtIndex_eq`, `exactSqrt_determinism` | `exact_sqrt` |
| `Libq/CbrtDouble.lean` | `cbrt_kernel` | `pow_k::cbrt` |
| `Libq/CbrtSeries.lean`, `CbrtDD.lean` | `cbrt_series`: ∛(1 + u) to u⁸; `leanCbrt_err` | `lean_cbrt_c`, `cbrt_table`, `lean::cbrt_value` |
| `Libq/CbrtNewton.lean` | `fullCbrt_err`; `ddAdd_hi_cancel`: a sum that cancels | `full::cbrt_value` |
| `Libq/CbrtCall.lean` | `cbrt_determinism` | `cbrt_fn` |
| `Libq/Relative.lean` | `Rel`, `RelDD`: relative errors through sums, products, quotients and roots | |
| `Libq/InvHypCore.lean` | `rsqrtQ_err`, `asinhCore_spec`, `acoshCore_spec`, `atanhCore_spec` | `rsqrt_q`, `log_fixed`, `ahyp_core` |
| `Libq/InvHyp.lean` | `log1p_err`, the plain and sharp kernels of `asinh` and `acosh`, `atanhValue_err` | `log_k::log1p_hl`, `asinh`, `acosh`, `atanh` |
| `Libq/InvHypDouble.lean` | `asinh_result`, `acosh_result`, `atanh_result`; `arcosh_move`, `artanh_move`: the input's rounding next to 1 | `fp_attempt` |
| `Libq/DDInvHyp.lean`, `DDInvHypRes.lean` | `ddRatio_near`: the logarithm of n/d without its quotient; the double-double results | `log_reduce(n, d)`, `add_positive`, `kernels::asinh`, `acosh`, `atanh` |
| `Libq/InvHypCall.lean` | `asinh_determinism`, `acosh_determinism`, `atanh_determinism` | `asinh_fn`, `acosh_fn`, `atanh_fn` |
| `Libq/AtanCore.lean` | `atanFixed_err`, `atanCore_spec`, `atan2Core_spec` | `atan_eighths`, `atan_series`, `atan_fixed`, `atan_exact`, `atan_core`, `atan2_core` |
| `Libq/AtanFit.lean`, `AtanDouble.lean` | the fit's certificate; `atan_result`, `atan2_result`; `atan2_move`: the inputs move the angle by half their roundings | `atan_fit`, `atan_k`, `fp_attempt`, `fp_attempt_atan2` |
| `Libq/AtanDD.lean` | `atanT_err`: the reduced argument within 12·U²; `angleTable_near` | `atan_reduce`, `consts::Angle` |
| `Libq/AtanDDK.lean` | `leanAngle_err`, `fullAngle_err` | `lean::angle`, `full::angle` |
| `Libq/AtanDDRes.lean` | `ddOctant_err`, `ddAtan_result`, `ddAtan2_result` | `kernels::atan`, `atan2`, `dd_attempt`, `dd_attempt_atan2` |
| `Libq/AtanCall.lean` | `atan_determinism`, `atan2_determinism` | `atan_fn`, `atan2_fn` |
| `Libq/AsinCore.lean` | `asinQ_err`, `arcsin_half_angle`, `arcsinCore_spec` | `asin_q`, `sqrt_exact_q`, `arcsin_core` |
| `Libq/AsinSeries.lean`, `AsinFit.lean` | `arcsin_sub_asinSum`: arcsin against its series; the fits' certificates | `asin_fit` |
| `Libq/AsinDouble.lean` | `asin_result`, `acos_result`; `arcsin_chord`, `arcsin_move`: the input's rounding next to ±1 | `asin_k`, `fp_attempt` |
| `Libq/AsinDD.lean`, `AsinDDK.lean`, `AsinTail.lean`, `AsinLean.lean` | `step_angle`: the table's step; `ddArcLean_err` | `asin_steps`, `lean::arc_value` |
| `Libq/AsinFull.lean` | `cofactor_rel`: √((1 − x)(1 + x)) within 13.41·U²; `ddArcFull_err` | `asin_cofactor`, `full::arc_value` |
| `Libq/AsinRes.lean` | `ddArc_result`; `arcsin_read_move`: the reading's move next to ±1 | `kernels::asin`, `acos`, `dd_attempt` |
| `Libq/AsinCall.lean` | `arc_determinism` | `asin_fn`, `acos_fn` |
| `Libq/PiCore.lean` | `piReduce_spec`, `piTrigCore_spec`, `piScaleCore_spec`, `piTanCore_spec`, `piArcCore_spec` | `pi_angle::reduced`, `pi_trig_core`, `pi_scale_core`, `pi_tan_core`, `pi_arc_core` |
| `Libq/PiPair.lean` | `ddPi_err`, `ddOverPi_rel`: π and D/(N·π) as pairs; `ddScaled_result`, `piCastPair_result` | `consts::Pi`, `pi_arc_scale`, `pi_arc_pair`, `value_cast`'s double-double tier |
| `Libq/PiCall.lean` | `pi_frame`, `pi_last`, `pi_narrow`; `piCast_kernel`, `piCast_determinism` | `value_cast` across π |
| `Libq/PiTrig.lean` | `piTrig_kernel`, `piTrigPairR_err`, `piTrigPair_result`, `piTrigExact_spec`, `sin_pi_rat`, `piTrig_determinism` | `pi_scaled::reduce`, `pi_trig_double`, `pi_trig_pair`, `pi_trig_core::exact` |
| `Libq/PiTan.lean` | `piTan_kernel`, `piTanExact_spec`, `piTan_far`, `piTan_last`; `piTanPair_result`, `piTan_narrow`; `piTan_determinism` | `pi_tan_double`, `pi_tan_pair`, `pi_tan_core::exact`, `pi_tan_facts` |
| `Libq/PiArc.lean` | `piArc_kernel`, `piArcPair_result`, the radian cores as `ArcRun`, Niven's values, `piArc_gap`, `piArc_frame`; `piArcsin_determinism`, `piAtan_determinism`, `piAtan2_determinism` | `pi_arc_double`, `pi_arc_core::half_turns`, `pi_arc_facts`, `pi_arc` |
| `Libq/LogB.lean` | `logB_determinism` | `ln10_q`, `log_k::log2`, `log10`, `logb_bound`, `exact_log`, `logb_core` |

## Notes on the functions

These are the places where a proof needs more than the kernel's error bound.

**Angles across π.** An angle x·(n/d)·π is t = ±x·n/d half turns, reduced exactly by k = round(2t) quarter turns: the
fast tiers in int64, the integer path in wide integers, so only r = π·(2t − k)/2 is approximated (`piReduce_spec`,
`piTrigR_err`). The double-double tier takes r as a pair, within 2⁻¹⁰⁰·|r| (`piTrigPairR_err`), into the radian
kernels. `exact()` gives Niven's values, ±½ and ±1 where 6t is an integer (`piTrigExact_spec`); any other sin or cos that
is not 0 is at least 1/den from it (`sin_pi_rat`, Jordan's inequality), which the deep step of 2·near − 16 bits resolves.

**`value_cast` across π.** Its core is within 2 units at W + 2, an interval of 2^-W; its double bound of 2⁻⁵⁰·|y| leaves
room for that (`piCast_last`). At 0 its bound is 0, and its answer is the exact one. The double-double tier multiplies by
the constant as a pair, within 2⁻¹⁰⁰·|y| (`piCastPair_result`).

**`tan` across π.** It reads the radian tan's polynomials at the same r; the reduction's rounding moves it by at most
4.77·U of itself, which the bound's 2⁻⁵⁰·|t| covers (`piTan_kernel`). No grid holds a pole, and the lattice keeps
2^-KMax from each, so |cos| ≥ 2^(1−KMax) and |tan| ≤ 2^(KMax−1) (`piTan_far`): the core resolves cos and takes no
stand-in. Its error grows as tan², which past 1 the 2⁻⁵⁰·|t| leaves room for; below 1 a value that is not 0 is at least
|sin| ≥ 2/den from it, which the deep step of near bits resolves (`piTan_last`). `exact()` gives 0 and ±1 where 4t is an
integer (`piTanExact_spec`).
The double-double tier divides the radian kernels' pairs, and cot has tan's bound with sin and cos exchanged
(`ddTan_of`). It knows a large tan to about 2⁻¹⁰⁰ of itself. For the integer path to resolve as much onto a coarse notch,
the deep step has at least 128 bits (`piTan_narrow`).

**Arcs into degrees or turns.** Those into a unit (n/d)·π scale the radian full kernel's value and bound by c =
fl(d/(n·π)), within 2.37·U of its value; the bound's factor 1 + 2⁻⁵⁰ and its 2⁻⁵¹·|y| cover c's and y's roundings
(`piArc_kernel`). The double-double tier scales the radian pair by the constant as a pair, within 27·U² of its value
(`ddOverPi_rel`, `ddScaled_result`). Their integer path scales the radian core's value at Amp + Down + 4 more bits (`piArcCore_spec`).
`exact()` gives the angles that are rational multiples of π, where Niven's theorem allows them (`arcHalf_spec`,
`atanHalf_spec`, `atan2Half_spec`); any other is the radian gap times d/(n·π) ≥ 2^-(Down+3) from 0, which the Down bits
of the core keep (`piArc_gap`).

**`tan` next to a pole.** The bounds say nothing there. No tier decides, which its proof shows from the decision itself,
and the integer path resolves the pole in its deep step.

**`acosh` next to 1 and `atanh` next to ±1.** A reading of `atanh`'s input can round to ±1 or one or two last bits past
it, where the code's quotient is infinite or its bound so large that it decides nothing: `check.sh` runs the kernels at
each of these doubles (`ahyp_pole`), and the proof leaves such a call to the integer path (`atanhPole`). Where the
double tier decides, its bound puts the input's rounding within half of the distance to the pole, and there the first
order of the move is within the bound. A double-double reading's low part stays within half a last bit of its high part,
so its distance to ±1 is at least half of the high part's.

**`asin` and `acos` next to ±1.** They add the input's rounding times the slope 1/√(1 − x²), taken at the double that
the tier reads. Where that double is ±1 and the reading inexact, or past ±1, the slope is infinite or no number and
nothing decides: the proofs leave such a call to the integer path (`asinPole`, `ddAsinFar`). Elsewhere the distance to
±1 shrinks by at most half between the reading and the input, and the move stays within what the bound adds
(`arcsin_move`, `arcsin_read_move`). `asin` is exact at 0 and `acos` at 1; any other result is at least 2^-(bits + 2)
from 0, where bits are those of the deep step (`input_bits`).

**The deep steps.** The deep step of `asinh`, `acosh`, `atanh` and `atan` takes the bits of the input's denominator
(`input_den_bits`): a result that is not exact is at least 2^-(bits + 2) from it. `atan2`'s adds those of y's
denominator and of x's magnitude (`in_mag`); the proof asks that bits ≤ 2048, where the deep step stops. Both of its
tiers skip the range check where the output holds [−4, 4]. The double-double reduction's t can be a pair below 2⁻¹³⁵
that is no double-double, but only next to a table entry past atan(1/64), which then dominates the sum.

**Tiny powers.** A result of `pow` too small for every precision leaves the integer path at its stand-in for a tiny
value, and the proof shows that this rounds as the true value does.

**The roots.** Their integer path is within one unit at every precision, so four times the start precision decides
wherever a tier does. `std::sqrt` is the correctly rounded root in every build. For the input 0 the double tier's bound
is 0, and its answer is the exact result.

**`sinh` and `cosh`.** The double-double bounds are proved for |x| ≤ 278. Past 277 the results lie past 2³⁹⁰, so past
every output that this tier takes, and the proof shows that it decides nothing there.

**The table of `log`.** It has 24 guard bits at every precision, so its error does not stay within the stated one
without end; outputs and inputs need at most a few thousand bits.
