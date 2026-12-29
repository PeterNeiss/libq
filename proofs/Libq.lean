module

public import Libq.Tri
public import Libq.Round
public import Libq.Decide
public import Libq.Float
public import Libq.FpDecide
public import Libq.Determinism
public import Libq.Taylor
public import Libq.Horner
public import Libq.Trig
public import Libq.Pi
public import Libq.Fixed
public import Libq.SinCos
public import Libq.Poly
public import Libq.Ln2
public import Libq.ExpKernel
public import Libq.Exp
public import Libq.ExpCall
public import Libq.LogKernel
public import Libq.LogCore
public import Libq.LogCall
public import Libq.DD
public import Libq.DDSteps
public import Libq.DDTables
public import Libq.DDReduce
public import Libq.DDTrig
public import Libq.DDTrigFull
public import Libq.QuickTrig
public import Libq.QuickExp
public import Libq.QuickAtan
public import Libq.QuickLog
public import Libq.QuickLogB
public import Libq.Exp2Call
public import Libq.QuickTan
public import Libq.QuickAHyp
public import Libq.QuickArc
public import Libq.QuickPow
public import Libq.DDExp
public import Libq.DDLog
public import Libq.DDRead
public import Libq.DDDecide
public import Libq.Tiers
public import Libq.ExpLike
public import Libq.Exp2
public import Libq.LogB
public import Libq.LgSum
public import Libq.Hyperbolic
public import Libq.HypCore
public import Libq.GaExpCore
public import Libq.GaExpQuick
public import Libq.GaRootCore
public import Libq.GaLogCore
public import Libq.GaExpDouble
public import Libq.GaExpDoubleKernel
public import Libq.GaExpDoubleMany
public import Libq.GaExpDoubleCall
public import Libq.GaExpPair
public import Libq.GaExpPairKernel
public import Libq.GaExpPairMany
public import Libq.GaExpPairCall
public import Libq.GaLogQuick
public import Libq.DDHyp
public import Libq.HypCall
public import Libq.Tan
public import Libq.TanDouble
public import Libq.TanDD
public import Libq.TanCall
public import Libq.LogHL
public import Libq.PowDouble
public import Libq.PowBase
public import Libq.PowDD
public import Libq.PowCore
public import Libq.PowCall
public import Libq.ExactDouble
public import Libq.Roots
public import Libq.RootCore
public import Libq.Sqrt
public import Libq.SqrtCall
public import Libq.ExactSqrt
public import Libq.CbrtDouble
public import Libq.CbrtSeries
public import Libq.CbrtDD
public import Libq.CbrtNewton
public import Libq.CbrtCall
public import Libq.Relative
public import Libq.InvHypCore
public import Libq.InvHyp
public import Libq.InvHypDouble
public import Libq.DDInvHyp
public import Libq.DDInvHypRes
public import Libq.InvHypCall
public import Libq.AtanCore
public import Libq.AtanFit
public import Libq.AtanDouble
public import Libq.AtanDD
public import Libq.AtanDDK
public import Libq.AtanDDRes
public import Libq.AtanCall
public import Libq.AsinCore
public import Libq.AsinSeries
public import Libq.AsinFit
public import Libq.AsinDouble
public import Libq.AsinDD
public import Libq.AsinDDK
public import Libq.AsinTail
public import Libq.AsinLean
public import Libq.AsinFull
public import Libq.AsinRes
public import Libq.AsinCall
public import Libq.PiCore
public import Libq.PiCall
public import Libq.PiTrig
public import Libq.PiTan
public import Libq.PiArc

/-! The proofs rest on Lean's three standard axioms only: no `sorry`, no compiled evaluation. -/

/-- info: 'Libq.determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.determinism

/-- info: 'Libq.trig_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.trig_determinism

/-- info: 'Libq.exp_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.exp_determinism

/-- info: 'Libq.log_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.log_determinism

/-- info: 'Libq.exactSqrt_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.exactSqrt_determinism

/-- info: 'Libq.quickTan_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.quickTan_determinism

/-- info: 'Libq.lgSumCore_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.lgSumCore_holds

/-- info: 'Libq.exp2_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.exp2_determinism

/-- info: 'Libq.logB_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.logB_determinism

/-- info: 'Libq.pow_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.pow_known

/-- info: 'Libq.hyp_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.hyp_determinism

/-- info: 'Libq.tanh_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.tanh_determinism

/-- info: 'Libq.tan_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.tan_determinism

/-- info: 'Libq.pow_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.pow_determinism

/-- info: 'Libq.powBase_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.powBase_determinism

/-- info: 'Libq.sqrt_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.sqrt_determinism

/-- info: 'Libq.hypot_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.hypot_determinism

/-- info: 'Libq.cbrt_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.cbrt_determinism

/-- info: 'Libq.asinh_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.asinh_determinism

/-- info: 'Libq.acosh_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.acosh_determinism

/-- info: 'Libq.atanh_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.atanh_determinism

/-- info: 'Libq.atan_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.atan_determinism

/-- info: 'Libq.atan2_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.atan2_determinism

/-- info: 'Libq.arc_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.arc_determinism

/-- info: 'Libq.piCast_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.piCast_determinism

/-- info: 'Libq.piTrig_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.piTrig_determinism

/-- info: 'Libq.piTan_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.piTan_determinism

/-- info: 'Libq.piArcsin_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.piArcsin_determinism

/-- info: 'Libq.piAtan_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.piAtan_determinism

/-- info: 'Libq.piAtan2_determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.piAtan2_determinism

/-- info: 'Libq.gaExpCore_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaExpCore_holds

/-- info: 'Libq.gaRootCore_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaRootCore_holds

/-- info: 'Libq.gaRootPrincipal_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaRootPrincipal_holds

/-- info: 'Libq.gaRoot_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaRoot_sq

/-- info: 'Libq.gaLogScalar_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLogScalar_holds

/-- info: 'Libq.gaLogBlade_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLogBlade_holds

/-- info: 'Libq.gaLogPrincipal_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLogPrincipal_holds

/-- info: 'Libq.gaLog_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLog_exp

/-- info: 'Libq.gaQuick_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaQuick_near

/-- info: 'Libq.gaQuick_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaQuick_scaled

/-- info: 'Libq.gaQuick_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaQuick_one

/-- info: 'Libq.quickSquares_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.quickSquares_near

/-- info: 'Libq.gaQuickRoot_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaQuickRoot_near

/-- info: 'Libq.gaLogScalar_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLogScalar_near

/-- info: 'Libq.gaLogAngle_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLogAngle_near

/-- info: 'Libq.gaLogBlade_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaLogBlade_near

/-- info: 'Libq.gaSqrt_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaSqrt_near

/-- info: 'Libq.quickSquares_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.quickSquares_rel

/-- info: 'Libq.gaPartD_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaPartD_proved

/-- info: 'Libq.gaPass_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaPass_decides

/-- info: 'Libq.gaPartP_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaPartP_proved

/-- info: 'Libq.gaPairPass_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.gaPairPass_decides

/-- info: 'Libq.someBuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.someBuild
