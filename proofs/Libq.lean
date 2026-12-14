module

public import Libq.Round
public import Libq.Decide
public import Libq.Float
public import Libq.FpDecide
public import Libq.Determinism
public import Libq.Taylor
public import Libq.Horner
public import Libq.Trig

/-! The proofs rest on Lean's three standard axioms only: no `sorry`, no compiled evaluation. -/

/-- info: 'Libq.determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.determinism

/-- info: 'Libq.trig_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.trig_proved

/-- info: 'Libq.inputDouble_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.inputDouble_err

/-- info: 'Libq.someBuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.someBuild
