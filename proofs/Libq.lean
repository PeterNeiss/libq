module

public import Libq.Round
public import Libq.Decide
public import Libq.Float
public import Libq.FpDecide
public import Libq.Determinism

/-! The proofs rest on Lean's three standard axioms only: no `sorry`, no compiled evaluation. -/

/-- info: 'Libq.determinism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.determinism

/-- info: 'Libq.someBuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Libq.someBuild
