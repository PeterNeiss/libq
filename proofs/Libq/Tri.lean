module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public meta import Lean.Elab.Tactic
public meta import Mathlib.Tactic.Linarith

/-!
# The constants, pairs of doubles, and `tri`

`tri` proves what follows from the hypotheses by linear arithmetic and the triangle inequality, in proofs about rounding
errors. It gives `linarith` the values of `U` and `η` and, for every `|t|` in sight, the facts `±t ≤ |t|`,
`|a ± b| ≤ |a| + |b|` and `|a| ≤ |b| + |a - b|`; a goal `|t| ≤ r` it splits. `tri [h]` uses `h` as well.
-/

@[expose] public section

namespace Libq

/-- `U = 2^-53` (`unit_roundoff`). -/
noncomputable def U : ℝ := 2 ^ (-53 : ℤ)
/-- Half the least double above 0. -/
noncomputable def η : ℝ := 2 ^ (-1075 : ℤ)

theorem U_val : U = 1 / 9007199254740992 := by norm_num [U]
theorem U_pos : 0 < U := by unfold U; positivity
theorem η_pos : 0 < η := by unfold η; positivity
theorem η_tri : η ≤ 1 / 2 ^ 200 := by
  calc η ≤ 2 ^ (-200 : ℤ) := by unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = _ := by rw [zpow_neg, one_div]; norm_cast

/-- `hilo`: the value `hi + lo`. -/
structure DD (α : Type) where
  hi : α
  lo : α
deriving Inhabited

def DD.val {α : Type} [Add α] (x : DD α) : α := x.hi + x.lo

theorem abs_left_le (a b : ℝ) : |a| ≤ |b| + |a - b| := by linarith [abs_sub_abs_le_abs_sub a b]
theorem abs_right_le (a b : ℝ) : |b| ≤ |a| + |a - b| := by linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm a b]
theorem abs_of_add {x : ℝ} (a b : ℝ) (h : x = a + b) : |x| ≤ |a| + |b| := h ▸ abs_add_le a b
theorem abs_of_sub {x : ℝ} (a b : ℝ) (h : x = a - b) : |x| ≤ |a| + |b| := h ▸ abs_sub a b

end Libq

end

public meta section

namespace Libq
open Lean Elab Meta Tactic

/-- The `t` of every `|t|` in `e`, but for those under a binder. -/
partial def absIn (e : Expr) (s : Array Expr) : Array Expr :=
  match e with
  | .app f a =>
    let s := absIn a (absIn f s)
    if e.isAppOfArity ``abs 4 && !a.hasLooseBVars && !s.contains a then s.push a else s
  | .mdata _ e => absIn e s
  | _ => s

/-- The facts about `|t|`, and about the parts that they bring in. -/
partial def absFacts (t : Expr) (seen : IO.Ref (Array Expr)) : MetaM (Array Expr) := do
  if (← seen.get).contains t then return #[]
  seen.modify (·.push t)
  let facts := #[← mkAppM ``le_abs_self #[t], ← mkAppM ``neg_abs_le #[t]]
  match t.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    return facts ++ #[← mkAppM ``abs_add_le #[a, b]] ++ (← absFacts a seen) ++ (← absFacts b seen)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    return facts ++ #[← mkAppM ``abs_sub #[a, b], ← mkAppM ``abs_left_le #[a, b], ← mkAppM ``abs_right_le #[a, b]]
      ++ (← absFacts a seen) ++ (← absFacts b seen)
  | (``Neg.neg, #[_, _, a]) => return facts ++ #[← mkAppM ``le_of_eq #[← mkAppM ``abs_neg #[a]]] ++ (← absFacts a seen)
  | _ => return facts

/-- Adds the facts about every absolute value in the goal and the hypotheses. -/
elab "abs_facts" : tactic => withMainContext do
  let mut ts := absIn (← instantiateMVars (← getMainTarget)) #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then ts := absIn (← instantiateMVars d.type) ts
  let seen ← IO.mkRef #[]
  let mut g ← getMainGoal
  for t in ts do
    for p in ← absFacts t seen do
      g := (← (← g.assert `tri (← inferType p) p).intro1).2
  replaceMainGoal [g]

syntax "tri" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| tri) => `(tactic|
    (have := η_pos; have := η_tri
     (try simp only [DD.val, U_val] at *)
     abs_facts
     repeat' refine And.intro ?_ ?_
     all_goals first
     | linarith
     | (refine abs_le.2 ⟨?_, ?_⟩ <;> linarith)))
  | `(tactic| tri [$ts,*]) => do
    let hs ← ts.getElems.mapM fun t => `(tactic| have := $t)
    `(tactic| ($hs;*; tri))

end Libq
