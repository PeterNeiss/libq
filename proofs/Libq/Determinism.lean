module

public import Libq.FpDecide

/-!
# The same result in every build

One call of a math function: the integer path (`evaluate` and `escalate`, include/q/math/detail/adaptive.hpp) and the
fast tiers before it (include/q/math/detail/entry.hpp). `determinism` says that two builds store the same result.
Its hypotheses, `Call.Proved`, are what the proofs of the cores and kernels still have to show, function by function.
-/

@[expose] public section

namespace Libq
open Build

/-! ## The integer path -/

/-- One precision of the integer path: the core's result there, and how the code decides it.
`quick` says whether `decide_fast` applies to the notch, `p/(Q·2^shift)`, with `K` limbs;
`refuse` whether `decide` gives up without a look (an error past the word of a one-limb result). -/
structure Step where
  approx : Approx
  quick : Bool
  K : ℕ
  Q : ℕ
  shift : ℕ
  refuse : Bool

/-- The notch is the one that `fast_notch` split. -/
def Step.Fits (s : Step) (o : Out) : Prop := s.quick = true → o.q = s.Q * 2 ^ s.shift

/-- `quick_slot`, then `decide`. -/
def Out.settle (o : Out) (s : Step) : Option ℤ :=
  (if s.quick ∧ s.shift < s.approx.scale ∧ s.approx.error ≠ 0 ∧ s.approx.error ≠ 2 ^ 64 - 1 then
    o.decideFast s.K s.Q s.shift s.approx else none)
  <|> if s.refuse then none else o.decide s.approx

theorem Out.settle_sound (o : Out) {s : Step} (hf : s.Fits o) {y : ℝ} (h : s.approx.Holds y) {j : ℤ}
    (hj : o.settle s = some j) : o.store j = o.correct y := by
  unfold Out.settle at hj
  rcases (Option.orElse_eq_some _ _ _).1 hj with h₁ | ⟨-, h₁⟩
  · split_ifs at h₁ with hc
    rw [Out.correct, o.decideFast_sound (hf hc.1) hc.2.1 h h₁]
  · split_ifs at h₁
    exact o.decide_sound h h₁

/-- The slot of the first precision that decides. -/
def Out.firstSlot (o : Out) (steps : List Step) : Option ℤ := steps.findSome? o.settle

/-- `nearest_index`: the slot nearest the last approximation, the guess at the cap. -/
def Out.guess (o : Out) (steps : List Step) : ℤ :=
  match steps.getLast? with
  | some s => o.exactIndex s.approx.value s.approx.scale
  | none => 0

/-- `escalate`: `steps` are W, 2W, 4W and the deep step where the function has one. -/
def Out.escalate (o : Out) (steps : List Step) : Stored := o.store ((o.firstSlot steps).getD (o.guess steps))

/-- The integer path stores the correctly rounded value where some precision decides, or where its guess is that value. -/
def Out.Resolves (o : Out) (steps : List Step) (y : ℝ) : Prop :=
  (∃ s ∈ steps, (o.settle s).isSome) ∨ o.store (o.guess steps) = o.correct y

theorem Out.escalate_correct (o : Out) {steps : List Step} {y : ℝ}
    (h : ∀ s ∈ steps, ∀ j, o.settle s = some j → o.store j = o.correct y) (hd : o.Resolves steps y) :
    o.escalate steps = o.correct y := by
  unfold Out.escalate
  cases hj : o.firstSlot steps with
  | some j =>
    obtain ⟨s, hs, hs'⟩ := List.exists_of_findSome?_eq_some hj
    exact h s hs j hs'
  | none =>
    rcases hd with hd | hd
    · have : (o.firstSlot steps).isSome := by unfold Out.firstSlot; rw [List.findSome?_isSome_iff]; exact hd
      rw [hj] at this; cases this
    · exact hd

/-! ## A call -/

/-- One call: the true value `y`, the core's exact result if it has one, and the precisions of the integer path. -/
structure Call where
  y : ℝ
  exact : Option ℚ
  steps : List Step

/-- `evaluate`: an exact result rounds by the mode (`store_exact`), any other escalates. No build enters here. -/
noncomputable def Call.integerPath (c : Call) (o : Out) : Stored :=
  match c.exact with
  | some r => o.correct r
  | none => o.escalate c.steps

/-- An entry of the compile-time table (`slot_of`): the integer path as far as some precision decides, with no guess. -/
noncomputable def Call.tableEntry (c : Call) (o : Out) (n : ℕ) : Option Stored :=
  match c.exact with
  | some r => some (o.correct r)
  | none => (o.firstSlot (c.steps.take n)).map o.store

theorem Call.tableEntry_eq (c : Call) (o : Out) {n : ℕ} {s : Stored} (h : c.tableEntry o n = some s) :
    s = c.integerPath o := by
  unfold Call.tableEntry at h
  unfold Call.integerPath
  split at h
  · rw [Option.some.injEq] at h; exact h.symm
  · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    have : o.firstSlot c.steps = some j := by
      unfold Out.firstSlot at hj ⊢
      rw [← List.take_append_drop n c.steps, List.findSome?_append, hj]; rfl
    simp only [Out.escalate, this, Option.getD_some]

/-- A kernel's result as a fast tier hands it to its decision: `fp_decide`'s value and bound, or `dd_decide`'s constants,
bound and value index (`FpDecide.lean`); and whether the caller promises that every value lies in range. `past` is a value
so far past an end that its rounded index `j` lies there too. -/
inductive Attempt
  | double (inRange : Bool) (v bound : ℝ)
  | dd (inRange : Bool) (lo hi margin c bound tHi tLo : ℝ)
  | parts (inRange : Bool) (f limit : ℝ) (v : QuickParts ℝ)
  | past (j : ℤ)

def Attempt.inRange : Attempt → Bool
  | .double r _ _ => r
  | .dd r _ _ _ _ _ _ _ => r
  | .parts r _ _ _ => r
  | .past _ => false

noncomputable def Attempt.index (b : Build) (o : Out) : Attempt → Option ℤ
  | .double _ v bound => b.fpDecide o v bound
  | .dd r lo hi margin c bound tHi tLo => b.ddDecide o r lo hi margin c bound tHi tLo
  | .parts r f limit v => b.partsDecide o r f limit v
  | .past j => some j

/-- What the proof of a kernel has to show of its result for the true value `y`. -/
def Attempt.Proved (o : Out) (y : ℝ) (a : Attempt) : Prop :=
  (a.inRange = true → o.Holds y) ∧
  match a with
  | .double _ v bound =>
    o.Small ∧ IsDouble v ∧ 2 ^ (-500 : ℤ) ≤ bound ∧ U * |v| ≤ bound ∧ |v - y| ≤ 5 / 4 * bound
  | .dd _ _ _ margin c bound tHi tLo => ∃ ε W, DdInput o margin c bound tHi tLo ε W y
  | .parts _ f limit v => ∃ B, PartsInput o f limit v B y
  | .past j => j = round o.mode (o.index y)

/-- A fast tier never guesses: where it decides, the index is the rounded true value. -/
theorem Attempt.sound {b : Build} {o : Out} {y : ℝ} {a : Attempt} (h : a.Proved o y) {j : ℤ}
    (hj : a.index b o = some j) : j = round o.mode (o.index y) := by
  cases a with
  | double r v bound =>
    obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := h
    exact b.fpDecide_sound h₁ h₂ h₃ h₄ h₅ hj
  | dd r lo hi margin c bound tHi tLo =>
    obtain ⟨-, ε, W, h⟩ := h
    exact b.ddDecide_sound h hj
  | parts r f limit v =>
    obtain ⟨-, B, h⟩ := h
    exact b.partsDecide_sound h hj
  | past j' => exact (Option.some.inj hj).symm.trans h.2

/-- The hypotheses of `determinism`, for one call onto `o`. In the build `b` the fast tiers try `attempts b`, in any
order and with any reason to skip one, and answer `fast b`; `none` leaves the call to the integer path. -/
structure Call.Proved (c : Call) (o : Out) (attempts : Build → List Attempt) (fast : Build → Option Stored) : Prop where
  /-- An answer comes from the table, or from a decided kernel result. -/
  fast_from : ∀ b s, fast b = some s →
    (∃ n, c.tableEntry o n = some s) ∨ ∃ a ∈ attempts b, ∃ j, a.index b o = some j ∧ o.finish a.inRange j = some s
  /-- The exact results are the true values. -/
  exact_eq : ∀ r, c.exact = some r → c.y = r
  /-- What a core's result decides is right: `settle_sound` for one within its stated error. -/
  cores : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y
  /-- Each kernel's value is within its bound, in every build. -/
  kernels : ∀ b, ∀ a ∈ attempts b, a.Proved o c.y
  /-- Where a fast tier decides, some precision of the integer path decides too, or its guess is right. -/
  no_guess : ∀ b, ∀ a ∈ attempts b, (a.index b o).isSome → c.exact = none → o.Resolves c.steps c.y

/-- What a build stores: the fast tiers' answer where they run and have one, else the integer path's. -/
noncomputable def Call.result (c : Call) (o : Out) (fast : Build → Option Stored) (b : Build) : Stored :=
  (if b.tiers then fast b else none).getD (c.integerPath o)

/-- Where the integer path does not guess wrong, it stores the correctly rounded value. -/
theorem Call.integerPath_correct {c : Call} {o : Out} (he : ∀ r, c.exact = some r → c.y = r)
    (hc : ∀ s ∈ c.steps, ∀ j, o.settle s = some j → o.store j = o.correct c.y)
    (hd : c.exact = none → o.Resolves c.steps c.y) : c.integerPath o = o.correct c.y := by
  unfold Call.integerPath
  split
  · next r hr => rw [he r hr]
  · next hr => exact o.escalate_correct hc (hd hr)

/-- Every build stores the integer path's result. -/
theorem Call.result_eq {c : Call} {o : Out} {attempts : Build → List Attempt} {fast : Build → Option Stored}
    (h : c.Proved o attempts fast) (b : Build) : c.result o fast b = c.integerPath o := by
  unfold Call.result
  split_ifs
  · cases hs : fast b with
    | none => rfl
    | some s =>
      rw [Option.getD_some]
      rcases h.fast_from b s hs with ⟨n, hn⟩ | ⟨a, ha, j, hj, hf⟩
      · exact c.tableEntry_eq o hn
      · have hd := h.no_guess b a ha (by rw [hj]; rfl)
        have hp := h.kernels b a ha
        rw [Attempt.sound hp hj] at hf
        rw [c.integerPath_correct h.exact_eq h.cores hd, o.finish_sound hp.1 hf]
  · rfl

/-- **Determinism**: two builds store the same result, whatever each one fuses, how it rounds ties, and whether its
floating-point tiers run. -/
theorem determinism {c : Call} {o : Out} {attempts : Build → List Attempt} {fast : Build → Option Stored}
    (h : c.Proved o attempts fast) (b₁ b₂ : Build) : c.result o fast b₁ = c.result o fast b₂ := by
  rw [c.result_eq h, c.result_eq h]

end Libq
