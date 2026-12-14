module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rounding a real to an integer

The five modes of `q::detail::round_mode` (include/q/id/detail/rounding.hpp), the cells on which a mode is constant,
and the integer division `rounded_div`, which rounds an exact quotient by the same modes.
-/

@[expose] public section

namespace Libq

/-- `q::detail::round_mode`. -/
inductive Mode
  | trunc | nearest | floor | ceil | halfEven
  deriving DecidableEq, Repr

/-- The modes that round to the nearest integer; the others round in a direction. -/
def Mode.isNearest : Mode → Bool
  | .nearest | .halfEven => true
  | _ => false

/-- The integer that mode `m` rounds `x` to. A tie of `nearest` goes away from 0. -/
noncomputable def round (m : Mode) (x : ℝ) : ℤ :=
  match m with
  | .floor => ⌊x⌋
  | .ceil => ⌈x⌉
  | .trunc => if 0 ≤ x then ⌊x⌋ else ⌈x⌉
  | .nearest => if 0 ≤ x then ⌊x + 1 / 2⌋ else ⌈x - 1 / 2⌉
  | .halfEven =>
    if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
    else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
    else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

/-- A directed mode's integer from the floor: `from_floor` (math/detail/tiers.hpp). -/
def Mode.fromFloor (m : Mode) (f : ℤ) : ℤ :=
  match m with
  | .ceil => f + 1
  | .trunc => if f < 0 then f + 1 else f
  | _ => f

theorem floor_eq {x : ℝ} {j : ℤ} (h₁ : (j : ℝ) ≤ x) (h₂ : x < j + 1) : ⌊x⌋ = j :=
  Int.floor_eq_iff.2 ⟨h₁, h₂⟩

theorem ceil_eq {x : ℝ} {j : ℤ} (h₁ : (j : ℝ) < x) (h₂ : x ≤ j + 1) : ⌈x⌉ = j + 1 := by
  rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

/-- Strictly between two integers a directed mode is constant. -/
theorem round_inside {m : Mode} (hm : m.isNearest = false) {x : ℝ} {j : ℤ} (h₁ : (j : ℝ) < x) (h₂ : x < j + 1) :
    round m x = m.fromFloor j := by
  have hf := floor_eq h₁.le h₂
  have hc := ceil_eq h₁ h₂.le
  cases m <;> simp [Mode.isNearest] at hm <;> simp only [round, Mode.fromFloor, hf, hc]
  by_cases hj : j < 0
  · have : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast hj
    rw [ite_eq_right (by linarith), ite_eq_left hj]
  · have : (0 : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
    rw [ite_eq_left (by linarith), ite_eq_right hj]

/-- Within less than ½ of an integer both nearest modes give it. -/
theorem round_near {m : Mode} (hm : m.isNearest = true) {x : ℝ} {j : ℤ} (h : |x - j| < 1 / 2) :
    round m x = j := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  cases m <;> simp [Mode.isNearest] at hm <;> simp only [round]
  · split_ifs
    · exact floor_eq (by linarith) (by linarith)
    · have := ceil_eq (x := x - 1 / 2) (j := j - 1) (by push_cast; linarith) (by push_cast; linarith)
      simpa using this
  · rcases le_or_gt (j : ℝ) x with hx | hx
    · rw [floor_eq hx (by linarith), ite_eq_left (by linarith)]
    · have hf : ⌊x⌋ = j - 1 := floor_eq (by push_cast; linarith) (by push_cast; linarith)
      rw [hf]; push_cast
      rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring

/-- Every mode keeps an integer. -/
theorem round_int (m : Mode) (j : ℤ) : round m (j : ℝ) = j := by
  by_cases hm : m.isNearest = true
  · exact round_near hm (by simp)
  · cases m <;> simp [Mode.isNearest] at hm <;> simp [round]

theorem round_tie_nearest_nonneg {j : ℤ} (hj : 0 ≤ j) : round .nearest ((j : ℝ) + 1 / 2) = j + 1 := by
  have : (0 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [round]
  rw [ite_eq_left (by linarith)]
  exact floor_eq (by push_cast; linarith) (by push_cast; linarith)

theorem round_tie_nearest_neg {j : ℤ} (hj : j < 0) : round .nearest ((j : ℝ) + 1 / 2) = j := by
  have : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast hj
  simp only [round]
  rw [ite_eq_right (by linarith)]
  simp

theorem round_tie_halfEven (j : ℤ) : round .halfEven ((j : ℝ) + 1 / 2) = if Even j then j else j + 1 := by
  have hf : ⌊(j : ℝ) + 1 / 2⌋ = j := floor_eq (by linarith) (by linarith)
  simp only [round, hf]
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- Every mode is monotone: when both ends of an interval round to one integer, so does all of it. -/
theorem round_mono (m : Mode) {x y : ℝ} (h : x ≤ y) : round m x ≤ round m y := by
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono h
  have hc : ⌈x⌉ ≤ ⌈y⌉ := Int.ceil_mono h
  cases m <;> simp only [round]
  · split_ifs with h₁ h₂ h₂
    · exact hf
    · linarith
    · have a : ⌈x⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
      have b : 0 ≤ ⌊y⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
    · exact hc
  · split_ifs with h₁ h₂ h₂
    · exact Int.floor_mono (by linarith)
    · linarith
    · have a : ⌈x - 1 / 2⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
      have b : 0 ≤ ⌊y + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
    · exact Int.ceil_mono (by linarith)
  · exact hf
  · exact hc
  · rcases hf.lt_or_eq with hlt | heq
    · split_ifs <;> omega
    · rw [heq]
      split_ifs <;> first | omega | (exfalso; linarith)

/-! ## The integer division `rounded_div` -/

/-- `q::detail::remainder_class`. -/
inductive RemClass
  | zero | below | half | above
  deriving DecidableEq, Repr

/-- `classify_remainder`: the remainder `r` of the divisor `d` against half of it. -/
def classify (m : Mode) (r d : ℕ) : RemClass :=
  if r = 0 then .zero
  else if m.isNearest = false then .below
  else if r < d - r then .below
  else if d - r < r then .above
  else .half

/-- `rounds_away`: whether the mode moves a truncated quotient one unit away from 0. -/
def roundsAway (m : Mode) (neg : Bool) (c : RemClass) (odd : Bool) : Bool :=
  if c = .zero then false
  else match m with
    | .floor => neg
    | .ceil => !neg
    | .nearest => c ≠ .below
    | .halfEven => c = .above ∨ (c = .half ∧ odd)
    | .trunc => false

/-- A magnitude `q + (0 or 1)` with its sign. -/
def signed (neg : Bool) (q : ℕ) : ℤ := if neg then -(q : ℤ) else q

/-- `rounded_div`: `n / d` rounded by `m`. -/
def roundedDiv (m : Mode) (n : ℤ) (d : ℕ) : ℤ :=
  let q := n.natAbs / d
  let r := n.natAbs % d
  signed (n < 0) (if roundsAway m (n < 0) (classify m r d) (q % 2 = 1) then q + 1 else q)

/-- The rounding of `±(q + f)`, `0 ≤ f < 1`, from the class of `f`. -/
theorem round_signed (m : Mode) (neg : Bool) (q : ℕ) (f : ℝ) (c : RemClass)
    (hz : c = .zero → f = 0) (hb : c = .below → 0 < f ∧ f < 1 ∧ (m.isNearest = true → f < 1 / 2))
    (hh : c = .half → f = 1 / 2 ∧ m.isNearest = true) (ha : c = .above → 1 / 2 < f ∧ f < 1 ∧ m.isNearest = true) :
    round m (if neg then -((q : ℝ) + f) else q + f)
      = signed neg (if roundsAway m neg c (q % 2 = 1) then q + 1 else q) := by
  have hq : (0 : ℝ) ≤ q := by positivity
  cases c with
  | zero =>
    rw [hz rfl]
    have := round_int m (signed neg q)
    cases neg <;> simpa [roundsAway, signed] using this
  | below =>
    obtain ⟨h₀, h₁, h₂⟩ := hb rfl
    by_cases hm : m.isNearest = true
    · have h₃ := h₂ hm
      have : round m (if neg then -((q : ℝ) + f) else q + f) = signed neg q := by
        apply round_near hm
        cases neg <;> simp [signed] <;> rw [abs_lt] <;> constructor <;> linarith
      rw [this]
      cases m <;> simp [Mode.isNearest] at hm <;> simp [roundsAway]
    · have hm' : m.isNearest = false := by simpa using hm
      cases neg
      · have := round_inside hm' (x := (q : ℝ) + f) (j := q) (by push_cast; linarith) (by push_cast; linarith)
        simp only [Bool.false_eq_true, ite_false, this]
        cases m <;> simp [Mode.isNearest] at hm' <;> simp [roundsAway, signed, Mode.fromFloor]
      · have := round_inside hm' (x := -((q : ℝ) + f)) (j := -(q : ℤ) - 1) (by push_cast; linarith)
          (by push_cast; linarith)
        simp only [ite_true, this]
        cases m <;> simp [Mode.isNearest] at hm' <;> simp [roundsAway, signed, Mode.fromFloor] <;> omega
  | above =>
    obtain ⟨h₀, h₁, hm⟩ := ha rfl
    have : round m (if neg then -((q : ℝ) + f) else q + f) = signed neg (q + 1) := by
      apply round_near hm
      cases neg <;> simp [signed] <;> rw [abs_lt] <;> constructor <;> linarith
    rw [this]
    cases m <;> simp [Mode.isNearest] at hm <;> simp [roundsAway]
  | half =>
    obtain ⟨h₀, hm⟩ := hh rfl
    have e₁ : -((q : ℝ) + 1 / 2) = ((-(q : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    have e₂ : (q : ℝ) + 1 / 2 = ((q : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    have par : (q % 2 = 1) ↔ ¬Even (q : ℤ) := by
      rw [Int.even_natCast, Nat.even_iff]; omega
    have par' : Even (-(q : ℤ) - 1) ↔ ¬Even (q : ℤ) := by
      rw [Int.even_sub]; simp
    rw [h₀]
    cases m <;> simp [Mode.isNearest] at hm <;> cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [e₂, round_tie_nearest_nonneg (by positivity)]; simp [roundsAway, signed]
    · rw [e₁, round_tie_nearest_neg (by omega)]; simp [roundsAway, signed]; ring
    · rw [e₂, round_tie_halfEven]
      by_cases he : Even (q : ℤ) <;> simp [roundsAway, signed, par, he]
    · rw [e₁, round_tie_halfEven]
      by_cases he : Even (q : ℤ) <;> simp [roundsAway, signed, par, par', he]; ring

/-- `classify` gives the class that `round_signed` asks for. -/
theorem classify_spec (m : Mode) {r d : ℕ} (hr : r < d) :
    (classify m r d = .zero → (r : ℝ) / d = 0)
    ∧ (classify m r d = .below → 0 < (r : ℝ) / d ∧ (r : ℝ) / d < 1 ∧ (m.isNearest = true → (r : ℝ) / d < 1 / 2))
    ∧ (classify m r d = .half → (r : ℝ) / d = 1 / 2 ∧ m.isNearest = true)
    ∧ (classify m r d = .above → 1 / 2 < (r : ℝ) / d ∧ (r : ℝ) / d < 1 ∧ m.isNearest = true) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrd : (r : ℝ) < d := by exact_mod_cast hr
  have h1 : (r : ℝ) / d < 1 := (div_lt_one hd).2 hrd
  unfold classify
  split_ifs with h₀ hm h₂ h₃
  · simp [h₀]
  · have : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero h₀
    simp [hm, h1]; positivity
  · have : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero h₀
    have h2 : (r : ℝ) * 2 < d := by exact_mod_cast (by omega : r * 2 < d)
    simp only [false_implies, true_and, and_true, true_implies]
    refine ⟨by positivity, h1, fun _ => ?_⟩
    rw [div_lt_div_iff₀ hd (by norm_num)]; linarith
  · have h2 : (d : ℝ) < r * 2 := by exact_mod_cast (by omega : d < r * 2)
    simp only [false_implies, true_and, true_implies]
    refine ⟨?_, h1, by simpa using hm⟩
    rw [div_lt_div_iff₀ (by norm_num) hd]; linarith
  · have h2 : (r : ℝ) * 2 = d := by exact_mod_cast (by omega : r * 2 = d)
    simp only [false_implies, true_and, and_true, true_implies]
    refine ⟨?_, by simpa using hm⟩
    rw [div_eq_div_iff hd.ne' (by norm_num)]; linarith

/-- **`rounded_div` rounds the exact quotient**, under every mode. -/
theorem roundedDiv_eq (m : Mode) (n : ℤ) {d : ℕ} (hd : 0 < d) : roundedDiv m n d = round m ((n : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : ((n.natAbs : ℕ) : ℝ) / d = (n.natAbs / d : ℕ) + (n.natAbs % d : ℕ) / d := by
    have := Nat.div_add_mod n.natAbs d
    have h : (n.natAbs : ℝ) = d * (n.natAbs / d : ℕ) + (n.natAbs % d : ℕ) := by exact_mod_cast this.symm
    rw [h]; field_simp
  obtain ⟨hz, hb, hh, ha⟩ := classify_spec m (Nat.mod_lt n.natAbs hd)
  have key := round_signed m (decide (n < 0)) (n.natAbs / d) _ _ hz hb hh ha
  rw [← hdiv] at key
  unfold roundedDiv
  rw [← key]
  congr 1
  by_cases hn : n < 0
  · have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
    have : (n.natAbs : ℝ) = -n := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg hn']
    simp [hn, this, neg_div]
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hn
    have : (n.natAbs : ℝ) = n := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hn']
    simp [hn, this]

end Libq
