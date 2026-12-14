module

public import Libq.Round
public import Mathlib.Algebra.Order.Field.Power

/-!
# The integer path's decision

An output grid, what its policy stores for a rounded index, and the decision step of include/q/math/detail/adaptive.hpp:
`fast_index`, `decide` and `decide_fast`. Where they decide, the slot is the one that the true value rounds to.

Indices here count notches from 0; the C++ ones count from the grid's lower end (`slot_base`).
A `wide_int` is an integer here: that its width holds every value is assumed.
-/

@[expose] public section

namespace Libq

/-- What an output does with an index past its range. `report` stands for every policy that reports an error. -/
inductive Policy
  | clamp | wrap | report
  deriving DecidableEq, Repr

/-- An output grid: the notch `p/q`, the indices of its ends, its rounding mode and policy. -/
structure Out where
  p : ℕ
  q : ℕ
  hp : 0 < p
  hq : 0 < q
  first : ℤ
  last : ℤ
  hr : first ≤ last
  mode : Mode
  policy : Policy

/-- What a store leaves: a slot, or the report of a value below or above the range. -/
inductive Stored
  | slot (j : ℤ) | below | above
  deriving DecidableEq, Repr

/-- `store`: an index through the output's policy. -/
def Out.store (o : Out) (j : ℤ) : Stored :=
  if j < o.first then
    match o.policy with
    | .clamp => .slot o.first
    | .wrap => .slot (o.first + (j - o.first) % (o.last - o.first + 1))
    | .report => .below
  else if o.last < j then
    match o.policy with
    | .clamp => .slot o.last
    | .wrap => .slot (o.first + (j - o.first) % (o.last - o.first + 1))
    | .report => .above
  else .slot j

/-- The value `y` counted in notches. -/
noncomputable def Out.index (o : Out) (y : ℝ) : ℝ := y * o.q / o.p

/-- The correctly rounded result for the true value `y`. -/
noncomputable def Out.correct (o : Out) (y : ℝ) : Stored := o.store (round o.mode (o.index y))

theorem Out.index_mono (o : Out) {x y : ℝ} (h : x ≤ y) : o.index x ≤ o.index y := by
  have := o.hp; have := o.hq
  unfold Out.index; gcongr

/-- A core's result (`approx`): `value · 2^-scale`, off by at most `error` units of `2^-scale`. -/
structure Approx where
  value : ℤ
  scale : ℤ
  error : ℕ

/-- The true value `y` lies in the interval that `a` states. -/
def Approx.Holds (a : Approx) (y : ℝ) : Prop := |y * 2 ^ a.scale - a.value| ≤ a.error

/-! ## The index of an exact value -/

/-- `exact_index` of `y · 2^-scale`. -/
def Out.exactIndex (o : Out) (y scale : ℤ) : ℤ :=
  roundedDiv o.mode (y * 2 ^ (-scale).toNat * o.q) (2 ^ scale.toNat * o.p)

theorem two_zpow_split (s : ℤ) : (2 : ℝ) ^ (-s) = 2 ^ (-s).toNat / 2 ^ s.toNat := by
  rcases le_total 0 s with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    have hs : s.toNat = 0 := by omega
    rw [hn, hs]; simp

theorem Out.exactIndex_eq (o : Out) (y scale : ℤ) :
    o.exactIndex y scale = round o.mode (o.index (y * 2 ^ (-scale))) := by
  have hp := o.hp
  have hp' : (o.p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold Out.exactIndex
  rw [roundedDiv_eq _ _ (by positivity), Out.index, two_zpow_split]
  congr 1
  push_cast
  field_simp

/-- The class that `round_up` gives a remainder `r + R/2^S` of the divisor `p`:
`lowZero` is `R = 0`, and `half`, `sticky` are the bit of `R` at ½ and whether any lower one is set. -/
def splitClass (m : Mode) (r p : ℕ) (half sticky : Bool) : RemClass :=
  let lowZero := !half && !sticky
  let c : RemClass := if r = 0 ∧ lowZero then .zero else .below
  if m.isNearest then
    let d := p - r
    if d < r ∨ (r = d ∧ !lowZero) then .above
    else if r = d then .half
    else if r + 1 = d then (if !half then .below else if sticky then .above else .half)
    else c
  else c

/-- `fast_index` of `y · 2^-(S + shift)` for a notch `p/(Q·2^shift)`: one product, one shift and one short division. -/
def fastIndex (m : Mode) (y : ℤ) (Q p S : ℕ) : ℤ :=
  let a := y.natAbs * Q
  let hi := a / 2 ^ S
  signed (y < 0)
    (if roundsAway m (y < 0) (splitClass m (hi % p) p (a / 2 ^ (S - 1) % 2 = 1) (a % 2 ^ (S - 1) ≠ 0)) (hi / p % 2 = 1)
      then hi / p + 1 else hi / p)

/-- The split remainder has the class of the whole one, but for an exact value under a nearest mode with `p = 1`,
where it reads `below` instead of `zero`: neither moves the quotient. -/
theorem splitClass_eq (m : Mode) {r p T R : ℕ} (hT : 0 < T) (hr : r < p) (hR : R < 2 * T) :
    splitClass m r p (R / T % 2 = 1) (R % T ≠ 0) = classify m (r * (2 * T) + R) (p * (2 * T))
      ∨ (m.isNearest = true ∧ splitClass m r p (R / T % 2 = 1) (R % T ≠ 0) = .below
          ∧ classify m (r * (2 * T) + R) (p * (2 * T)) = .zero) := by
  obtain ⟨d, rfl⟩ : ∃ d, p = r + d := ⟨p - r, by omega⟩
  have hd : 0 < d := by omega
  have hRT : R = T * (R / T) + R % T := (Nat.div_add_mod R T).symm
  have hlt : R % T < T := Nat.mod_lt _ hT
  have hq : R / T < 2 := by rw [Nat.div_lt_iff_lt_mul hT]; omega
  -- the bits of R
  have bits : (decide (R / T % 2 = 1) = true ∧ R = T + R % T) ∨ (decide (R / T % 2 = 1) = false ∧ R = R % T) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hq) with h | h
    · right; rw [h] at hRT; simp only [h]; constructor
      · decide
      · omega
    · left; rw [h] at hRT; simp only [h]; constructor
      · decide
      · omega
  have hX : (r + d) * (2 * T) = r * (2 * T) + d * (2 * T) := by ring
  have hc1 : d < r → d * (2 * T) + 2 * T ≤ r * (2 * T) := fun h => by nlinarith
  have hc2 : r + 2 ≤ d → r * (2 * T) + 4 * T ≤ d * (2 * T) := fun h => by nlinarith
  have hc3 : r + 1 = d → r * (2 * T) + 2 * T = d * (2 * T) := fun h => by rw [← h]; ring
  have hc4 : r = d → r * (2 * T) = d * (2 * T) := fun h => by rw [h]
  have hr0 : r ≠ 0 → 2 * T ≤ r * (2 * T) := fun h => Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
  have hr1 : r = 0 → r * (2 * T) = 0 := fun h => by simp [h]
  have hst : decide (R % T ≠ 0) = true ∧ R % T ≠ 0 ∨ decide (R % T ≠ 0) = false ∧ R % T = 0 := by
    by_cases h : R % T = 0 <;> simp [h]
  unfold splitClass classify
  rw [hX]
  generalize r * (2 * T) = X at *
  generalize d * (2 * T) = Y at *
  generalize R % T = ρ at *
  simp only [Nat.add_sub_cancel_left]
  rcases bits with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hst with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [h₁, h₃] <;>
    by_cases hm : m.isNearest = true <;>
    simp only [hm, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, and_true, and_false, or_false,
      ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] <;>
    split_ifs <;> first | rfl | (left; rfl) | (right; exact ⟨rfl, rfl⟩) | (exfalso; omega)

/-- `fast_index` is the rounded division. -/
theorem fastIndex_eq (m : Mode) (y : ℤ) {Q p S : ℕ} (hQ : 0 < Q) (hp : 0 < p) (hS : 0 < S) :
    fastIndex m y Q p S = roundedDiv m (y * Q) (p * 2 ^ S) := by
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  have hneg : (decide (y * (Q : ℤ) < 0)) = decide (y < 0) := by
    have : (0 : ℤ) < Q := by exact_mod_cast hQ
    by_cases h : y < 0
    · simp [h, mul_neg_of_neg_of_pos h this]
    · simp only [h, decide_false, decide_eq_false_iff_not, not_lt]; nlinarith
  have habs : (y * (Q : ℤ)).natAbs = y.natAbs * Q := by simp [Int.natAbs_mul]
  set a := y.natAbs * Q with ha
  have e2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
  have hdiv : a / (p * 2 ^ (s + 1)) = a / 2 ^ (s + 1) / p := by rw [mul_comm, Nat.div_div_eq_div_mul]
  have hmod : a % (p * 2 ^ (s + 1)) = a / 2 ^ (s + 1) % p * (2 * 2 ^ s) + a % (2 * 2 ^ s) := by
    rw [mul_comm p, Nat.mod_mul, e2]; ring
  have hb : a / 2 ^ s % 2 = (a % (2 * 2 ^ s)) / 2 ^ s % 2 := by
    rw [mul_comm 2, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hst : a % 2 ^ s = a % (2 * 2 ^ s) % 2 ^ s := by rw [Nat.mod_mul_left_mod]
  unfold fastIndex roundedDiv
  simp only [hneg, habs, ← ha, hdiv, hmod, Nat.add_sub_cancel]
  rw [hb, hst]
  rw [e2]
  rcases splitClass_eq m (T := 2 ^ s) (by positivity) (Nat.mod_lt (a / (2 * 2 ^ s)) hp)
    (Nat.mod_lt a (by positivity : 0 < 2 * 2 ^ s)) with h | ⟨hm, h₁, h₂⟩
  · rw [h]
  · rw [h₁, h₂]
    cases m <;> simp [Mode.isNearest] at hm <;> simp [roundsAway]

/-- So it is `exact_index` wherever `decide` takes it. -/
theorem Out.fastIndex_eq_exactIndex (o : Out) (y : ℤ) {Q shift S : ℕ} (hq : o.q = Q * 2 ^ shift) (hS : 0 < S) :
    fastIndex o.mode y Q o.p S = o.exactIndex y (S + shift) := by
  have hp : (o.p : ℝ) ≠ 0 := by exact_mod_cast o.hp.ne'
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun h => by have := o.hq; simp [hq, h] at this
  rw [fastIndex_eq _ _ hQ o.hp hS, o.exactIndex_eq, roundedDiv_eq _ _ (Nat.mul_pos o.hp (by positivity)), Out.index, hq]
  congr 1
  have : (2 : ℝ) ^ (-((S : ℤ) + shift)) = (2 ^ S * 2 ^ shift)⁻¹ := by
    rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [this]; push_cast; field_simp

/-! ## `decide` -/

/-- `decide`: the index when both ends of the interval round to one slot, or both lie past one end of the range.
(`decide` answers "undecided" to an error past `int64` in a one-limb approx too; this one may decide there.) -/
def Out.decide (o : Out) (a : Approx) : Option ℤ :=
  if a.error = 0 then some (o.exactIndex a.value a.scale)
  else if a.error = 2 ^ 64 - 1 then none
  else
    let lo := o.exactIndex (a.value - a.error) a.scale
    let hi := o.exactIndex (a.value + a.error) a.scale
    if lo = hi ∨ (o.policy ≠ .wrap ∧ ((lo < o.first ∧ hi < o.first) ∨ (o.last < lo ∧ o.last < hi))) then some lo
    else none

theorem Approx.Holds.le {a : Approx} {y : ℝ} (h : a.Holds y) :
    ((a.value - a.error : ℤ) : ℝ) * 2 ^ (-a.scale) ≤ y ∧ y ≤ ((a.value + a.error : ℤ) : ℝ) * 2 ^ (-a.scale) := by
  have hs : (0 : ℝ) < 2 ^ a.scale := by positivity
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [zpow_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hs, le_div_iff₀ hs]
  push_cast; constructor <;> linarith

/-- **`decide` is sound**: the slot it gives is stored as the rounded true value is. -/
theorem Out.decide_sound (o : Out) {a : Approx} {y : ℝ} (h : a.Holds y) {j : ℤ} (hj : o.decide a = some j) :
    o.store j = o.correct y := by
  obtain ⟨h₁, h₂⟩ := h.le
  have lo := round_mono o.mode (o.index_mono h₁)
  have hi := round_mono o.mode (o.index_mono h₂)
  rw [← o.exactIndex_eq] at lo hi
  have hr := o.hr
  simp only [Out.decide] at hj
  split_ifs at hj with h₀ h₃ h₄
  · simp only [h₀, Nat.cast_zero, sub_zero, add_zero, Option.some.injEq] at lo hi hj
    rw [Out.correct, ← hj]; congr 1; omega
  · rw [Option.some.injEq] at hj
    rw [Out.correct]
    rcases h₄ with h₄ | ⟨hw, ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩⟩
    · congr 1; omega
    · unfold Out.store
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      cases hpol : o.policy <;> simp_all
    · unfold Out.store
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      cases hpol : o.policy <;> simp_all

/-! ## `decide_fast` -/

/-- 1 where a mode rounds a magnitude up, for a value that is no tie and no integer. -/
def Mode.up (m : Mode) (neg : Bool) : ℕ :=
  match m, neg with
  | .floor, true | .ceil, false => 1
  | _, _ => 0

/-- `decide_fast` for a `K`-limb approx with an error above 0, and a notch `p/(Q·2^shift)`.
On the magnitude `u = |value|·Q`, plus half a slot for the nearest modes, the slots are the cells
`[j·D, (j + 1)·D)`, `D = p·2^S`; it decides when `u ∓ error·Q` lie strictly inside one cell. -/
def Out.decideFast (o : Out) (K Q shift : ℕ) (a : Approx) : Option ℤ :=
  let cap := 2 ^ (64 * (K + 1)) -- the limbs of u
  let S := (a.scale - shift).toNat
  let near := o.mode.isNearest
  if near ∧ 64 * (K + 1) ≤ S - 1 then none
  else
    let half := o.p * 2 ^ (S - 1) % cap -- its limbs past the last are dropped
    let u := a.value.natAbs * Q + if near then half else 0
    let E := a.error * Q
    if cap ≤ u ∨ u < E ∨ cap ≤ u + E then none
    else
      let hl := (u - E) / 2 ^ S
      let hh := (u + E) / 2 ^ S
      if o.p - hl % o.p ≤ hh - hl then none
      else if hl % o.p = 0 ∧ (u - E) % 2 ^ S = 0 then none
      else
        some (signed (a.value < 0) (hl / o.p + o.mode.up (a.value < 0)))

/-- What the tests of `decide_fast` say: both ends lie strictly inside the cell `B = ⌊lo/2^S⌋ / p`. -/
theorem cell_bounds {lo hi p T : ℕ} (hT : 0 < T) (hp : 0 < p) (hle : lo ≤ hi)
    (h₁ : hi / T - lo / T < p - lo / T % p) (h₂ : ¬(lo / T % p = 0 ∧ lo % T = 0)) :
    lo / T / p * (p * T) < lo ∧ hi < (lo / T / p + 1) * (p * T) := by
  have e₁ := Nat.div_add_mod lo T
  have e₂ := Nat.div_add_mod (lo / T) p
  have e₃ := Nat.lt_div_mul_add (a := hi) hT
  have l₁ := Nat.mod_lt lo hT
  have l₂ := Nat.mod_lt (lo / T) hp
  have mono := Nat.div_le_div_right (c := T) hle
  generalize lo / T / p = B at *
  generalize lo / T % p = r at *
  generalize lo / T = hl at *
  generalize hi / T = hh at *
  generalize lo % T = l at *
  constructor
  · have : T * hl = B * (p * T) + r * T := by rw [← e₂]; ring
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have : l ≠ 0 := fun h => h₂ ⟨hr, h⟩
      omega
    · have : T ≤ r * T := Nat.le_mul_of_pos_left _ hr
      omega
  · have : hh + 1 ≤ (B + 1) * p := by
      have : (B + 1) * p = p * B + p := by ring
      omega
    calc hi < hh * T + T := e₃
      _ = (hh + 1) * T := by ring
      _ ≤ (B + 1) * p * T := Nat.mul_le_mul_right _ this
      _ = _ := by ring

/-- A value within less than ½ of a cell's integer, by its magnitude. -/
theorem round_cell_near {m : Mode} (hm : m.isNearest = true) (neg : Bool) {t : ℝ} {B : ℕ} (h : |t - B| < 1 / 2) :
    round m (if neg then -t else t) = signed neg (B + m.up neg) := by
  have hu : m.up neg = 0 := by cases m <;> simp [Mode.isNearest] at hm <;> simp [Mode.up]
  rw [hu, add_zero]
  apply round_near hm
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  cases neg <;> simp [signed] <;> rw [abs_lt] <;> constructor <;> linarith

/-- A value strictly inside a cell between two integers, by its magnitude. -/
theorem round_cell_inside {m : Mode} (hm : m.isNearest = false) (neg : Bool) {t : ℝ} {B : ℕ} (h₁ : (B : ℝ) < t)
    (h₂ : t < B + 1) : round m (if neg then -t else t) = signed neg (B + m.up neg) := by
  cases neg
  · have := round_inside hm (x := t) (j := B) (by push_cast; linarith) (by push_cast; linarith)
    simp only [Bool.false_eq_true, ite_false, this]
    cases m <;> simp [Mode.isNearest] at hm <;> simp [signed, Mode.fromFloor, Mode.up]
  · have := round_inside hm (x := -t) (j := -(B : ℤ) - 1) (by push_cast; linarith) (by push_cast; linarith)
    simp only [ite_true, this]
    cases m <;> simp [Mode.isNearest] at hm <;> simp [signed, Mode.fromFloor, Mode.up] <;> omega

/-- **`decide_fast` is sound**: the index it gives is the rounded true value. -/
theorem Out.decideFast_sound (o : Out) {K Q shift : ℕ} (hQ : o.q = Q * 2 ^ shift) {a : Approx}
    (hS : shift < a.scale) {y : ℝ} (h : a.Holds y) {j : ℤ} (hj : o.decideFast K Q shift a = some j) :
    j = round o.mode (o.index y) := by
  obtain ⟨S, hS'⟩ : ∃ S : ℕ, a.scale = S + shift := ⟨(a.scale - shift).toNat, by omega⟩
  have hS₀ : 0 < S := by omega
  have hSn : (a.scale - shift).toNat = S := by omega
  have hp := o.hp
  have hp' : (0 : ℝ) < o.p := by exact_mod_cast hp
  have hT : (0 : ℝ) < 2 ^ S := by positivity
  have hD : (0 : ℝ) < o.p * 2 ^ S := by positivity
  have hQ₀ : (0 : ℝ) ≤ Q := by positivity
  -- the index t, times D, is the scaled true value z times Q
  have ht : o.index y * (o.p * 2 ^ S) = y * 2 ^ a.scale * Q := by
    have : (2 : ℝ) ^ a.scale = 2 ^ S * 2 ^ shift := by
      rw [hS', zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [Out.index, hQ, this]; push_cast; field_simp
  have hz := h
  unfold Approx.Holds at hz
  generalize y * 2 ^ a.scale = z at *
  generalize o.index y = t at *
  -- the same for the magnitude: t' = ±t
  set neg : Bool := Decidable.decide (a.value < 0) with hneg
  set t' : ℝ := if neg then -t else t with ht'
  have hmag : |t' * (o.p * 2 ^ S) - a.value.natAbs * Q| ≤ a.error * Q := by
    have : t' * (o.p * 2 ^ S) - a.value.natAbs * Q = (if neg then -1 else 1) * ((z - a.value) * Q) := by
      by_cases hv : a.value < 0
      · have hv' : (a.value : ℝ) < 0 := by exact_mod_cast hv
        have e : (a.value.natAbs : ℝ) = -a.value := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg hv']
        simp only [ht', hneg, hv, decide_true, ite_true, e, neg_mul, ht]; ring
      · have hv' : (0 : ℝ) ≤ a.value := by exact_mod_cast not_lt.1 hv
        have e : (a.value.natAbs : ℝ) = a.value := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hv']
        simp only [ht', hneg, hv, decide_false, Bool.false_eq_true, ite_false, e, ht]; ring
    rw [this, abs_mul, abs_mul, abs_of_nonneg hQ₀]
    have : |(if neg then -1 else 1 : ℝ)| = 1 := by cases neg <;> simp
    rw [this, one_mul]; gcongr
  have hback : t = if neg then -t' else t' := by cases hn : neg <;> simp [ht', hn]
  obtain ⟨hm₁, hm₂⟩ := abs_le.1 hmag
  have hB : ∀ B : ℕ, ((B * (o.p * 2 ^ S) : ℕ) : ℝ) = B * (o.p * 2 ^ S) := fun B => by push_cast; ring
  simp only [Out.decideFast, hSn, ← hneg] at hj
  rw [hback]
  by_cases hnear : o.mode.isNearest = true
  · simp only [hnear, ite_true, true_and] at hj
    split_ifs at hj with g₁ g₂ g₃ g₄
    rw [Option.some.injEq] at hj
    rw [← hj]
    push Not at g₁ g₂ g₃
    obtain ⟨g₅, g₆, g₇⟩ := g₂
    refine (round_cell_near hnear neg ?_).symm
    have half : (o.p : ℝ) * 2 ^ S = 2 * (o.p * 2 ^ (S - 1)) := by
      obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    by_cases hc : o.p * 2 ^ (S - 1) < 2 ^ (64 * (K + 1))
    · rw [Nat.mod_eq_of_lt hc] at g₃ g₄ g₆ ⊢
      obtain ⟨c₁, c₂⟩ := cell_bounds (by positivity : 0 < 2 ^ S) hp (by omega) g₃ g₄
      generalize (a.value.natAbs * Q + o.p * 2 ^ (S - 1) - a.error * Q) / 2 ^ S / o.p = B at *
      have c₁' : B * (o.p * 2 ^ S) + a.error * Q < a.value.natAbs * Q + o.p * 2 ^ (S - 1) := by omega
      have r₁ : (B : ℝ) * (o.p * 2 ^ S) + a.error * Q < a.value.natAbs * Q + o.p * 2 ^ (S - 1) := by exact_mod_cast c₁'
      have r₂ : (a.value.natAbs : ℝ) * Q + o.p * 2 ^ (S - 1) + a.error * Q < (B + 1) * (o.p * 2 ^ S) := by
        exact_mod_cast c₂
      rw [abs_lt]
      constructor
      · have : (B - 1 / 2) * (o.p * 2 ^ S) < t' * ((o.p : ℝ) * 2 ^ S) := by linarith
        have := lt_of_mul_lt_mul_right this hD.le
        linarith
      · have : t' * ((o.p : ℝ) * 2 ^ S) < (B + 1 / 2) * (o.p * 2 ^ S) := by linarith
        have := lt_of_mul_lt_mul_right this hD.le
        linarith
    · -- half a slot passes the limbs: the value rounds to 0, and so does the index without the dropped limbs
      push Not at hc
      generalize o.p * 2 ^ (S - 1) % 2 ^ (64 * (K + 1)) = w at *
      have hz₀ : (a.value.natAbs * Q + w - a.error * Q) / 2 ^ S / o.p = 0 := by
        rw [Nat.div_div_eq_div_mul]
        apply Nat.div_eq_of_lt
        have : 2 ^ (S - 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : o.p * 2 ^ (S - 1) ≤ o.p * 2 ^ S := Nat.mul_le_mul_left _ this
        have : 2 ^ S * o.p = o.p * 2 ^ S := by ring
        omega
      rw [hz₀]
      have r₁ : a.value.natAbs * Q + a.error * Q < o.p * 2 ^ (S - 1) := by omega
      have r₂ : (a.value.natAbs : ℝ) * Q + a.error * Q < o.p * 2 ^ (S - 1) := by exact_mod_cast r₁
      have r₃ : (0 : ℝ) ≤ a.value.natAbs * Q := by positivity
      rw [abs_lt]
      constructor
      · have : (-(1 / 2)) * (o.p * 2 ^ S) < t' * ((o.p : ℝ) * 2 ^ S) := by linarith
        have := lt_of_mul_lt_mul_right this hD.le
        simp; linarith
      · have : t' * ((o.p : ℝ) * 2 ^ S) < (1 / 2) * (o.p * 2 ^ S) := by linarith
        have := lt_of_mul_lt_mul_right this hD.le
        simp; linarith
  · have hnear' : o.mode.isNearest = false := by simpa using hnear
    simp only [hnear', Bool.false_eq_true, ite_false, false_and, add_zero] at hj
    split_ifs at hj with g₂ g₃ g₄
    rw [Option.some.injEq] at hj
    rw [← hj]
    push Not at g₂ g₃
    obtain ⟨g₅, g₆, g₇⟩ := g₂
    obtain ⟨c₁, c₂⟩ := cell_bounds (by positivity : 0 < 2 ^ S) hp (by omega) g₃ g₄
    generalize (a.value.natAbs * Q - a.error * Q) / 2 ^ S / o.p = B at *
    have c₁' : B * (o.p * 2 ^ S) + a.error * Q < a.value.natAbs * Q := by omega
    have r₁ : (B : ℝ) * (o.p * 2 ^ S) + a.error * Q < a.value.natAbs * Q := by exact_mod_cast c₁'
    have r₂ : (a.value.natAbs : ℝ) * Q + a.error * Q < (B + 1) * (o.p * 2 ^ S) := by exact_mod_cast c₂
    refine (round_cell_inside hnear' neg ?_ ?_).symm
    · exact lt_of_mul_lt_mul_right (by linarith : (B : ℝ) * (o.p * 2 ^ S) < t' * (o.p * 2 ^ S)) hD.le
    · exact lt_of_mul_lt_mul_right (by linarith : t' * (o.p * 2 ^ S) < ((B : ℝ) + 1) * (o.p * 2 ^ S)) hD.le

end Libq
