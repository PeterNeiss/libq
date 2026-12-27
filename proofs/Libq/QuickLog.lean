module

public import Libq.DDLog
public import Libq.QuickTrig

/-!
# The quick kernel of log

`quick_log_value` (include/q/math/detail/dd.hpp) of a double x > 0: x = 2^e·z with z in [11/16, 11/8), a factor R near 1/z
from a table, and t = z·R − 1, which is a double. ln x = (e·ln 2 − ln R) + ln(1 + t), and the first sum's high part is exact.
In every build the parts' sum lies within `8·10^-23`.
-/

@[expose] public section

namespace Libq
open Real Finset

/-! ## The table -/

/-- `quick_log_reciprocal`: R of step i, times 2^8. -/
def quickLogNum (i : ℕ) : ℕ :=
  if i < 160 then (2 * 256 * 1024 / (704 + 2 * i + 1) + 1) / 2 else 2 * ((2 * 128 * 512 / (2 * (i + 96) + 1) + 1) / 2)
/-- −ln R at scale 152, and the multiple of 2^-42 next to it. -/
def quickLogFixed (i : ℕ) : ℤ := if quickLogNum i = 256 then 0 else -(logCore 8 (quickLogNum i / 256) 140).value
def quickLogHigh (i : ℕ) : ℤ := (quickLogFixed i + 2 ^ 109) / 2 ^ 110

/-- `Ln2Hi` and `Ln2Lo`. -/
def quickLn2Hi : ℚ := 3048493539143 / 2 ^ 42
def quickLn2Lo : ℚ := 544487923021427 / 2 ^ 93
/-- The coefficients of (ln(1 + t) − t + t²/2)/t³. -/
def quickLogA (k : ℕ) : ℚ := (-1) ^ k / ((k + 3 : ℕ) : ℚ)

/-! ## The code -/

section
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α]
/-- x = 2^e·z with z in [11/16, 11/8), and the step of z. -/
def quickLogExp (x : α) : ℤ := let e := Int.log 2 x; if x / 2 ^ e < 11 / 8 then e else e + 1
def quickLogStep (z : α) : ℕ := if z < 1 then ⌊z * 512⌋₊ - 352 else ⌊z * 256⌋₊ - 96
end

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def quickLogCoef (k : ℕ) : α := b.rnd ((-1) ^ k / ((k + 3 : ℕ) : α))
/-- The entry's high and low part. -/
def quickLogTable (i : ℕ) : DD α :=
  ⟨(quickLogHigh i : α) / 2 ^ 42, (b.ofFixed (quickLogFixed i - quickLogHigh i * 2 ^ 110) 152).hi⟩
/-- From R, its entry, e and z, of a number z·2^e·(1 + δ). -/
def quickLogAt (R : α) (r : DD α) (e z δ : α) : QuickParts α :=
  let t := b.rnd (z * R - 1)
  let hi := b.rnd (e * (quickLn2Hi : α) + r.hi)
  let s := b.fastTwoSum hi t
  let lo := b.rnd (e * (quickLn2Lo : α) + b.rnd (b.rnd (r.lo + s.lo) + δ))
  ⟨s.hi, b.rnd (-1 / 2 * t), t, b.rnd (b.rnd (b.rnd (t * t) * t) * b.horner b.quickLogCoef t 7 0 + lo)⟩
/-- `quick_log_of`, with the table as an argument. -/
def quickLogOfWith [FloorSemiring α] (table : ℕ → DD α) (x δ : α) : QuickParts α :=
  let z := x / 2 ^ quickLogExp x
  let i := quickLogStep z
  b.quickLogAt ((quickLogNum i : α) / 256) (table i) (quickLogExp x) z δ
def quickLogOf [FloorSemiring α] : α → α → QuickParts α := b.quickLogOfWith b.quickLogTable
/-- `quick_log_value`: δ = 0. -/
def quickLogPartsWith [FloorSemiring α] (table : ℕ → DD α) (x : α) : QuickParts α := b.quickLogOfWith table x 0
def quickLogParts [FloorSemiring α] : α → QuickParts α := b.quickLogPartsWith b.quickLogTable
/-- Its value as a pair. -/
def quickLog [FloorSemiring α] (x : α) : DD α :=
  let v := b.quickLogParts x
  ⟨v.p, b.rnd (v.a * v.e + v.r)⟩

end Machine

/-! ## The table's facts -/

/-- Below z = 1: R is 1 or past it, and both ends of the step stay within 374/2^17 of 1/R. -/
theorem quickLogNum_low : ∀ i < 160, (quickLogNum i = 256 ∨ 257 ≤ quickLogNum i) ∧ quickLogNum i ≤ 372
    ∧ |((352 + i) * quickLogNum i : ℤ) - 131072| ≤ 374 ∧ |((353 + i) * quickLogNum i : ℤ) - 131072| ≤ 374 := by
  decide +kernel
theorem quickLogNum_high : ∀ i < 256, 160 ≤ i → (quickLogNum i = 256 ∨ quickLogNum i ≤ 254) ∧ 186 ≤ quickLogNum i ∧ 2 ∣ quickLogNum i
    ∧ |((96 + i) * quickLogNum i : ℤ) - 65536| ≤ 436 ∧ |((97 + i) * quickLogNum i : ℤ) - 65536| ≤ 436 := by
  decide +kernel

theorem quickLogNum_range {i : ℕ} (hi : i < 256) : 186 ≤ quickLogNum i ∧ quickLogNum i ≤ 372 := by
  rcases Nat.lt_or_ge i 160 with h | h
  · obtain ⟨h₁, h₂, -⟩ := quickLogNum_low i h; omega
  · obtain ⟨h₁, h₂, -⟩ := quickLogNum_high i hi h; omega

theorem quickLogNum_log {i : ℕ} (hi : i < 256) : |log ((quickLogNum i : ℝ) / 256)| ≤ 0.4055 := by
  obtain ⟨h₁, h₂⟩ := quickLogNum_range hi
  have h₁ : (186 : ℝ) ≤ quickLogNum i := by exact_mod_cast h₁
  have h₂ : (quickLogNum i : ℝ) ≤ 372 := by exact_mod_cast h₂
  have up : log ((quickLogNum i : ℝ) / 256) ≤ log 1.5 := log_le_log (by positivity) (by linarith)
  have lo : log (1.5)⁻¹ ≤ log ((quickLogNum i : ℝ) / 256) := log_le_log (by norm_num) (by norm_num; linarith)
  rw [log_inv] at lo
  have := log_three_halves
  rw [abs_le]; constructor <;> linarith

/-- An entry: a multiple of 2^-42, and a small double, which together lie within 10^-28 of −ln R. -/
theorem quickLogTable_near (b : Build) {i : ℕ} (hi : i < 256) :
    IsDouble (b.quickLogTable i).lo ∧ |(b.quickLogTable i).lo| ≤ 1.2e-13 ∧ (quickLogNum i = 256 → quickLogHigh i = 0)
      ∧ |(b.quickLogTable i).val + log ((quickLogNum i : ℝ) / 256)| ≤ 1e-28 := by
  have hU := U_val
  have P : (0 : ℝ) < 2 ^ 152 := by positivity
  obtain ⟨n₁, n₂⟩ := quickLogNum_range hi
  have fixed : |(quickLogFixed i : ℝ) / 2 ^ 152 + log ((quickLogNum i : ℝ) / 256)| ≤ 18 / 2 ^ 152 := by
    unfold quickLogFixed
    split_ifs with h
    · rw [h]; norm_num
    have hold := logCore_holds (bits := 8) (W := 140) (by norm_num) (by decide) (x := (quickLogNum i : ℚ) / 256) (by positivity)
    have sc : (logCore 8 ((quickLogNum i : ℚ) / 256) 140).scale = (152 : ℕ) := rfl
    have er : (logCore 8 ((quickLogNum i : ℚ) / 256) 140).error ≤ 18 := by
      have q₁ : (186 : ℚ) ≤ quickLogNum i := by exact_mod_cast n₁
      have q₂ : (quickLogNum i : ℚ) ≤ 372 := by exact_mod_cast n₂
      have e₁ : -1 ≤ Int.log 2 ((quickLogNum i : ℚ) / 256) :=
        (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by positivity)).1 (by norm_num; linarith)
      have e₂ : Int.log 2 ((quickLogNum i : ℚ) / 256) < 1 :=
        (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by positivity)).1 (by norm_num; linarith)
      unfold logCore logExact
      dsimp only
      split_ifs <;> omega
    unfold Approx.Holds at hold
    rw [sc] at hold
    have er' : ((logCore 8 ((quickLogNum i : ℚ) / 256) 140).error : ℝ) ≤ 18 := by exact_mod_cast er
    rw [zpow_natCast] at hold
    push_cast at hold ⊢
    have := hold.trans er'
    generalize ((logCore 8 ((quickLogNum i : ℚ) / 256) 140).value : ℝ) = V at *
    rw [show -V / 2 ^ 152 + log ((quickLogNum i : ℝ) / 256) = (log ((quickLogNum i : ℝ) / 256) * 2 ^ 152 - V) / 2 ^ 152 by
      field_simp; ring, abs_div, abs_of_pos P]
    gcongr
  -- the split
  set y := quickLogFixed i
  have hH : quickLogHigh i = (y + 2 ^ 109) / 2 ^ 110 := rfl
  set H := quickLogHigh i
  have rest : |(y - H * 2 ^ 110 : ℤ)| ≤ 2 ^ 109 := by rw [abs_le]; constructor <;> omega
  have rest' : |((y - H * 2 ^ 110 : ℤ) : ℝ) / 2 ^ 152| ≤ 1 / 2 ^ 43 := by
    have : |((y - H * 2 ^ 110 : ℤ) : ℝ)| ≤ 2 ^ 109 := by exact_mod_cast rest
    rw [abs_div, abs_of_pos P, div_le_iff₀ P]
    refine this.trans (by norm_num)
  obtain ⟨o₁, o₂⟩ := ofFixed_err b (y - H * 2 ^ 110) (S := 152) (by norm_num)
  have near := o₁.hi_near
  have el : (b.quickLogTable i).lo = (b.ofFixed (y - H * 2 ^ 110) 152).hi := rfl
  have eh : (b.quickLogTable i).hi = (H : ℝ) / 2 ^ 42 := rfl
  set d := b.ofFixed (y - H * 2 ^ 110) 152
  have v := abs_sub_abs_le_abs_sub d.val (((y - H * 2 ^ 110 : ℤ) : ℝ) / 2 ^ 152)
  have w := abs_sub_abs_le_abs_sub d.hi d.val
  have cut : |d.hi - ((y - H * 2 ^ 110 : ℤ) : ℝ) / 2 ^ 152| ≤ 5e-29 := by
    refine (abs_sub_le _ d.val _).trans ?_
    rw [hU] at near; norm_num at *; linarith
  refine ⟨by rw [el]; exact o₁.hi, ?_, fun h => ?_, ?_⟩
  · rw [el]; have := abs_sub_abs_le_abs_sub d.hi (((y - H * 2 ^ 110 : ℤ) : ℝ) / 2 ^ 152); norm_num at *; linarith
  · have : y = 0 := ite_eq_left h
    rw [hH, this]; norm_num
  · unfold DD.val
    rw [el, eh]
    have e : (H : ℝ) / 2 ^ 42 + d.hi + log ((quickLogNum i : ℝ) / 256)
        = (d.hi - ((y - H * 2 ^ 110 : ℤ) : ℝ) / 2 ^ 152) + ((y : ℝ) / 2 ^ 152 + log ((quickLogNum i : ℝ) / 256)) := by
      push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    norm_num at *; linarith

theorem quickLn2_near : |((quickLn2Hi : ℚ) : ℝ) + ((quickLn2Lo : ℚ) : ℝ) - log 2| ≤ 3e-31 := by
  have h := ln2Q_err (W := 136) (by norm_num)
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  have c : |(quickLn2Hi + quickLn2Lo) * 2 ^ 136 - (ln2Q 136 : ℤ)| ≤ 2 * 10 ^ 10 := by decide +kernel
  have c' := (Rat.cast_le (K := ℝ)).2 c
  push_cast [Rat.cast_abs] at c'
  have : |(((quickLn2Hi : ℚ) : ℝ) + ((quickLn2Lo : ℚ) : ℝ) - log 2) * 2 ^ 136| ≤ 2 * 10 ^ 10 + 1 := by
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add c' h))
    congr 1; ring
  rw [abs_mul, abs_of_pos P, ← le_div_iff₀ P] at this
  exact this.trans (by norm_num)

/-! ## The reduction -/

theorem quickLogExp_spec {x : ℝ} (hx : 0 < x) : 11 / 16 ≤ x / 2 ^ quickLogExp x ∧ x / 2 ^ quickLogExp x < 11 / 8 := by
  have l₁ := Int.zpow_log_le_self (b := 2) (by norm_num) hx
  have l₂ := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
  push_cast at l₁ l₂
  unfold quickLogExp
  dsimp only
  set e := Int.log 2 x
  have P : (0 : ℝ) < 2 ^ e := by positivity
  have Q : (2 : ℝ) ^ (e + 1) = 2 ^ e * 2 := by rw [zpow_add₀ (by norm_num)]; norm_num
  split_ifs with h
  · exact ⟨by rw [le_div_iff₀ P]; linarith, h⟩
  · rw [not_lt, le_div_iff₀ P] at h
    rw [Q] at l₂ ⊢
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith

/-- **The reduced argument** t = z·R − 1 is a double, and so is half of it; and unless R is 1, ln R is larger. -/
theorem quickLogRest {z : ℝ} (hz : IsDouble z) (z₁ : 11 / 16 ≤ z) (z₂ : z < 11 / 8) :
    let n := quickLogNum (quickLogStep z)
    quickLogStep z < 256 ∧ IsDouble (z * ((n : ℝ) / 256) - 1) ∧ IsDouble (-1 / 2 * (z * ((n : ℝ) / 256) - 1))
      ∧ |z * ((n : ℝ) / 256) - 1| ≤ 0.006653 ∧ (n = 256 ∨ |z * ((n : ℝ) / 256) - 1| + 0.001 ≤ |log ((n : ℝ) / 256)|) := by
  have far : ∀ n : ℕ, 186 ≤ n → n ≤ 372 → (n ≤ 254 → 0.0078 ≤ |log ((n : ℝ) / 256)|) ∧ (257 ≤ n → 0.00389 ≤ |log ((n : ℝ) / 256)|) :=
    fun n h₁ _ => by
    have h₁ : (186 : ℝ) ≤ n := by exact_mod_cast h₁
    have p : (0 : ℝ) < n / 256 := by positivity
    constructor <;> intro h
    · have h : (n : ℝ) ≤ 254 := by exact_mod_cast h
      have := log_le_sub_one_of_pos p
      refine le_trans ?_ (neg_le_abs _); linarith
    · have h : (257 : ℝ) ≤ n := by exact_mod_cast h
      have := one_sub_inv_le_log_of_pos p
      have i : ((n : ℝ) / 256)⁻¹ ≤ 256 / 257 := by
        rw [inv_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      refine le_trans ?_ (le_abs_self _); norm_num at *; linarith
  -- a multiple of 2^k of at most 2^52·2^k
  have dbl : ∀ (k : ℤ) (y : ℝ), -1000 ≤ k → Mult k y → |y| ≤ 2 ^ 53 * 2 ^ k → IsDouble y ∧ IsDouble (-1 / 2 * y) := fun k y hk m h => by
    refine ⟨m.double (by omega) h, ?_⟩
    have two : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
    have half : Mult (k - 1) (-1 / 2 * y) := by
      obtain ⟨n, rfl⟩ := m
      exact ⟨-n, by rw [two]; push_cast; ring⟩
    refine half.double (by omega) ?_
    rw [two] at h
    rw [abs_mul]; norm_num at h ⊢; linarith
  unfold quickLogStep
  split_ifs with h
  · -- below 1
    have f₁ := Nat.floor_le (show 0 ≤ z * 512 by linarith)
    have f₂ := Nat.lt_floor_add_one (z * 512)
    have g₁ : 352 ≤ ⌊z * 512⌋₊ := Nat.le_floor (by push_cast; linarith)
    have g₂ : ⌊z * 512⌋₊ < 512 := (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i, ⌊z * 512⌋₊ = 352 + i := ⟨_, (Nat.add_sub_cancel' g₁).symm⟩
    rw [hi] at f₁ f₂ ⊢
    rw [Nat.add_sub_cancel_left]
    obtain ⟨n₁, n₂, c₁, c₂⟩ := quickLogNum_low i (by omega)
    set n := quickLogNum i
    have c₁' : |((352 + i : ℝ) * n) - 131072| ≤ 374 := by exact_mod_cast c₁
    have c₂' : |((353 + i : ℝ) * n) - 131072| ≤ 374 := by exact_mod_cast c₂
    obtain ⟨c₃, c₄⟩ := abs_le.1 c₁'; obtain ⟨c₅, c₆⟩ := abs_le.1 c₂'
    push_cast at f₁ f₂
    have n₀ : (0 : ℝ) ≤ n := by positivity
    have m₁ := mul_le_mul_of_nonneg_right f₁ n₀
    have m₂ := mul_le_mul_of_nonneg_right f₂.le n₀
    have small : |z * ((n : ℝ) / 256) - 1| ≤ 374 / 131072 := by rw [abs_le]; constructor <;> linarith
    have zm : Mult (-53) z := hz.multiple_of (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    have nm : Mult (-8) ((n : ℝ) / 256) := ⟨n, by push_cast; norm_num; ring⟩
    have tm : Mult (-61) (z * ((n : ℝ) / 256) - 1) := by
      refine Mult.sub (by simpa using zm.mul nm) ⟨2 ^ 61, ?_⟩
      norm_num
    obtain ⟨d₁, d₂⟩ := dbl _ _ (by norm_num) tm (small.trans (by norm_num))
    refine ⟨by omega, d₁, d₂, small.trans (by norm_num), n₁.imp id fun g => ?_⟩
    have := (far n (by omega) n₂).2 g
    norm_num at *; linarith
  · -- from 1 on
    push Not at h
    have f₁ := Nat.floor_le (show 0 ≤ z * 256 by linarith)
    have f₂ := Nat.lt_floor_add_one (z * 256)
    have g₁ : 256 ≤ ⌊z * 256⌋₊ := Nat.le_floor (by push_cast; linarith)
    have g₂ : ⌊z * 256⌋₊ < 352 := (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i, ⌊z * 256⌋₊ = 96 + i := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
    rw [hi] at f₁ f₂ ⊢
    rw [Nat.add_sub_cancel_left]
    obtain ⟨n₁, n₂, ⟨m, hm⟩, c₁, c₂⟩ := quickLogNum_high i (by omega) (by omega)
    have n₃ := (quickLogNum_range (i := i) (by omega)).2
    set n := quickLogNum i
    have c₁' : |((96 + i : ℝ) * n) - 65536| ≤ 436 := by exact_mod_cast c₁
    have c₂' : |((97 + i : ℝ) * n) - 65536| ≤ 436 := by exact_mod_cast c₂
    obtain ⟨c₃, c₄⟩ := abs_le.1 c₁'; obtain ⟨c₅, c₆⟩ := abs_le.1 c₂'
    push_cast at f₁ f₂
    have n₀ : (0 : ℝ) ≤ n := by positivity
    have m₁ := mul_le_mul_of_nonneg_right f₁ n₀
    have m₂ := mul_le_mul_of_nonneg_right f₂.le n₀
    have small : |z * ((n : ℝ) / 256) - 1| ≤ 436 / 65536 := by rw [abs_le]; constructor <;> linarith
    have zm : Mult (-52) z := hz.multiple_of (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
    have nm : Mult (-7) ((n : ℝ) / 256) := ⟨m, by rw [hm]; push_cast; norm_num; ring⟩
    have tm : Mult (-59) (z * ((n : ℝ) / 256) - 1) := by
      refine Mult.sub (by simpa using zm.mul nm) ⟨2 ^ 59, ?_⟩
      norm_num
    obtain ⟨d₁, d₂⟩ := dbl _ _ (by norm_num) tm (small.trans (by norm_num))
    refine ⟨by omega, d₁, d₂, small.trans (by norm_num), n₁.imp id fun g => ?_⟩
    have := (far n n₂ n₃).1 g
    norm_num at *; linarith

/-! ## The series -/

theorem quickLogCoef_err (b : Build) {k : ℕ} (hk : k < 100) :
    |b.quickLogCoef k - ((quickLogA k : ℚ) : ℝ)| ≤ ((u : ℚ) : ℝ) * |((quickLogA k : ℚ) : ℝ)| := by
  have e : ((quickLogA k : ℚ) : ℝ) = (-1) ^ k / ((k + 3 : ℕ) : ℝ) := by unfold quickLogA; push_cast; rfl
  unfold Machine.quickLogCoef
  rw [u_cast, e]
  refine b.rnd_err_normal ?_
  have k₁ : ((k + 3 : ℕ) : ℝ) ≤ 2 ^ 7 := by exact_mod_cast (by omega : k + 3 ≤ 2 ^ 7)
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-7 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = 1 / 2 ^ 7 := by norm_num
    _ ≤ _ := by gcongr

/-- t³·P(t) with seven terms against ln(1 + t) − t + t²/2. -/
theorem quickLogTail_err (b : Build) {t : ℝ} (h : |t| ≤ 0.006653) :
    |b.rnd (b.rnd (t * t) * t) * b.horner b.quickLogCoef t 7 0 - (log (1 + t) - t + t ^ 2 / 2)| ≤ 6.4e-23
      ∧ |b.rnd (b.rnd (t * t) * t) * b.horner b.quickLogCoef t 7 0| ≤ 1e-7 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 60 := by have := η_le_200; norm_num at this ⊢; linarith
  have ht : |t| ≤ ((6653 / 1000000 : ℚ) : ℝ) := by push_cast; norm_num at h ⊢; exact h
  obtain ⟨g₁, g₂⟩ := horner_err b (c := b.quickLogCoef) (a := quickLogA) (e := fun _ => u) (Dz := 0) (z' := t) (by norm_num) le_rfl
    (fun _ => by unfold u; norm_num) ht (by simp) 7 0 (fun i hi => quickLogCoef_err b (by omega))
  have v : (hornerBound quickLogA (fun _ => u) (6653 / 1000000) 0 7 0).1 ≤ 3351 / 10000
      ∧ (hornerBound quickLogA (fun _ => u) (6653 / 1000000) 0 7 0).2 ≤ 6740 / 10000 * u := by decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1
  have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  push_cast at w₁ w₂
  set g := b.horner b.quickLogCoef t 7 0
  set G := polyFrom (fun k => ((quickLogA k : ℚ) : ℝ)) t 7 0 with hG
  have G₁ : |G| ≤ 0.3351 := (g₁.trans w₁).trans (by norm_num)
  have gG : |g - G| ≤ 0.674 * U := (g₂.trans w₂).trans (by norm_num)
  have g₃ : |g| ≤ 0.33511 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at gG; linarith
  have t₀ := abs_nonneg t
  have t2 : |t * t| ≤ 4.42625e-5 := (abs_mul_le h h).trans (by norm_num)
  have z := b.rnd_err (t * t)
  set r := b.rnd (t * t)
  have r₁ := b.rnd_err (r * t)
  set rp := b.rnd (r * t)
  have T₃ : |t * t * t| ≤ 2.9448e-7 := (abs_mul_le t2 h).trans (by norm_num)
  have c₁ : |r * t - t * t * t| ≤ (U * 4.42625e-5 + η) * 0.006653 := by
    rw [← sub_mul]
    exact abs_mul_le (z.trans (by gcongr)) h
  have c₂ := abs_sub_abs_le_abs_sub (r * t) (t * t * t)
  have rp₁ : |rp - t * t * t| ≤ 5.8898e-7 * U := by
    have := abs_sub_le rp (r * t) (t * t * t)
    have e : η ≤ 1e-20 * U := ηs.trans (by rw [hU]; norm_num)
    rw [hU] at *; linarith
  -- the terms left out
  have tail := abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 10
  rw [abs_neg, sub_neg_eq_add] at tail
  have tail' : |t| ^ (10 + 1) / (1 - |t|) ≤ 1.2e-24 := by
    rw [div_le_iff₀ (by linarith)]
    calc |t| ^ (10 + 1) ≤ (0.006653 : ℝ) ^ (10 + 1) := by gcongr
      _ ≤ 1.2e-24 * (1 - 0.006653) := by norm_num
      _ ≤ _ := by gcongr
  have last : |t ^ 10 / 10| ≤ 1.7e-23 := by
    rw [abs_div, abs_pow]
    calc |t| ^ 10 / |10| ≤ (0.006653 : ℝ) ^ 10 / |10| := by gcongr
      _ ≤ _ := by norm_num
  have S : (∑ i ∈ range 10, (-t) ^ (i + 1) / ((i : ℝ) + 1)) = -(t - t ^ 2 / 2 + t * t * t * G) + t ^ 10 / 10 := by
    rw [hG, polyFrom_eq]
    norm_num [Finset.sum_range_succ, quickLogA]; ring
  rw [S] at tail
  have rp₂ := abs_sub_abs_le_abs_sub rp (t * t * t)
  refine ⟨?_, (abs_mul_le (show |rp| ≤ 2.945e-7 by rw [hU] at rp₁; linarith) g₃).trans (by norm_num)⟩
  have split : rp * g - (log (1 + t) - t + t ^ 2 / 2) = (rp - t * t * t) * g + t * t * t * (g - G)
      - (-(t - t ^ 2 / 2 + t * t * t * G) + t ^ 10 / 10 + log (1 + t)) + t ^ 10 / 10 := by ring
  rw [split]
  have m₁ := abs_mul_le rp₁ g₃
  have m₂ := abs_mul_le T₃ gG
  have m₃ := tail.trans tail'
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [hU] at m₁ m₂; linarith

/-! ## The kernel -/

/-- The high part e·ln 2 − ln R is exact: 0, or larger than t. -/
theorem quickLogBase (b : Build) {e : ℤ} (he : |e| ≤ 1001) {i : ℕ} (hi : i < 256) {t : ℝ} (ht : |t| ≤ 0.006653)
    (far : quickLogNum i = 256 ∨ |t| + 0.001 ≤ |log ((quickLogNum i : ℝ) / 256)|) :
    b.rnd ((e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + (b.quickLogTable i).hi) = (e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + (b.quickLogTable i).hi
      ∧ Leads ((e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + (b.quickLogTable i).hi) t
      ∧ |(e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + (b.quickLogTable i).hi| ≤ 700 := by
  obtain ⟨-, l₂, l₃, l₄⟩ := quickLogTable_near b hi
  have size := quickLogNum_log hi
  have eh : (b.quickLogTable i).hi = (quickLogHigh i : ℝ) / 2 ^ 42 := rfl
  have L : ((quickLn2Hi : ℚ) : ℝ) = 3048493539143 / 2 ^ 42 := by unfold quickLn2Hi; push_cast; rfl
  unfold DD.val at l₄
  set h := (b.quickLogTable i).hi
  set l := (b.quickLogTable i).lo
  set Λ := log ((quickLogNum i : ℝ) / 256)
  have e₁ : |(e : ℝ)| ≤ 1001 := by exact_mod_cast he
  obtain ⟨a₁, a₂⟩ := abs_le.1 l₄; obtain ⟨a₃, a₄⟩ := abs_le.1 l₂; obtain ⟨a₅, a₆⟩ := abs_le.1 size
  have h₁ : |h| ≤ 0.4056 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have L₁ : |((quickLn2Hi : ℚ) : ℝ)| ≤ 0.6932 := by rw [L]; norm_num [abs_le]
  have top : |(e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + h| ≤ 700 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul_le e₁ L₁) h₁).trans (by norm_num))
  have m : Mult (-42) ((e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + h) := by
    refine ⟨e * 3048493539143 + quickLogHigh i, ?_⟩
    rw [L, eh]; push_cast; norm_num; ring
  refine ⟨b.rnd_eq (m.double (by norm_num) (top.trans (by norm_num))), ?_, top⟩
  rcases eq_or_ne e 0 with rfl | e₀
  · rcases far with n | n
    · right; left; rw [eh, l₃ n]; simp
    · left
      have : |Λ| ≤ |h| + 0.0009 := by
        rw [show Λ = (h + l + Λ) - l - h by ring]
        refine (abs_sub _ _).trans ?_
        have := abs_sub (h + l + Λ) l
        norm_num at *; linarith
      rw [Int.cast_zero, zero_mul, zero_add]; linarith
  · left
    have e₂ : (1 : ℝ) ≤ |(e : ℝ)| := by exact_mod_cast Int.one_le_abs e₀
    have := abs_sub_abs_le_abs_sub ((e : ℝ) * ((quickLn2Hi : ℚ) : ℝ)) (-h)
    rw [sub_neg_eq_add, abs_neg, abs_mul] at this
    have L₂ : 0.693 ≤ |((quickLn2Hi : ℚ) : ℝ)| := by rw [L]; norm_num
    have : 1 * 0.693 ≤ |(e : ℝ)| * |((quickLn2Hi : ℚ) : ℝ)| := by gcongr
    linarith

theorem quickLogExp_le {x : ℝ} (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) : |quickLogExp x| ≤ 1001 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) x₀
  obtain ⟨z₁, z₂⟩ := quickLogExp_spec hx
  set e := quickLogExp x
  have P : (0 : ℝ) < 2 ^ e := by positivity
  rw [le_div_iff₀ P] at z₁
  rw [div_lt_iff₀ P] at z₂
  have p₀ : (0 : ℝ) < 2 ^ 1000 := by positivity
  have p₁ : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have up : (2 : ℝ) ^ e < 2 ^ (1001 : ℤ) := by
    have : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ 1000 := by rw [show (1001 : ℤ) = 1 + (1000 : ℕ) by norm_num, zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
    rw [this]; clear this; generalize (2 : ℝ) ^ 1000 = p at *; linarith
  have lo : (2 : ℝ) ^ (-1001 : ℤ) < 2 ^ e := by
    have : (2 : ℝ) ^ (-1001 : ℤ) = 1 / 2 * (1 / 2 ^ 1000) := by
      rw [show (-1001 : ℤ) = -1 + -(1000 : ℕ) by norm_num, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast, zpow_one, one_div, one_div]
    rw [this]; clear this; generalize (1 : ℝ) / 2 ^ 1000 = p at *; linarith
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 up
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 lo
  rw [abs_le]; constructor <;> omega

/-- **The quick kernel in parts**, in every build: doubles, and their exact sum's error against ln x + δ. -/
theorem quickLogOf_near (b : Build) {x δ : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) (hδ : |δ| ≤ 1e-12) :
    let v := b.quickLogOf x δ
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ |v.a * v.e| ≤ 2.22e-5 ∧ |v.r| ≤ 1.1e-7
      ∧ |v.p + (v.a * v.e + v.r) - (log x + δ)| ≤ 8e-23 := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 10 ^ 60 := by have := η_le_200; norm_num at this ⊢; linarith
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x₀
  have el := quickLogExp_le x₀ x₁
  obtain ⟨z₁, z₂⟩ := quickLogExp_spec xp
  intro v
  have ev : v = b.quickLogAt ((quickLogNum (quickLogStep (x / 2 ^ quickLogExp x)) : ℝ) / 256)
    (b.quickLogTable (quickLogStep (x / 2 ^ quickLogExp x))) (quickLogExp x) (x / 2 ^ quickLogExp x) δ := rfl
  set e := quickLogExp x
  set z := x / 2 ^ e with hz
  have P : (0 : ℝ) < 2 ^ e := by positivity
  have dz : IsDouble z := by
    obtain ⟨M, k, hM, hk, hx⟩ := hx
    have zf : z = M * 2 ^ (k - e) := by rw [hz, hx, zpow_sub₀ (by norm_num)]; ring
    refine ⟨M, k - e, hM, ?_, zf⟩
    by_contra hc
    push Not at hc
    have b₁ : (2 : ℝ) ^ (k - e) ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b₂ : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast (le_abs_self M).trans hM.le
    have : z ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by rw [zf]; gcongr
    norm_num at this; linarith
  obtain ⟨i₁, d₁, d₂, t₁, t₂⟩ := quickLogRest dz z₁ z₂
  set i := quickLogStep z
  obtain ⟨l₁, l₂, -, l₄⟩ := quickLogTable_near b i₁
  obtain ⟨n₁, -⟩ := quickLogNum_range i₁
  have R₀ : (0 : ℝ) < (quickLogNum i : ℝ) / 256 := by
    have : (0 : ℝ) < quickLogNum i := by exact_mod_cast (by omega : 0 < quickLogNum i)
    positivity
  have zp : 0 < z := by linarith
  -- ln x in the kernel's parts
  have lx : log x = e * log 2 + (log (1 + (z * ((quickLogNum i : ℝ) / 256) - 1)) - log ((quickLogNum i : ℝ) / 256)) := by
    rw [show x = 2 ^ e * z by rw [hz]; field_simp, log_mul P.ne' zp.ne', log_zpow, add_sub_cancel, log_mul zp.ne' R₀.ne']; ring
  rw [ev]
  unfold Machine.quickLogAt
  dsimp only
  rw [b.rnd_eq d₁]
  set t := z * ((quickLogNum i : ℝ) / 256) - 1
  rw [b.rnd_eq d₂]
  obtain ⟨h₁, h₂, h₃⟩ := quickLogBase b el i₁ t₁ t₂
  rw [h₁]
  have dh : IsDouble ((e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + (b.quickLogTable i).hi) := by rw [← h₁]; exact b.rnd_double _
  obtain ⟨s₁, s₂, -⟩ := b.fastTwoSum_spec dh d₁ h₂
  have s₃ := s₁.lo_le
  rw [s₂] at s₃
  unfold DD.val at l₄ s₂
  set hi := (e : ℝ) * ((quickLn2Hi : ℚ) : ℝ) + (b.quickLogTable i).hi with ehi
  set s := b.fastTwoSum hi t
  have s₄ := abs_add_le hi t
  have sl : |s.lo| ≤ 7.8e-14 := by rw [hU] at s₃; linarith
  have e₁ : |(e : ℝ)| ≤ 1001 := by exact_mod_cast el
  have L₂ : |((quickLn2Lo : ℚ) : ℝ)| ≤ 5.5e-14 := by unfold quickLn2Lo; push_cast; norm_num [abs_le]
  have eL := abs_mul_le e₁ L₂
  have eN : |(e : ℝ) * (((quickLn2Hi : ℚ) : ℝ) + ((quickLn2Lo : ℚ) : ℝ) - log 2)| ≤ 1001 * 3e-31 := abs_mul_le e₁ quickLn2_near
  -- the low part
  have q₁ := b.rnd_err ((b.quickLogTable i).lo + s.lo)
  have q₂ := abs_add_le (b.quickLogTable i).lo s.lo
  set m₀ := b.rnd ((b.quickLogTable i).lo + s.lo)
  have q₃ := abs_sub_abs_le_abs_sub m₀ ((b.quickLogTable i).lo + s.lo)
  have d₃ := b.rnd_err (m₀ + δ)
  have d₄ := abs_add_le m₀ δ
  set m₁ := b.rnd (m₀ + δ)
  have d₅ := abs_sub_abs_le_abs_sub m₁ (m₀ + δ)
  have q₄ := b.rnd_err ((e : ℝ) * ((quickLn2Lo : ℚ) : ℝ) + m₁)
  have q₅ := abs_add_le ((e : ℝ) * ((quickLn2Lo : ℚ) : ℝ)) m₁
  set m₂ := b.rnd ((e : ℝ) * ((quickLn2Lo : ℚ) : ℝ) + m₁)
  have q₆ := abs_sub_abs_le_abs_sub m₂ ((e : ℝ) * ((quickLn2Lo : ℚ) : ℝ) + m₁)
  obtain ⟨T₁, T₂⟩ := quickLogTail_err b t₁
  set T := b.rnd (b.rnd (t * t) * t) * b.horner b.quickLogCoef t 7 0
  have r₁ := b.rnd_err (T + m₂)
  have r₂ := abs_add_le T m₂
  set r := b.rnd (T + m₂)
  have r₃ := abs_sub_abs_le_abs_sub r (T + m₂)
  have sq : |-1 / 2 * t * t| ≤ 2.22e-5 := by
    rw [mul_assoc, abs_mul]
    calc |(-1 / 2 : ℝ)| * |t * t| ≤ |(-1 / 2 : ℝ)| * (0.006653 * 0.006653) := by gcongr; exact abs_mul_le t₁ t₁
      _ ≤ _ := by norm_num
  refine ⟨s₁.hi, d₂, b.rnd_double _, by linarith, sq, by rw [hU] at *; norm_num at *; linarith, ?_⟩
  have split : s.hi + (-1 / 2 * t * t + r) - (log x + δ) = (r - (T + m₂)) + (T - (log (1 + t) - t + t ^ 2 / 2))
      + (m₂ - ((e : ℝ) * ((quickLn2Lo : ℚ) : ℝ) + m₁)) + (m₁ - (m₀ + δ)) + (m₀ - ((b.quickLogTable i).lo + s.lo))
      + (e : ℝ) * (((quickLn2Hi : ℚ) : ℝ) + ((quickLn2Lo : ℚ) : ℝ) - log 2)
      + ((b.quickLogTable i).hi + (b.quickLogTable i).lo + log ((quickLogNum i : ℝ) / 256)) := by
    rw [lx]; linear_combination s₂ + ehi
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
    le_rfl).trans ?_)
  rw [hU] at *; norm_num at *; linarith

theorem quickLogParts_near (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) :
    let v := b.quickLogParts x
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ |v.a * v.e| ≤ 2.22e-5 ∧ |v.r| ≤ 1.1e-7
      ∧ |v.p + (v.a * v.e + v.r) - log x| ≤ 8e-23 := by
  have h := quickLogOf_near b hx x₀ x₁ (δ := 0) (by norm_num)
  rwa [add_zero] at h

/-- With the roundings at the size of the rest, as `parts_answer` asks for them: t²/2 makes nearly all of it. -/
theorem quickLogParts_err (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) :
    let v := b.quickLogParts x
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2 ∧ |v.a * v.e + v.r| ≤ 2.24e-5
      ∧ |v.p + (v.a * v.e + v.r) - log x| + U * (|v.r| + |v.a * v.e + v.r|) ≤ 2.6e-21 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := quickLogParts_near b hx x₀ x₁
  have s := abs_add_le ((b.quickLogParts x).a * (b.quickLogParts x).e) (b.quickLogParts x).r
  refine ⟨h₁, h₂, h₃, h₄, by linarith, ?_⟩
  rw [U_val]; norm_num at *; linarith

/-- **The quick kernel as a pair**, in every build: two doubles, the second one small, and their sum's error. -/
theorem quickLog_err (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 / 2 ^ 1000 ≤ x) (x₁ : x ≤ 2 ^ 1000) :
    IsDouble (b.quickLog x).hi ∧ IsDouble (b.quickLog x).lo ∧ |(b.quickLog x).lo| ≤ 2.25e-5
      ∧ |(b.quickLog x).val - log x| ≤ 2.7e-21 := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1 / 10 ^ 60 := by have := η_le_200; norm_num at this ⊢; linarith
  obtain ⟨h₁, -, -, -, h₂, h₃⟩ := quickLogParts_err b hx x₀ x₁
  have r := b.rnd_err ((b.quickLogParts x).a * (b.quickLogParts x).e + (b.quickLogParts x).r)
  refine ⟨h₁, b.rnd_double _, ?_, ?_⟩
  all_goals
    unfold Machine.quickLog
    dsimp only
    set v := b.quickLogParts x
    set L := b.rnd (v.a * v.e + v.r)
  · have := abs_sub_abs_le_abs_sub L (v.a * v.e + v.r)
    rw [hU] at *; norm_num at ηs; linarith
  · change |v.p + L - log x| ≤ _
    have := abs_add_le (v.p + (v.a * v.e + v.r) - log x) (L - (v.a * v.e + v.r))
    rw [show v.p + (v.a * v.e + v.r) - log x + (L - (v.a * v.e + v.r)) = v.p + L - log x by ring] at this
    have n := abs_nonneg v.r
    rw [hU] at *; norm_num at ηs; linarith

end Libq
