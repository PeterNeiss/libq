module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Taylor sums of sin and cos, and π/2

Both series alternate, so a partial sum errs by at most the first term left out, for every argument.
The sign of cos on either side of π/2 then bounds π/2 to 2^-109.
-/

@[expose] public section

namespace Libq
open Finset

/-- The first `n` terms of the series of sin. -/
def sinSum {α : Type} [Field α] (n : ℕ) (x : α) : α :=
  ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial
/-- The first `n` terms of the series of cos. -/
def cosSum {α : Type} [Field α] (n : ℕ) (x : α) : α := ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k) / (2 * k).factorial

theorem sinSum_deriv (n : ℕ) (x : ℝ) : HasDerivAt (sinSum n) (cosSum n x) x := by
  unfold sinSum cosSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ))
  convert h using 1
  rw [Nat.factorial_succ]; push_cast
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem cosSum_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cosSum (n + 1)) (-sinSum n x) x := by
  induction n with
  | zero =>
    have : cosSum (α := ℝ) 1 = fun _ => 1 := by funext y; simp [cosSum]
    rw [this]; simpa [sinSum] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have e : cosSum (α := ℝ) (n + 1 + 1) = fun y : ℝ => cosSum (n + 1) y
        + (-1) ^ (n + 1) * y ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
      funext y; rw [cosSum, sum_range_succ, ← cosSum]
    rw [e]
    have h := ih.add (((hasDerivAt_pow (2 * (n + 1)) x).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
      ((2 * (n + 1)).factorial : ℝ))
    convert h using 1
    rw [sinSum, sum_range_succ, ← sinSum, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ (2 * n + 1)]
    push_cast
    have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    have : (2 * (n : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp; ring

/-- A function that is 0 at 0 and does not fall is nonnegative from there on. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h₀ : f 0 = 0) (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(h y).deriv]; exact h' y (le_of_lt hy)
  rw [← h₀]; exact mono Set.self_mem_Ici hx hx

theorem sum_signs (n : ℕ) : (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosSum (n + 1) x))
    ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinSum (n + 1) x) := by
  have step : ∀ n, (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosSum (n + 1) x)) →
      ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinSum (n + 1) x) := fun n h x hx =>
    nonneg_of_deriv (f := fun x => (-1) ^ (n + 1) * (Real.sin x - sinSum (n + 1) x)) (by simp [sinSum])
      (fun y => ((Real.hasDerivAt_sin y).sub (sinSum_deriv (n + 1) y)).const_mul _) h hx
  induction n with
  | zero =>
    have h : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (0 + 1) * (Real.cos x - cosSum (0 + 1) x) := fun x _ => by
      have := Real.cos_le_one x
      simp [cosSum]; linarith
    exact ⟨h, step 0 h⟩
  | succ n ih =>
    have h : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1 + 1) * (Real.cos x - cosSum (n + 1 + 1) x) := fun x hx =>
      nonneg_of_deriv (f := fun x => (-1) ^ (n + 1 + 1) * (Real.cos x - cosSum (n + 1 + 1) x))
        (by simp [cosSum, sum_range_succ'])
        (fun y => ((Real.hasDerivAt_cos y).sub (cosSum_deriv (n + 1) y)).const_mul _)
        (fun y hy => by have := ih.2 y hy; rw [pow_succ]; linarith) hx
    exact ⟨h, step (n + 1) h⟩

/-- An alternating sum errs by at most its first omitted term `t`. -/
theorem abs_le_of_signs {n : ℕ} {d t : ℝ} (h₁ : 0 ≤ (-1) ^ n * d) (h₂ : 0 ≤ (-1) ^ (n + 1) * (d - (-1) ^ n * t)) :
    |d| ≤ t := by
  rw [pow_succ] at h₂
  rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] at h₁ h₂ <;> rw [abs_le] <;> constructor <;> linarith

theorem sin_sub_sinSum (n : ℕ) (x : ℝ) : |Real.sin x - sinSum (n + 1) x| ≤ |x| ^ (2 * n + 3) / (2 * n + 3).factorial := by
  have pos : ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinSum (n + 1) x| ≤ x ^ (2 * n + 3) / (2 * n + 3).factorial :=
    fun x hx => by
      refine abs_le_of_signs ((sum_signs n).2 x hx) ?_
      have := (sum_signs (n + 1)).2 x hx
      rw [sinSum, sum_range_succ, ← sinSum] at this
      convert this using 2
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring]; ring
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact pos x hx
  · have h := pos (-x) (by linarith)
    have e : sinSum (n + 1) (-x) = -sinSum (n + 1) x := by
      unfold sinSum; rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [Odd.neg_pow ⟨k, rfl⟩]; ring
    rw [abs_of_nonpos hx]
    rwa [Real.sin_neg, e, ← neg_add', abs_neg, ← sub_eq_add_neg] at h

theorem cos_sub_cosSum (n : ℕ) (x : ℝ) : |Real.cos x - cosSum (n + 1) x| ≤ |x| ^ (2 * n + 2) / (2 * n + 2).factorial := by
  have pos : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosSum (n + 1) x| ≤ x ^ (2 * n + 2) / (2 * n + 2).factorial :=
    fun x hx => by
      refine abs_le_of_signs ((sum_signs n).1 x hx) ?_
      have := (sum_signs (n + 1)).1 x hx
      rw [cosSum, sum_range_succ, ← cosSum] at this
      convert this using 2
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]; ring
  have e : cosSum (n + 1) x = cosSum (n + 1) |x| := by
    unfold cosSum; refine sum_congr rfl fun k _ => ?_
    rw [pow_mul, pow_mul, sq_abs]
  rw [← Real.cos_abs, e]; exact pos _ (abs_nonneg x)

/-! ## π/2 -/

theorem cosSum_cast (n : ℕ) (x : ℚ) : ((cosSum n x : ℚ) : ℝ) = cosSum n (x : ℝ) := by
  unfold cosSum; push_cast; rfl

/-- `pi_half` and `half_pi_lo` (math/detail/fp.hpp). -/
def piHalfHi : ℚ := 0x1921fb54442d18 / 2 ^ 52
def piHalfLo : ℚ := 0x11a62633145c07 / 2 ^ 106

/-- A rational where an even sum of cos's series is positive lies below π/2, one where an odd sum is negative above. -/
theorem lt_pi_div_two {x : ℚ} (n : ℕ) (h : 0 < cosSum (2 * n + 2) x) (hx : x ≤ 3) : (x : ℝ) < Real.pi / 2 := by
  by_contra hc
  push Not at hc
  have h₀ : (0 : ℝ) ≤ x := le_trans (by positivity) hc
  have hx' : (x : ℝ) ≤ 3 := by exact_mod_cast hx
  have h₁ := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [Real.pi_gt_three])
  have h₂ := (sum_signs (2 * n + 1)).1 x h₀
  rw [Even.neg_one_pow ⟨n + 1, by ring⟩, ← cosSum_cast] at h₂
  have h₃ : (0 : ℝ) < (cosSum (2 * n + 2) x : ℚ) := by exact_mod_cast h
  linarith

theorem pi_div_two_lt {x : ℚ} (n : ℕ) (h : cosSum (2 * n + 1) x < 0) (hx : 0 ≤ x) : Real.pi / 2 < (x : ℝ) := by
  by_contra hc
  push Not at hc
  have h₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hc
  have h₂ := (sum_signs (2 * n)).1 x h₀
  rw [Odd.neg_one_pow ⟨n, rfl⟩, ← cosSum_cast] at h₂
  have h₃ : ((cosSum (2 * n + 1) x : ℚ) : ℝ) < 0 := by exact_mod_cast h
  linarith

/-- `half_pi_res`: the two constants together miss π/2 by at most 2^-109. -/
theorem pi_div_two_near : |Real.pi / 2 - (piHalfHi + piHalfLo : ℚ)| ≤ 2 ^ (-109 : ℤ) := by
  have e : ((1 / 2 ^ 109 : ℚ) : ℝ) = 2 ^ (-109 : ℤ) := by norm_num
  have h₁ := lt_pi_div_two (x := piHalfHi + piHalfLo - 1 / 2 ^ 109) 10 (by decide +kernel) (by decide +kernel)
  have h₂ := pi_div_two_lt (x := piHalfHi + piHalfLo + 1 / 2 ^ 109) 10 (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_sub, e] at h₁
  rw [Rat.cast_add, e] at h₂
  rw [abs_le]; constructor <;> linarith

end Libq
