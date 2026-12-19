module

public import Libq.AsinSeries
public import Libq.Fits

/-!
# The fit of asin

`asin_fit` (math/detail/minimax.hpp) against arcsin's series of 2N + 4 terms on [0, 1/2], checked in the kernel, for the
sizes the double tier takes (3 to 14 terms: targets of 11 to 58 bits); and the constants of `asin_k` (fp.hpp) in exact
rationals.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The fit -/

/-- The series of 2N + 4 terms suffices (`binFacts`), and the fit is within 1.14 times its stated error of it. -/
def asinCertificate (N : ℕ) : Bool :=
  let t := asinTaylor (2 * N + 4)
  let e := scaleP (57 / 50 * dyadic (asinFit N).err) t
  let d := addP (asinFit N).poly (scaleP (-1) t)
  binFacts (2 * N + 4) && nonnegQ (addP e d) 8 0 1 2 && nonnegQ (addP e (scaleP (-1) d)) 8 0 1 2

set_option maxHeartbeats 40000000 in
theorem asinCertificate_holds {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) : asinCertificate N = true := by
  interval_cases N <;> decide +kernel

theorem asinFit_facts {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) :
    1155 / 1000 * (1 / 4) ^ (2 * N + 4) / (2 * (2 * N + 4) + 1) ≤ 5 / 1000 * dyadic (asinFit N).err
      ∧ 0 < dyadic (asinFit N).err ∧ dyadic (asinFit N).err ≤ 1 / 10000 ∧ (asinFit N).doubles = true
      ∧ (asinFit N).poly.length = N := by
  interval_cases N <;> decide +kernel

/-- **The fit, times x, against arcsin**: relatively within 1.15 times what Sollya states, for |x| ≤ 1/2. -/
theorem asinFit_err {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x * evalP (asinFit N).poly (x ^ 2) - arcsin x| ≤ 1.15 * ((dyadic (asinFit N).err : ℚ) : ℝ) * |arcsin x| := by
  -- for x ≥ 0, and by symmetry
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |t * evalP (asinFit N).poly (t ^ 2) - arcsin t| ≤ 1.15 * ((dyadic (asinFit N).err : ℚ) : ℝ) * arcsin t by
    rcases le_total 0 x with s | s
    · rw [abs_of_nonneg (arcsin_nonneg.2 s)]; exact h x s (abs_le.1 hx).2
    · have k := h (-x) (by linarith) (by linarith [(abs_le.1 hx).1])
      rw [arcsin_neg, neg_sq] at k
      rw [abs_of_nonpos (arcsin_nonpos.2 s)]
      calc _ = |-x * evalP (asinFit N).poly (x ^ 2) - -arcsin x| := by rw [← abs_neg]; congr 1; ring
        _ ≤ _ := k
  intro t t₀ t₁
  have cert := asinCertificate_holds h₁ h₂
  simp only [asinCertificate, Bool.and_eq_true] at cert
  obtain ⟨⟨hb, c₁⟩, c₂⟩ := cert
  obtain ⟨q₁, q₂⟩ := quarter (sq_nonneg t) (by nlinarith)
  have d₁ := nonnegQ_sound c₁ q₁ q₂
  have d₂ := nonnegQ_sound c₂ q₁ q₂
  simp only [evalP_addP, evalP_scaleP] at d₁ d₂
  obtain ⟨g₁, g₂, g₃, -⟩ := asinFit_facts h₁ h₂
  have g₁' : ((1155 / 1000 * (1 / 4) ^ (2 * N + 4) / (2 * (2 * N + 4) + 1) : ℚ) : ℝ)
      ≤ ((5 / 1000 * dyadic (asinFit N).err : ℚ) : ℝ) := by exact_mod_cast g₁
  have g₂' : (0 : ℝ) < (dyadic (asinFit N).err : ℚ) := by exact_mod_cast g₂
  push_cast at g₁' d₁ d₂
  have s := arcsin_sub_asinSum hb t₀ t₁
  rw [asinSum_eval] at s
  set A := arcsin t
  set E := ((dyadic (asinFit N).err : ℚ) : ℝ)
  set T := evalP (asinTaylor (2 * N + 4)) (t ^ 2)
  set p := evalP (asinFit N).poly (t ^ 2)
  have ET : 0 ≤ E * T := by linarith
  have T₀ : 0 ≤ T := nonneg_of_mul_nonneg_right ET g₂'
  have d : |p - T| ≤ 1.14 * E * T := by rw [abs_le]; constructor <;> linarith
  -- the series' tail, against E·A: t^(2M+1) ≤ t·(1/4)^M ≤ A·(1/4)^M
  have tA := le_arcsin_self t₀ (by linarith)
  have tl : t ^ (2 * (2 * N + 4) + 1) ≤ A * (1 / 4) ^ (2 * N + 4) := by
    rw [pow_succ, pow_mul, mul_comm]
    have : (t ^ 2) ^ (2 * N + 4) ≤ (1 / 4) ^ (2 * N + 4) := by gcongr; nlinarith
    exact mul_le_mul tA this (by positivity) (by linarith)
  have tail : 1.155 * t ^ (2 * (2 * N + 4) + 1) / (2 * ((2 * N + 4 : ℕ) : ℝ) + 1) ≤ 5 / 1000 * E * A := by
    have den : (0 : ℝ) < 2 * ((2 * N + 4 : ℕ) : ℝ) + 1 := by positivity
    rw [div_le_iff₀ den]
    have h : 1.155 * (1 / 4) ^ (2 * N + 4) ≤ 5 / 1000 * E * (2 * ((2 * N + 4 : ℕ) : ℝ) + 1) := by
      rw [← div_le_iff₀ den]; push_cast at g₁' ⊢; linarith
    have A₀ : 0 ≤ A := by linarith
    calc 1.155 * t ^ (2 * (2 * N + 4) + 1) ≤ 1.155 * (A * (1 / 4) ^ (2 * N + 4)) := by gcongr
      _ = A * (1.155 * (1 / 4) ^ (2 * N + 4)) := by ring
      _ ≤ A * (5 / 1000 * E * (2 * ((2 * N + 4 : ℕ) : ℝ) + 1)) := by gcongr
      _ = _ := by ring
  push_cast at s tail
  have tT : t * T ≤ A := by linarith
  calc |t * p - A| = |t * (p - T) + (t * T - A)| := by congr 1; ring
    _ ≤ |t * (p - T)| + |t * T - A| := abs_add_le _ _
    _ ≤ t * (1.14 * E * T) + 5 / 1000 * E * A := by
      gcongr
      · rw [abs_mul, abs_of_nonneg t₀]; gcongr
      · rw [abs_sub_comm, abs_of_nonneg s.1]; linarith
    _ = 1.14 * E * (t * T) + 5 / 1000 * E * A := by ring
    _ ≤ 1.14 * E * A + 5 / 1000 * E * A := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg g₂'.le (show 0 ≤ A by linarith)]

end Libq
