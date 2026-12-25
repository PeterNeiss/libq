module

public import Libq.TanDouble

/-!
# tan of the double-double tier

`kernels::tan` and `tan_bound` (include/q/math/detail/dd.hpp) for the lean and the full set: the quotient of their sin and
cos. The code's bound is infinite where that one is no bound, and at a pole of the quotient; the model leaves both out.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The double-double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `kernels::sin` and `cos` of a set, the lean (`false`) or the full one, and `kernels::tan`. -/
def ddSinCos (full cosine : Bool) (x : DD α) : DD α := if full then b.fullTrig cosine x else b.leanTrig cosine x
def ddTan (full : Bool) (x : DD α) : DD α := b.ddDiv (b.ddSinCos full false x) (b.ddSinCos full true x)

/-- `tan_bound` for the bound `T` of sin and cos: its `g`, past 2^-32 of which it is infinite, and its value. -/
def ddTanReach (T t : α) : α := b.rnd (T * b.rnd (1 + |t|))
def ddTanBound (T t : α) : α :=
  b.rnd (b.prod 48 (b.rnd (b.ddTanReach T t * b.rnd (1 + |t|))) (1 + 1 / 2 ^ 30) + b.prod 49 (32 / 2 ^ 106) |t|)
end Machine

set_option maxHeartbeats 1000000 in
/-- **The kernel** for sin and cos within `e`: within its bound of tan, where the code has one. -/
theorem ddTan_err (b : Build) {s c : DD ℝ} {y e : ℝ} (hs : s.Ok) (hc : c.Ok) (es : |s.val - sin y| ≤ e) (ec : |c.val - cos y| ≤ e)
    (e₀ : 1e-30 ≤ e) (e₁ : e ≤ 1e-20) (c₀ : c.hi ≠ 0) (reach : e * (1 + |(b.ddDiv s c).hi|) ≤ 1e-9) :
    (b.ddDiv s c).Ok ∧ cos y ≠ 0 ∧ |(b.ddDiv s c).val - Real.tan y|
      ≤ 1.006 * (e * (1 + |(b.ddDiv s c).hi|) ^ 2) + 21.4 / 2 ^ 106 * |(b.ddDiv s c).hi| := by
  have hU := U_val
  have hη := η_pos
  have η₁ := η_le_200
  set v := b.ddDiv s c with hv
  have at₀ := abs_nonneg v.hi
  have ck := hc.val_le
  have cl := hc.hi_le
  have sl := hs.hi_le
  have C₀ : 0 < |c.hi| := abs_pos.2 c₀
  have cv : 0 < |c.val| := by
    by_contra h
    have : |c.val| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
    rw [this, mul_zero] at cl; linarith
  have cv₀ := abs_pos.1 cv
  have cs := sin_sq_add_cos_sq y
  have E : 0 ≤ e * (1 + |v.hi|) ^ 2 := by positivity
  have E₁ : e * 1 ≤ e * (1 + |v.hi|) ^ 2 := by gcongr; nlinarith
  rcases lt_or_ge |s.hi| (2 ^ (-800 : ℤ)) with tiny | wide
  · -- next to a multiple of π: cos is 1 or −1, and the quotient as small as sin
    have t₁ : |s.hi| ≤ 1 / 2 ^ 200 := by
      refine tiny.le.trans ?_
      have : (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) := by rw [zpow_neg, one_div]; norm_num
      rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have sv : |s.val| ≤ 1e-50 := by
      have := hs.val_le; rw [hU] at this; norm_num at t₁ this ⊢; linarith
    have S₁ : |sin y| ≤ 1.0001 * e := by
      calc |sin y| = |s.val - (s.val - sin y)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by norm_num at sv e₀ ⊢; linarith)
    have S₂ : sin y ^ 2 ≤ 1e-39 := by
      rw [← sq_abs]
      calc _ ≤ (1.0001 * 1e-20 : ℝ) ^ 2 := by gcongr; linarith
        _ ≤ _ := by norm_num
    have C₁ : 1 - 1e-39 ≤ |cos y| := by
      have := abs_nonneg (cos y)
      have h : |cos y| ^ 2 = 1 - sin y ^ 2 := by rw [sq_abs]; linarith
      norm_num at S₂ ⊢; nlinarith [abs_cos_le_one y]
    have C₂ : |cos y| ≤ 1 := abs_cos_le_one y
    have cv₁ : 1 - 1.1e-20 ≤ |c.val| := by
      have : |cos y| ≤ |c.val| + |c.val - cos y| := by
        calc |cos y| = |c.val - (c.val - cos y)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      norm_num at C₁ e₁ ⊢; linarith
    have cv₂ : |c.val| ≤ 1.1 := by
      calc |c.val| = |cos y + (c.val - cos y)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by norm_num at e₁ ⊢; linarith)
    have near1 : 1 / 2 ≤ |c.hi| := by rw [hU] at ck; norm_num at cv₁ ck ⊢; linarith
    have top : |c.hi| ≤ 5 := by rw [hU] at cl; linarith
    obtain ⟨o₁, o₂⟩ := b.ddDiv_small hs hc t₁ near1 top
    have cy : cos y ≠ 0 := abs_pos.1 (by norm_num at C₁; linarith)
    refine ⟨o₁, cy, ?_⟩
    have T₁ : |Real.tan y| ≤ 1.0002 * e := by
      rw [tan_eq_sin_div_cos, abs_div, div_le_iff₀ (by norm_num at C₁; linarith)]
      norm_num at C₁; nlinarith
    have q : |v.val| ≤ 0.001 * e := by
      refine o₂.trans ?_
      norm_num at e₀ ⊢; linarith
    have p : 0 ≤ 21.4 / 2 ^ 106 * |v.hi| := by positivity
    calc |v.val - Real.tan y| ≤ |v.val| + |Real.tan y| := abs_sub _ _
      _ ≤ _ := by linarith only [q, T₁, E₁, p, e₀]
  · have C₁ : |c.hi| ≤ 1.1 := by
      have : |c.val| ≤ 1.01 := by
        calc |c.val| = |cos y + (c.val - cos y)| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (by have := abs_cos_le_one y; norm_num at e₁ ⊢; linarith)
      rw [hU] at cl; linarith
    obtain ⟨o₁, o₂⟩ := b.ddDiv_wide hs hc wide c₀ (by
      calc _ ≤ (2 : ℝ) ^ (-1020 : ℤ) * 1.1 := by gcongr
        _ ≤ 2 ^ (-1020 : ℤ) * 2 ^ (220 : ℤ) := by gcongr; norm_num
        _ = 2 ^ (-800 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := wide) (C₁.trans (by
          calc (1.1 : ℝ) ≤ 2 ^ (1 : ℤ) := by norm_num
            _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    rw [← hv] at o₁ o₂
    set τ := s.val / c.val with hτ
    have τc : |τ| * |c.val| = |s.val| := by rw [hτ, abs_div]; field_simp
    have d : |v.val - τ| ≤ 21.31 * (U * U) * |τ| + 1.1 * η := by
      have id : (v.val - τ) * c.val = v.val * c.val - s.val := by rw [hτ]; field_simp
      refine le_of_mul_le_mul_right ?_ cv
      rw [← abs_mul, id]
      have h₁ : η * |c.hi| ≤ η * ((1 + 2 * U) * |c.val|) := by gcongr
      have h₂ : U * U * |s.hi| ≤ U * U * ((1 + 2 * U) * (|τ| * |c.val|)) := by rw [τc]; have := U_pos; gcongr
      have h₃ : 0 ≤ |τ| * |c.val| := by positivity
      have h₄ : 0 ≤ η * |c.val| := by positivity
      rw [hU] at *; linarith
    have vk := o₁.val_le
    have vh := o₁.hi_le
    have τ₀ := abs_nonneg τ
    have τv : |τ| ≤ |v.val| + |v.val - τ| := by
      calc |τ| = |v.val - (v.val - τ)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have τa : |τ| ≤ (1 + 1e-9) * |v.hi| + 2 * η := by rw [hU] at d vk; norm_num; linarith
    have small : 1 + |τ| ≤ (1 + 2e-9) * (1 + |v.hi|) := by norm_num at η₁ ⊢; linarith
    have eτ : e * (1 + |τ|) ≤ (1 + 2e-9) * (e * (1 + |v.hi|)) := by
      calc _ ≤ e * ((1 + 2e-9) * (1 + |v.hi|)) := by gcongr
        _ = _ := by ring
    obtain ⟨cy, q, -, -⟩ := tan_quot cs es ec cv₀ (by rw [← hτ]; norm_num at *; linarith)
    rw [← hτ, ← tan_eq_sin_div_cos] at q
    refine ⟨o₁, cy, ?_⟩
    have sq : e * (1 + |τ|) ^ 2 ≤ 1.0001 * (e * (1 + |v.hi|) ^ 2) := by
      calc _ ≤ e * ((1 + 2e-9) * (1 + |v.hi|)) ^ 2 := by gcongr
        _ = (1 + 2e-9) ^ 2 * (e * (1 + |v.hi|) ^ 2) := by ring
        _ ≤ _ := by gcongr; norm_num
    have UU : 21.31 * (U * U) * |τ| ≤ 21.39 / 2 ^ 106 * |v.hi| + η := by
      rw [UU_val]
      have : 1 / 2 ^ 106 * |τ| ≤ 1 / 2 ^ 106 * ((1 + 1e-9) * |v.hi| + 2 * η) := by gcongr
      norm_num at this ⊢; linarith
    have ηe : η ≤ 1e-9 * e := by norm_num at η₁ e₀ ⊢; linarith
    have p : 0 ≤ 1 / 2 ^ 106 * |v.hi| := by positivity
    calc |v.val - Real.tan y| = |(v.val - τ) + (τ - Real.tan y)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith only [d, q, sq, UU, ηe, E, E₁, p, e₀]

/-- `dd_attempt_tan`: a kernel's value and its bound. -/
noncomputable def ddTanValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddTan full (b.ddRead x rd)
noncomputable def ddTanAttemptBound (b : Build) (size : DdTrigSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead (x : ℝ) rd
  let t := (ddTanValue b x rd full).hi
  b.ddInputBound rd (b.ddTanBound (b.ddTrigBound (size.Abs full) size.Red X.hi) t) X.hi (b.tanSlope 50 t)
/-- Where the code's bound is infinite: its `g` is past 2^-32, or the quotient has a pole. -/
def ddTanFar (b : Build) (size : DdTrigSize) (x : ℚ) (rd : DdReading) (full : Bool) : Prop :=
  (b.ddSinCos full true (b.ddRead (x : ℝ) rd)).hi = 0
    ∨ 1 / 2 ^ 32 < b.ddTanReach (b.ddTrigBound (size.Abs full) size.Red (b.ddRead (x : ℝ) rd).hi) (ddTanValue b x rd full).hi

/-- The code's bound, as it is rounded, for sin and cos within `e`. -/
theorem ddTanBound_ge (b : Build) {T e t : ℝ} (e₀ : 1e-30 ≤ e) (hT : 0.999 * e + 990 * η ≤ T) :
    0.998 * (e * (1 + |t|)) ≤ b.ddTanReach T t
      ∧ 0.997 * (e * (1 + |t|) ^ 2) + 31 / 2 ^ 106 * |t| ≤ b.ddTanBound T t := by
  have hU := U_val
  have hη := η_pos
  have ηe : η ≤ 1e-9 * e := by have := η_le_200; norm_num at this e₀ ⊢; linarith
  have t₀ := abs_nonneg t
  have p₁ := rnd_ge b (by linarith : 0 ≤ 1 + |t|)
  set p := b.rnd (1 + |t|) with hp
  have hη9 : η ≤ 1e-9 := by have := η_le_200; norm_num at this ⊢; linarith
  have p₂ : 0.9999 * (1 + |t|) ≤ p := by rw [hU] at p₁; norm_num at hη9; linarith
  have p₀ : 0 ≤ p := by linarith
  have T₀ : 0 ≤ T := by linarith
  have g₁ := rnd_ge b (by positivity : 0 ≤ T * p)
  have Tp : 0.999 * e * (0.9999 * (1 + |t|)) ≤ T * p := by gcongr; linarith
  have et : e * 1 ≤ e * (1 + |t|) := by gcongr; linarith
  have et₂ : e * (1 + |t|) ≤ e * (1 + |t|) ^ 2 := by gcongr; nlinarith
  change _ ≤ b.rnd (T * p) ∧ _ ≤ b.rnd (b.prod 48 (b.rnd (b.rnd (T * p) * p)) (1 + 1 / 2 ^ 30) + b.prod 49 (32 / 2 ^ 106) |t|)
  have g₂ : 0.99885 * (e * (1 + |t|)) ≤ b.rnd (T * p) := by rw [hU] at g₁; norm_num at ηe; linarith
  refine ⟨by linarith, ?_⟩
  set g := b.rnd (T * p)
  have g₀ : 0 ≤ g := b.rnd_nonneg (by positivity)
  have h₁ := rnd_ge b (by positivity : 0 ≤ g * p)
  have gp : 0.99885 * (e * (1 + |t|)) * (0.9999 * (1 + |t|)) ≤ g * p := by gcongr
  have h₂ : 0.9986 * (e * (1 + |t|) ^ 2) ≤ b.rnd (g * p) := by
    have : 0.99885 * (e * (1 + |t|)) * (0.9999 * (1 + |t|)) = 0.99885 * 0.9999 * (e * (1 + |t|) ^ 2) := by ring
    rw [hU] at h₁; norm_num at ηe; linarith
  set h := b.rnd (g * p)
  have h₀ : 0 ≤ h := b.rnd_nonneg (by positivity)
  have q₁ := prod_ge b 48 h₀ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)
  have q₂ := prod_ge b 49 (by norm_num : (0 : ℝ) ≤ 32 / 2 ^ 106) t₀
  have q₃ : h ≤ h * (1 + 1 / 2 ^ 30) := le_mul_of_one_le_right h₀ (by norm_num)
  have n₂ : 0 ≤ b.prod 49 (32 / 2 ^ 106) |t| := by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have n₁ : 0 ≤ b.prod 48 h (1 + 1 / 2 ^ 30) := by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  generalize b.prod 48 h (1 + 1 / 2 ^ 30) = P at *
  generalize b.prod 49 (32 / 2 ^ 106) |t| = Q at *
  have r := rnd_ge b (by linarith : 0 ≤ P + Q)
  have a₀ : 0 ≤ 1 / 2 ^ 106 * |t| := by positivity
  have a₁ : 32 / 2 ^ 106 * |t| = 32 * (1 / 2 ^ 106 * |t|) := by ring
  have a₂ : 31 / 2 ^ 106 * |t| = 31 * (1 / 2 ^ 106 * |t|) := by ring
  rw [a₁] at q₂; rw [a₂]
  generalize 1 / 2 ^ 106 * |t| = a at *
  generalize h * (1 + 1 / 2 ^ 30) = h' at *
  rw [hU] at q₁ q₂ r; norm_num at ηe; linarith

/-- The error of a set's sin and cos at x (`leanTrig_err`, `fullTrig_err`). -/
noncomputable def ddTrigErr (full : Bool) (x : ℝ) : ℝ := (if full then 183 / 2 ^ 106 else 4.12e-22) + 3.02 / 2 ^ 106 * max 1 |x|

theorem ddSinCos_err (b : Build) (full cosine : Bool) {X : DD ℝ} (r₁ : X.Ok) (X₁ : |X.hi| ≤ 2 ^ 20 + 1) :
    (b.ddSinCos full cosine X).Ok
      ∧ |(b.ddSinCos full cosine X).val - sin (X.val + (if cosine then 1 else 0) * (π / 2))| ≤ ddTrigErr full X.hi := by
  unfold Machine.ddSinCos ddTrigErr
  cases full
  · exact leanTrig_err b cosine r₁ X₁
  · exact fullTrig_err b cosine r₁ X₁

set_option maxHeartbeats 1000000 in
/-- **The bound holds** wherever the code has one: for s and c, a set's sin and cos of an angle y at the argument X, and any z
within the bound's rounding of the input from y. (tan has them as they are, cot of an angle across π exchanged.) -/
theorem ddTan_of (b : Build) (size : DdTrigSize) {X s c : DD ℝ} {y z : ℝ} (full : Bool) (X₁ : |X.hi| ≤ 2 ^ 20 + 1)
    (s₁ : s.Ok) (k₁ : c.Ok) (s₂ : |s.val - sin y| ≤ ddTrigErr full X.hi) (k₂ : |c.val - cos y| ≤ ddTrigErr full X.hi)
    (c₀ : c.hi ≠ 0) (reach : b.ddTanReach (b.ddTrigBound (size.Abs full) size.Red X.hi) (b.ddDiv s c).hi ≤ 1 / 2 ^ 32)
    {rd : DdReading} (r₂ : |y - z| ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| + 8 * η) :
    DdResult (b.ddDiv s c) (b.ddInputBound rd (b.ddTanBound (b.ddTrigBound (size.Abs full) size.Red X.hi) (b.ddDiv s c).hi) X.hi
        (b.tanSlope 50 (b.ddDiv s c).hi)) (Real.tan z) ∧ Real.cos z ≠ 0 ∧ 1 + |Real.tan z| ≤ 2 ^ 67 := by
  have hU := U_val
  have hη := η_pos
  have η₁ := η_le_200
  have M₁ := le_max_left 1 |X.hi|
  have M₂ : max 1 |X.hi| ≤ 2 ^ 20 + 1 := max_le (by norm_num) X₁
  obtain ⟨z₁, z₂, z₃⟩ := (⟨size.hLean, size.hFull, size.hRed⟩ : _ ∧ _ ∧ _)
  -- the errors of sin and cos
  have he : ddTrigErr full X.hi = (if full then 183 / 2 ^ 106 else 4.12e-22) + 3.02 / 2 ^ 106 * max 1 |X.hi| := rfl
  set e : ℝ := ddTrigErr full X.hi
  set M := max 1 |X.hi| with hM
  have e₀ : 186 / 2 ^ 106 ≤ e := by
    have : 3.02 / 2 ^ 106 * 1 ≤ 3.02 / 2 ^ 106 * M := by gcongr
    rw [he]; cases full <;> norm_num at this ⊢ <;> linarith
  have e₁ : e ≤ 1e-20 := by
    have : 3.02 / 2 ^ 106 * M ≤ 3.02 / 2 ^ 106 * (2 ^ 20 + 1) := by gcongr
    rw [he]; cases full <;> norm_num at this ⊢ <;> linarith
  have e₂ : 1e-30 ≤ e := le_trans (by norm_num) e₀
  have A₀ : 0 ≤ size.Abs full := by cases full <;> [exact le_trans (by norm_num) z₁; exact le_trans (by positivity) z₂]
  have T₁ := ddTrigBound_ge b (x := X.hi) A₀ z₃
  rw [← hM] at T₁
  have eT : e ≤ size.Abs full + size.Red * M := by
    have : 3.02 / 2 ^ 106 * M ≤ size.Red * M := by gcongr
    rw [he]; cases full
    · simp only [Bool.false_eq_true, ite_false]; linarith
    · simp only [ite_true]; linarith
  set T := b.ddTrigBound (size.Abs full) size.Red X.hi
  set v := b.ddDiv s c with hv
  obtain ⟨g, bound⟩ := ddTanBound_ge b (t := v.hi) e₂ (by linarith : 0.999 * e + 990 * η ≤ T)
  have at₀ := abs_nonneg v.hi
  have small : e * (1 + |v.hi|) ≤ 2.34e-10 := by norm_num at reach ⊢; linarith
  have far : 1 + |v.hi| ≤ 1.04e20 := by
    have : 186 / 2 ^ 106 * (1 + |v.hi|) ≤ e * (1 + |v.hi|) := by gcongr
    norm_num at this small ⊢; linarith
  obtain ⟨o₁, cX, o₂⟩ := ddTan_err b s₁ k₁ s₂ k₂ e₂ e₁ c₀ (by
    norm_num at small ⊢; linarith)
  rw [← hv] at o₁ o₂
  obtain ⟨l₁, l₂⟩ := tanSlope_bounds b 50 v.hi
  set slope := b.tanSlope 50 v.hi
  set B := b.ddTanBound T v.hi
  -- tan X against the value
  have E₀ : 0 ≤ e * (1 + |v.hi|) ^ 2 := by positivity
  have E₁ : e * (1 + |v.hi|) ^ 2 ≤ 2.34e-10 * (1 + |v.hi|) := by
    calc _ = e * (1 + |v.hi|) * (1 + |v.hi|) := by ring
      _ ≤ _ := by gcongr
  have tX : |Real.tan y| ≤ |v.hi| + 3e-10 * (1 + |v.hi|) := by
    have h₁ : |Real.tan y| ≤ |v.val| + |v.val - Real.tan y| := by
      calc _ = |v.val - (v.val - Real.tan y)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have h₂ := o₁.val_le
    have h₃ : 21.4 / 2 ^ 106 * |v.hi| ≤ 1e-20 * |v.hi| := by gcongr; norm_num
    rw [hU] at h₂; norm_num at E₁ h₃ ⊢; linarith
  -- and its argument
  set r := ((rd.rel : ℚ) : ℝ) * |X.hi| with hr
  have r₀ : 0 ≤ r := by rcases rd.rel_cases with h | h <;> rw [hr, h] <;> positivity
  have r₃ : r ≤ 8.4e-25 := by
    rcases rd.rel_cases with h | h
    · rw [hr, h]; norm_num
    · rw [hr, h]
      calc _ ≤ 1 / (2 : ℝ) ^ 100 * (2 ^ 20 + 1) := by gcongr
        _ ≤ _ := by norm_num
  set ρ := r + 8 * η with hρ
  have ρ₀ : 0 ≤ ρ := by positivity
  have ρ₁ : ρ ≤ 1e-24 := by norm_num at η₁ r₃ ⊢; linarith
  have xX : |z - y| ≤ ρ := by rw [abs_sub_comm]; exact r₂
  obtain ⟨cx, m⟩ := tan_move (x := y) (y := z) cX (by
    calc _ ≤ ρ * (1 + |Real.tan y|) := by gcongr
      _ ≤ 1e-24 * (1 + (|v.hi| + 3e-10 * (1 + |v.hi|))) := by gcongr
      _ ≤ _ := by norm_num at far ⊢; linarith)
  have sq : 1 + Real.tan y ^ 2 ≤ 1.001 * (1 + v.hi ^ 2) := by
    rw [← sq_abs (Real.tan y), ← sq_abs v.hi]
    have : |Real.tan y| ^ 2 ≤ (|v.hi| + 3e-10 * (1 + |v.hi|)) ^ 2 := by gcongr
    nlinarith
  have m₁ : |Real.tan y - Real.tan z| ≤ 1.05 * (ρ * slope) := by
    rw [abs_sub_comm]
    refine m.trans ?_
    calc _ ≤ 1.01 * (ρ * (1.001 * (1 + v.hi ^ 2))) := by gcongr
      _ ≤ 1.01 * (ρ * (1.0015 * slope)) := by
        have h : 1.001 * (1 + v.hi ^ 2) ≤ 1.0015 * slope := by linarith [sq_nonneg v.hi]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ρ₀) (by norm_num)
      _ = 1.01 * 1.0015 * (ρ * slope) := by ring
      _ ≤ _ := by have : 0 ≤ ρ * slope := by have : 0 ≤ slope := by nlinarith [sq_nonneg v.hi]
                                             positivity
                  linarith
  have s₀ : 0 ≤ slope := by nlinarith [sq_nonneg v.hi]
  have a₀ : 0 ≤ 1 / 2 ^ 106 * |v.hi| := by positivity
  have a₁ : 21.4 / 2 ^ 106 * |v.hi| = 21.4 * (1 / 2 ^ 106 * |v.hi|) := by ring
  have a₂ : 31 / 2 ^ 106 * |v.hi| = 31 * (1 / 2 ^ 106 * |v.hi|) := by ring
  -- 500·η·(1 + slope)
  have ηs : 500 * η * (1 + slope) ≤ B := by
    have h₁ : 1 + slope ≤ 1.1e41 := by
      have : v.hi ^ 2 ≤ 1.0816e40 := by
        rw [← sq_abs]
        calc _ ≤ (1.04e20 : ℝ) ^ 2 := by gcongr; linarith
          _ = _ := by norm_num
      norm_num at this ⊢; linarith
    have h₂ : 500 * η * (1 + slope) ≤ 500 * η * 1.1e41 := by gcongr
    have h₃ : e * 1 ≤ e * (1 + |v.hi|) ^ 2 := by gcongr; nlinarith
    rw [a₂] at bound
    have h₄ : η ≤ 1 / 2 ^ 250 := by
      calc η ≤ 1000 * η := le_mul_of_one_le_left hη.le (by norm_num)
        _ ≤ 1 / 2 ^ 500 := tiny_η
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    clear * - h₂ h₃ h₄ bound e₂ a₀ E₀
    norm_num at h₂ h₄ e₂ ⊢; linarith
  have g₁ := ddInputBound_ge b rd (x := X.hi) s₀ ηs
  rw [← hr] at g₁
  have rs : ρ * slope = r * slope + 8 * (η * slope) := by rw [hρ]; ring
  have ηs' : 0 ≤ η * slope := by positivity
  have rs₀ : 0 ≤ r * slope := by positivity
  refine ⟨⟨o₁, by linarith, ?_⟩, cx, ?_⟩
  · calc |v.val - Real.tan z| = |(v.val - Real.tan y) + (Real.tan y - Real.tan z)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [a₂] at bound; rw [a₁] at o₂; linarith
  · have h₁ : |Real.tan z| ≤ |Real.tan y| + 1.05 * (ρ * slope) := by
      calc _ = |Real.tan y - (Real.tan y - Real.tan z)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    have h₂ : ρ * slope ≤ 1e-3 * (1 + |v.hi|) := by
      have : slope ≤ 1.0001 * (1 + |v.hi|) ^ 2 := by rw [← sq_abs] at l₂; nlinarith
      calc ρ * slope ≤ 1e-24 * (1.0001 * (1 + |v.hi|) ^ 2) := by gcongr
        _ = 1e-24 * 1.0001 * (1 + |v.hi|) * (1 + |v.hi|) := by ring
        _ ≤ 1e-24 * 1.0001 * 1.04e20 * (1 + |v.hi|) := by gcongr
        _ ≤ _ := by gcongr; norm_num
    norm_num at h₂ tX far ⊢; linarith

/-- **The tier's result keeps its bound** wherever the code has one. -/
theorem ddTan_result (b : Build) (size : DdTrigSize) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {rd : DdReading} (hrd : rd.Fits x)
    (full : Bool) (near : ¬ddTanFar b size x rd full) :
    DdResult (ddTanValue b x rd full) (ddTanAttemptBound b size x rd full) (Real.tan x) ∧ Real.cos x ≠ 0
      ∧ 1 + |Real.tan x| ≤ 2 ^ 67 := by
  obtain ⟨r₁, r₂, r₃⟩ := ddRead_near b hrd
  unfold ddTanFar at near
  push Not at near
  obtain ⟨c₀, reach⟩ := near
  have hη := η_pos
  have X₁ : |(b.ddRead (x : ℝ) rd).hi| ≤ 2 ^ 20 + 1 := by
    have h₁ := r₁.hi_le
    have h₂ := abs_sub_abs_le_abs_sub (b.ddRead (x : ℝ) rd).val (x : ℝ)
    have h₃ : 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * 2 ^ 20 := by gcongr
    rw [U_val] at h₁; norm_num at h₂ h₃ hx ⊢; linarith
  obtain ⟨s₁, s₂⟩ := ddSinCos_err b full false r₁ X₁
  obtain ⟨k₁, k₂⟩ := ddSinCos_err b full true r₁ X₁
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, add_zero, one_mul, sin_add_pi_div_two] at s₂ k₂
  exact ddTan_of b size full X₁ s₁ k₁ s₂ k₂ c₀ reach (r₂.trans (by linarith))

end Libq
