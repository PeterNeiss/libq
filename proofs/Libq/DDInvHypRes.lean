module

public import Libq.DDInvHyp

/-!
# asinh, acosh and atanh on the double-double tier: the results

The kernels' values with the bounds of `dd_attempt` (include/q/math/detail/tiers.hpp).
-/

@[expose] public section

namespace Libq
open Real

/-! ## The results -/

/-- The constants of the bounds: the logarithm's and what each argument adds. -/
structure DdAHypSize extends DdLogSize where
  KAsinh : ℝ
  KAcosh : ℝ
  KAtanh : ℝ
  RAtanh : ℝ
  CAtanh : ℝ
  hAsinh : 17 / 2 ^ 106 ≤ KAsinh
  hAcosh : 23 / 2 ^ 106 ≤ KAcosh
  hAtanh : 8 / 2 ^ 106 ≤ KAtanh ∧ 12 / 2 ^ 106 ≤ RAtanh ∧ 1 ≤ CAtanh
  perTop : ∀ full, Per full ≤ 1

theorem ddLogPlus_ge (b : Build) (size : DdLogSize) (full : Bool) {K v : ℝ} (hK : 0 ≤ K) :
    0.999 * (size.Abs full + size.Per full * |v| + K) ≤ b.ddLogPlus (size.Abs full) (size.Per full) K v
      ∧ 0 ≤ b.ddLogPlus (size.Abs full) (size.Per full) K v := by
  obtain ⟨A₀, P₀⟩ := size.nonneg full
  have hη := η_pos; have ηs := η_le_UU
  have a₁ := prod_ge b 41 P₀ (abs_nonneg v)
  have p₀ : 0 ≤ size.Abs full + b.prod 41 (size.Per full) |v| := by
    have : 0 ≤ size.Per full * |v| := mul_nonneg P₀ (abs_nonneg _)
    rw [UU_val] at ηs; rw [U_val] at a₁; norm_num at A₀ ηs; linarith
  have a₂ := rnd_ge b p₀
  have a₂' := b.rnd_nonneg p₀
  unfold Machine.ddLogPlus Machine.ddLogBound
  have a₃ := rnd_ge b (by linarith : 0 ≤ b.rnd (size.Abs full + b.prod 41 (size.Per full) |v|) + K)
  have : 0 ≤ size.Per full * |v| := mul_nonneg P₀ (abs_nonneg _)
  refine ⟨?_, b.rnd_nonneg (by linarith)⟩
  rw [UU_val] at ηs; rw [U_val] at a₁ a₂ a₃; norm_num at A₀ ηs ⊢; linarith

noncomputable def ddAsinhValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddAsinh full (b.ddRead x rd)
noncomputable def ddAsinhBound (b : Build) (size : DdAHypSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  b.ddInputBound rd (b.ddLogPlus (size.Abs full) (size.Per full) size.KAsinh (ddAsinhValue b x rd full).hi) (b.ddRead (x : ℝ) rd).hi 1

theorem ddSigned_val {x m : DD ℝ} : (Machine.ddSigned x m).val = if x.hi < 0 then -m.val else m.val := by
  unfold Machine.ddSigned; split_ifs <;> simp [Machine.ddNeg, DD.val]; ring
theorem ddSigned_ok {x m : DD ℝ} (h : m.Ok) : (Machine.ddSigned x m).Ok := by
  unfold Machine.ddSigned; split_ifs; exacts [h.neg, h]
theorem ddSigned_hi {x m : DD ℝ} : |(Machine.ddSigned x m).hi| = |m.hi| := by
  unfold Machine.ddSigned; split_ifs <;> simp [Machine.ddNeg]

theorem DD.val_nonpos {x : DD ℝ} (h : x.Ok) (h₀ : x.hi ≤ 0) : x.val ≤ 0 := by
  have l := (abs_le.1 h.small).2
  rw [abs_of_nonpos h₀, U_val] at l
  unfold DD.val; linarith

/-- |x| as the kernels take it. -/
theorem ddSigned_abs {X : DD ℝ} (o : X.Ok) :
    (Machine.ddSigned X X).Ok ∧ (Machine.ddSigned X X).val = |X.val| ∧ (Machine.ddSigned X X).hi = |X.hi| := by
  refine ⟨ddSigned_ok o, ?_, ?_⟩
  · rw [ddSigned_val]
    split_ifs with h
    · rw [abs_of_nonpos (DD.val_nonpos o h.le)]
    · rw [abs_of_nonneg (DD.val_nonneg o (not_lt.1 h))]
  · unfold Machine.ddSigned
    split_ifs with h
    · simp [Machine.ddNeg, abs_of_neg h]
    · rw [abs_of_nonneg (not_lt.1 h)]

/-- The sign comes back as it went. -/
theorem ddSigned_err {f : ℝ → ℝ} (odd : ∀ x, f (-x) = -f x) {X m : DD ℝ} (o : X.Ok) :
    |(Machine.ddSigned X m).val - f X.val| = |m.val - f (|X.val|)| := by
  rw [ddSigned_val]
  split_ifs with h
  · rw [abs_of_nonpos (DD.val_nonpos o h.le), odd, ← abs_neg]; congr 1; ring
  · rw [abs_of_nonneg (DD.val_nonneg o (not_lt.1 h))]

theorem ddLogK_near (b : Build) (size : DdLogSize) {X : DD ℝ} (r₁ : X.Ok) (lo : 1 / 2 ^ 100 ≤ X.hi) (hi : X.hi ≤ 2 ^ 100)
    (full : Bool) : (b.ddLogK full X).Ok ∧ |(b.ddLogK full X).val - log X.val| ≤ size.Abs full + size.Per full * |(b.ddLogK full X).hi| :=
  ddLog_near b size r₁ lo hi full

set_option maxHeartbeats 2000000 in
/-- **asinh on the double-double tier**, from 0 or 2^-256 up to 2^64 in magnitude. -/
theorem ddAsinh_result (b : Build) (size : DdAHypSize) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 64)
    {rd : DdReading} (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddAsinhValue b x rd full) (ddAsinhBound b size x rd full) (arsinh x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  obtain ⟨o, -, r₂, r₃⟩ := ddRead_spec b hrd
  have sz := ddRead_size b hrd x₀
  set X := b.ddRead (x : ℝ) rd with hX
  obtain ⟨ao, av, ah⟩ := ddSigned_abs o
  set a := Machine.ddSigned X X
  have an : a = ⟨0, 0⟩ ∨ 2 ^ (-299 : ℤ) ≤ |a.hi| := by
    rcases sz with h | h
    · left; rw [show a = X by unfold a Machine.ddSigned; rw [h]; simp, h]
    · right; rw [ah, abs_abs]; exact h
  have w := ddAsinhArg_err b ao (by rw [ah]; exact abs_nonneg _) an
  obtain ⟨w₁, w₂, w₃, w₄⟩ := w.bounds (by norm_num)
  have Xb : |X.val| ≤ 2 ^ 64 * 1.001 := by
    have := abs_sub_abs_le_abs_sub X.val x
    norm_num at r₃ ⊢; nlinarith [abs_nonneg (x : ℝ)]
  have S₁ : √(1 + a.val ^ 2) ≤ 1 + a.val := sqrt_le_iff.2 ⟨by rw [av]; positivity, by nlinarith [abs_nonneg X.val]⟩
  have S₀ : 1 ≤ √(1 + a.val ^ 2) := one_le_sqrt.2 (by nlinarith)
  obtain ⟨k₁, k₂⟩ := ddLogK_near b size.toDdLogSize w.ok (by linarith) (by rw [av] at S₁ w₄; norm_num at Xb; linarith) full
  have ml := w.log (by norm_num)
  have e : arsinh a.val = log (√(1 + a.val ^ 2) + a.val) := by unfold arsinh; rw [add_comm]
  obtain ⟨A₀, P₀⟩ := size.nonneg full
  have hK := size.hAsinh
  have v := ddLogPlus_ge b size.toDdLogSize full (v := (ddAsinhValue b x rd full).hi) (by linarith [(by positivity : (0 : ℝ) ≤ 17 / 2 ^ 106)])
  have vh : |(ddAsinhValue b x rd full).hi| = |(b.ddLogK full (b.ddAsinhArg a)).hi| := ddSigned_hi
  rw [← vh] at k₂
  have Pv : 0 ≤ size.Per full * |(ddAsinhValue b x rd full).hi| := mul_nonneg P₀ (abs_nonneg _)
  refine dd_result b hrd (f := arsinh) (ddSigned_ok k₁) (A := size.Abs full + size.Per full * |(ddAsinhValue b x rd full).hi| + 13.02 * (U * U))
    (by positivity) ?_ ?_ zero_le_one ?_ (fun h => ?_)
  · change |(Machine.ddSigned X (b.ddLogK full (b.ddAsinhArg a))).val - _| ≤ _
    rw [ddSigned_err arsinh_neg o, ← av, e]
    calc _ = |((b.ddLogK full (b.ddAsinhArg a)).val - log (b.ddAsinhArg a).val) + (log (b.ddAsinhArg a).val - log (√(1 + a.val ^ 2) + a.val))| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · rw [UU_val] at *; linarith
  · rw [UU_val] at ηs; norm_num at ηs A₀ hK ⊢; linarith [v.1]
  · refine (arsinh_move _ _).trans (h.trans ?_)
    rw [mul_one]
    have := (abs_nonneg _).trans h
    have : 0 ≤ size.Abs full + size.Per full * |(ddAsinhValue b x rd full).hi| + 13.02 * (U * U) := by positivity
    linarith


noncomputable def ddAcoshValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddAcosh full (b.ddRead x rd)
noncomputable def ddAcoshBound (b : Build) (size : DdAHypSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead (x : ℝ) rd
  b.ddInputBound rd (b.ddLogPlus (size.Abs full) (size.Per full) size.KAcosh (ddAcoshValue b x rd full).hi) X.hi (b.acoshSlope X.hi)
/-- Where the code's slope is infinite or no number: a high part below 1, or 1 with an inexact reading. -/
def ddAcoshFar (b : Build) (x : ℚ) (rd : DdReading) : Prop :=
  ¬(1 < (b.ddRead (x : ℝ) rd).hi ∨ ((b.ddRead (x : ℝ) rd).hi = 1 ∧ rd.rel = 0))

set_option maxHeartbeats 2000000 in
/-- **acosh on the double-double tier**, from 1 to 2^64. -/
theorem ddAcosh_result (b : Build) (size : DdAHypSize) {x : ℚ} (x₀ : 1 ≤ (x : ℝ)) (x₁ : (x : ℝ) ≤ 2 ^ 64)
    {rd : DdReading} (hrd : rd.Fits x) (far : ¬ddAcoshFar b x rd) (full : Bool) :
    DdResult (ddAcoshValue b x rd full) (ddAcoshBound b size x rd full) (arcosh x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  obtain ⟨o, -, r₂, r₃⟩ := ddRead_spec b hrd
  unfold ddAcoshFar at far
  rw [not_not] at far
  obtain ⟨A₀, P₀⟩ := size.nonneg full
  have hK := size.hAcosh
  unfold ddAcoshBound ddAcoshValue Machine.ddAcosh
  dsimp only
  set X := b.ddRead (x : ℝ) rd with hX
  rcases far with X₁ | ⟨X₁, rel⟩
  swap
  · -- an exact 1
    have ex : rd = .exact := by cases rd <;> simp_all [DdReading.rel]
    have xe : X = ⟨x, 0⟩ := by rw [hX, ex]; rfl
    have x1 : (x : ℝ) = 1 := by rw [xe] at X₁; exact X₁
    rw [xe, x1, ddAcoshArg_one]
    obtain ⟨k₁, k₂⟩ := ddLogK_near b size.toDdLogSize (DD.Ok.of isDouble_one) (by simp [DD.of]; norm_num) (by simp [DD.of]; norm_num) full
    simp only [DD.of] at k₁ k₂
    have v := ddLogPlus_ge b size.toDdLogSize full (K := size.KAcosh) (v := (b.ddLogK full ⟨1, 0⟩).hi) (by linarith [(by positivity : (0 : ℝ) ≤ 23 / 2 ^ 106)])
    rw [ex]
    simp only [Machine.ddInputBound, DdReading.rel, ite_true, arcosh_zero]
    have one : (⟨1, 0⟩ : DD ℝ).val = 1 := by simp [DD.val]
    rw [one, log_one] at k₂
    refine ⟨k₁, v.2, ?_⟩
    have := abs_nonneg (b.ddLogK full ⟨1, 0⟩).hi
    rw [sub_zero] at k₂ ⊢
    rw [UU_val] at *; linarith
  obtain ⟨q₁, q₂, q₃, q₄⟩ := past_one_bounds o X₁
  have w := ddAcoshArg_err b o X₁
  obtain ⟨w₁, w₂, w₃, w₄⟩ := w.bounds (by norm_num)
  have xb : X.hi ≤ 2 ^ 64 * 1.01 := by
    have := (abs_le.1 r₃).2
    rw [abs_of_nonneg (by linarith)] at this
    norm_num at this x₁ ⊢; linarith
  have rr : 0 < X.val ^ 2 - 1 := by nlinarith
  have Sx : √(X.val ^ 2 - 1) ≤ X.val := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have S₀' := sqrt_nonneg (X.val ^ 2 - 1)
  obtain ⟨k₁, k₂⟩ := ddLogK_near b size.toDdLogSize w.ok (by
      have : (1 : ℝ) / 2 ^ 100 ≤ 0.9 := by norm_num
      linarith) (by
      have : X.val + √(X.val ^ 2 - 1) ≤ 2 * (2 ^ 64 * 1.01 * 1.0000001) := by linarith
      have : (2 : ℝ) * (2 ^ 64 * 1.01 * 1.0000001) * 1.0000002 ≤ 2 ^ 100 := by norm_num
      nlinarith) full
  have ml := w.log (by norm_num)
  have v := ddLogPlus_ge b size.toDdLogSize full (K := size.KAcosh) (v := (b.ddLogK full (b.ddAcoshArg X)).hi) (by linarith [(by positivity : (0 : ℝ) ≤ 23 / 2 ^ 106)])
  -- the slope at the high part, against the one at the value
  have sl := acoshSlope_near b o.hi X₁ (by norm_num at xb ⊢; linarith)
  obtain ⟨l₁, l₂⟩ := sl.bounds (by norm_num)
  have l₀ := sl.pos' (by norm_num)
  refine dd_result b hrd (f := arcosh) k₁ (A := size.Abs full + size.Per full * |(b.ddLogK full (b.ddAcoshArg X)).hi| + 10.02 * (U * U))
    (by positivity) ?_ ?_ l₀.le ?_ (fun h => ?_)
  · rw [show arcosh X.val = log (X.val + √(X.val ^ 2 - 1)) from rfl]
    calc _ = |((b.ddLogK full (b.ddAcoshArg X)).val - log (b.ddAcoshArg X).val) + (log (b.ddAcoshArg X).val - log (X.val + √(X.val ^ 2 - 1)))| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · rw [UU_val] at *; linarith
  · have hi : (2 : ℝ) ^ (-27 : ℤ) ≤ √(X.hi ^ 2 - 1) := by
      refine le_sqrt_of_sq_le ?_
      have : ((2 : ℝ) ^ (-27 : ℤ)) ^ 2 = U / 2 := by rw [hU]; norm_num
      rw [this]; nlinarith
    have S₀ : 0 < √(X.hi ^ 2 - 1) := lt_of_lt_of_le (by positivity) hi
    have s₁ : 1 / √(X.hi ^ 2 - 1) ≤ 2 ^ (27 : ℤ) := by
      rw [div_le_iff₀ S₀]
      calc (1 : ℝ) = 2 ^ (27 : ℤ) * 2 ^ (-27 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := by gcongr
    have s₂ : b.acoshSlope X.hi ≤ 2 ^ 28 := by
      have e : (2 : ℝ) ^ (27 : ℤ) = 134217728 := by norm_num
      rw [e] at s₁; norm_num; linarith
    have Pv : 0 ≤ size.Per full * |(b.ddLogK full (b.ddAcoshArg X)).hi| := mul_nonneg P₀ (abs_nonneg _)
    have t : 500 * η * (1 + b.acoshSlope X.hi) ≤ 500 * η * (1 + 2 ^ 28) := by gcongr
    rw [UU_val] at ηs; norm_num at ηs A₀ t ⊢; linarith [v.1]
  · -- the reading is far below x − 1, where the slope's first order bounds the move
    have Pv : 0 ≤ size.Per full * |(b.ddLogK full (b.ddAcoshArg X)).hi| := mul_nonneg P₀ (abs_nonneg _)
    have Aq : 0 ≤ size.Abs full + size.Per full * |(b.ddLogK full (b.ddAcoshArg X)).hi| + 10.02 * (U * U) := by positivity
    rcases rd.rel_cases with r0 | r0
    · have : X.val = x := by
        have := (abs_nonneg _).trans h
        rw [r0] at h; simp at h; linarith
      rw [this, sub_self, abs_zero]
      have : 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| * b.acoshSlope X.hi := by rw [r0]; simp
      linarith
    rw [r0]
    have Xv₁ : 1 < X.val := by linarith
    set D := 37.5 / 2 ^ 106 * |(x : ℝ)|
    have xa : |(x : ℝ)| = x := abs_of_pos (by linarith)
    have xX : (x : ℝ) ≤ 1.0000001 * X.val := by
      have hD : D = 37.5 / 2 ^ 106 * x := by change 37.5 / 2 ^ 106 * |(x : ℝ)| = _; rw [xa]
      have := (abs_le.1 r₃).1
      have : (37.5 : ℝ) / 2 ^ 106 * x ≤ 1e-20 * x := by gcongr; norm_num
      linarith
    have far : U * x / 4 ≤ X.val - 1 := by
      rcases le_total X.val 3 with h3 | h3
      · have : U * x ≤ U * 3.0001 := by gcongr; linarith
        rw [hU] at this q₁ ⊢; linarith
      · have : U * x ≤ 1 * x := by gcongr; rw [hU]; norm_num
        linarith
    have D₁ : D ≤ 1e-6 * (X.val - 1) := by
      have : D ≤ 150 * U * (U * x / 4) := by
        change 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ _; rw [xa, hU]; norm_num; linarith
      have : 150 * U * (U * x / 4) ≤ 1e-6 * (U * x / 4) := by gcongr; rw [hU]; norm_num
      linarith
    have E₁ : X.val - 1 ≤ √(X.val ^ 2 - 1) := le_sqrt_of_sq_le (by nlinarith)
    obtain ⟨-, m⟩ := arcosh_move (D := D) Xv₁ x₀ r₃ (by linarith)
    refine (m D₁).trans ?_
    -- the root at the value against the one at the high part
    have T : 0.707 * √(X.hi ^ 2 - 1) ≤ √(X.val ^ 2 - 1) := by
      rw [show 0.707 * √(X.hi ^ 2 - 1) = √(0.707 ^ 2 * (X.hi ^ 2 - 1)) by rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]]
      refine sqrt_le_sqrt ?_
      have : X.val + 1 ≥ 0.9999999 * (X.hi + 1) := by linarith
      nlinarith
    have S₀ : 0 < √(X.hi ^ 2 - 1) := sqrt_pos.2 (by nlinarith)
    have e₁ : 1.01 * D / √(X.val ^ 2 - 1) ≤ 1.01 * D / (0.707 * √(X.hi ^ 2 - 1)) := by gcongr
    have e₂ : D ≤ 37.5 / 2 ^ 106 * (1.0000003 * X.hi) := by
      change 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ _; rw [xa]; gcongr; linarith
    have e₃ : 1.01 * D / (0.707 * √(X.hi ^ 2 - 1)) ≤ 1.01 * (37.5 / 2 ^ 106 * (1.0000003 * X.hi)) / (0.707 * √(X.hi ^ 2 - 1)) := by gcongr
    have e₄ : 0.9999999 * (1 / √(X.hi ^ 2 - 1)) ≤ b.acoshSlope X.hi := l₁
    have Xh : |X.hi| = X.hi := abs_of_pos (by linarith)
    rw [Xh]
    have e₅ : 1.01 * (37.5 / 2 ^ 106 * (1.0000003 * X.hi)) / (0.707 * √(X.hi ^ 2 - 1))
        ≤ 1.05 * (((1 / 2 ^ 100 : ℚ) : ℝ) * X.hi * (0.9999999 * (1 / √(X.hi ^ 2 - 1)))) := by
      rw [div_le_iff₀ (by positivity)]
      have : X.hi * (1 / √(X.hi ^ 2 - 1)) * √(X.hi ^ 2 - 1) = X.hi := by field_simp
      push_cast
      nlinarith [this, (by linarith : (0 : ℝ) ≤ X.hi)]
    have e₆ : ((1 / 2 ^ 100 : ℚ) : ℝ) * X.hi * (0.9999999 * (1 / √(X.hi ^ 2 - 1))) ≤ ((1 / 2 ^ 100 : ℚ) : ℝ) * X.hi * b.acoshSlope X.hi := by
      exact mul_le_mul_of_nonneg_left e₄ (by push_cast; positivity)
    linarith

/-! ## atanh -/

/-- `times_sign(v, ±½)`: exact but next to the least doubles, where only its size counts. -/
theorem ddHalf_spec (b : Build) {X v : DD ℝ} (o : v.Ok) :
    (b.ddHalf X v).Fair ∧ |(b.ddHalf X v).val - (if X.hi < 0 then -1 / 2 else 1 / 2) * v.val| ≤ 2 * η
      ∧ |v.hi| ≤ 2 * |(b.ddHalf X v).hi| + 2 * η := by
  have hη := η_pos
  have half : ∀ {t : ℝ}, IsDouble t → |b.rnd (t * (1 / 2)) - t * (1 / 2)| ≤ η := fun ht => by
    have := b.rnd_mul_zpow ht (-1); rwa [zpow_neg_one, ← one_div] at this
  have shape : ∀ c : ℝ, (c = 1 / 2 ∨ c = -1 / 2) → ∀ t : ℝ, IsDouble t → |b.rnd (t * c) - t * c| ≤ η ∧ |b.rnd (t * c)| = |b.rnd (t * (1 / 2))| := by
    intro c hc t ht
    rcases hc with rfl | rfl
    · exact ⟨half ht, rfl⟩
    · have e : t * (-1 / 2) = -(t * (1 / 2)) := by ring
      rw [e, b.rnd_neg, abs_neg, show -b.rnd (t * (1 / 2)) - -(t * (1 / 2)) = -(b.rnd (t * (1 / 2)) - t * (1 / 2)) by ring, abs_neg]
      exact ⟨half ht, rfl⟩
  set c : ℝ := if X.hi < 0 then -1 / 2 else 1 / 2 with hc
  have hc' : c = 1 / 2 ∨ c = -1 / 2 := by rw [hc]; split_ifs <;> simp
  have hd : b.ddHalf X v = ⟨b.rnd (v.hi * c), b.rnd (v.lo * c)⟩ := rfl
  rw [hd]
  obtain ⟨h₁, h₂⟩ := shape c hc' v.hi o.hi
  obtain ⟨l₁, -⟩ := shape c hc' v.lo o.lo
  have ca : |c| = 1 / 2 := by rcases hc' with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total (2 ^ (-900 : ℤ)) |v.hi| with big | small
    · -- normal: the high part is exact, and half of a last bit is a double
      left
      have dh : IsDouble (v.hi * c) := by
        rcases hc' with h | h <;> rw [h]
        · have := o.hi.mul_zpow_big big (m := -1) (by norm_num); rwa [zpow_neg_one, ← one_div] at this
        · have := (o.hi.mul_zpow_big big (m := -1) (by norm_num)).neg; rw [zpow_neg_one] at this; convert this using 1; ring
      rw [b.rnd_eq dh]
      refine ⟨dh, b.rnd_double _, ?_⟩
      change |b.rnd (v.lo * c)| ≤ U * |v.hi * c|
      have du : IsDouble (U * |v.hi * c|) := by
        rw [abs_mul, ca, show U * (|v.hi| * (1 / 2)) = |v.hi| * 2 ^ (-54 : ℤ) by unfold U; rw [zpow_neg, zpow_neg]; norm_num; ring]
        exact o.hi.abs.mul_zpow_big (by rwa [abs_abs]) (by norm_num)
      have l := o.small
      have lc : |v.lo * c| ≤ U * |v.hi * c| := by rw [abs_mul, abs_mul, ca, ← mul_assoc]; gcongr
      obtain ⟨a₁, a₂⟩ := abs_le.1 lc
      have m₁ := b.rnd_mono a₁
      have m₂ := b.rnd_mono a₂
      rw [b.rnd_neg, b.rnd_eq du] at m₁
      rw [b.rnd_eq du] at m₂
      exact abs_le.2 ⟨m₁, m₂⟩
    · right
      have l := o.small
      have hb : |v.lo| ≤ |v.hi| := by have := U_pos; rw [U_val] at l; linarith [abs_nonneg v.hi]
      have η₁ : η ≤ 2 ^ (-901 : ℤ) := by unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have e : (2 : ℝ) ^ (-900 : ℤ) = 2 * 2 ^ (-901 : ℤ) := by rw [show (-900 : ℤ) = 1 + -901 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      have tiny : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-500 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine ⟨b.rnd_double _, b.rnd_double _, ?_, ?_⟩
      · have a := abs_sub_abs_le_abs_sub (b.rnd (v.hi * c)) (v.hi * c)
        rw [abs_mul, ca] at a; linarith
      · have a := abs_sub_abs_le_abs_sub (b.rnd (v.lo * c)) (v.lo * c)
        rw [abs_mul, ca] at a; linarith
  · change |b.rnd (v.hi * c) + b.rnd (v.lo * c) - c * (v.hi + v.lo)| ≤ _
    calc _ = |(b.rnd (v.hi * c) - v.hi * c) + (b.rnd (v.lo * c) - v.lo * c)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · change |v.hi| ≤ 2 * |b.rnd (v.hi * c)| + 2 * η
    have a := abs_sub_abs_le_abs_sub (v.hi * c) (b.rnd (v.hi * c))
    rw [abs_sub_comm] at a
    rw [abs_mul, ca] at a; linarith

theorem ddAtanhBound_ge (b : Build) (size : DdLogSize) (full : Bool) {K R C v : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hC : 1 ≤ C) :
    0.999 * (1 / 2 * (size.Abs full + size.Per full * |2 * v| + K + R)) ≤ b.ddAtanhBound (size.Abs full) (size.Per full) K R C v := by
  obtain ⟨A₀, P₀⟩ := size.nonneg full
  have hη := η_pos; have ηs := η_le_UU
  have p := mul_nonneg P₀ (abs_nonneg (2 * v))
  have a₁ := prod_ge b 41 P₀ (abs_nonneg (2 * v))
  rw [UU_val] at ηs; rw [U_val] at a₁
  have p₀ : 0 ≤ size.Abs full + b.prod 41 (size.Per full) |2 * v| := by norm_num at A₀ ηs; linarith
  have a₂ := rnd_ge b p₀
  have z₂ := b.rnd_nonneg p₀
  unfold Machine.ddAtanhBound Machine.ddLogBound
  set B₁ := b.rnd (size.Abs full + b.prod 41 (size.Per full) |2 * v|)
  have a₃ := rnd_ge b (by linarith : 0 ≤ B₁ + K)
  have z₃ := b.rnd_nonneg (by linarith : 0 ≤ B₁ + K)
  set B₂ := b.rnd (B₁ + K)
  have a₄ := rnd_ge b (by linarith : 0 ≤ B₂ + R)
  have z₄ := b.rnd_nonneg (by linarith : 0 ≤ B₂ + R)
  set B₃ := b.rnd (B₂ + R)
  have a₅ := rnd_ge b (by linarith : 0 ≤ B₃ * (1 / 2))
  have z₅ := b.rnd_nonneg (by linarith : 0 ≤ B₃ * (1 / 2))
  set B₄ := b.rnd (B₃ * (1 / 2))
  have a₆ := rnd_ge b (by positivity : 0 ≤ B₄ * C)
  have c : B₄ ≤ B₄ * C := le_mul_of_one_le_right z₅ hC
  rw [U_val] at a₂ a₃ a₄ a₅ a₆
  norm_num at A₀ ηs; linarith


noncomputable def ddAtanhValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ := b.ddAtanh full (b.ddRead x rd)
noncomputable def ddAtanhAttemptBound (b : Build) (size : DdAHypSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead (x : ℝ) rd
  b.ddInputBound rd (b.ddAtanhBound (size.Abs full) (size.Per full) size.KAtanh size.RAtanh size.CAtanh (ddAtanhValue b x rd full).hi)
    X.hi (b.atanhSlope X.hi)
/-- A reading whose high part reaches ±1: there the code's slope is infinite. -/
def ddAtanhFar (b : Build) (x : ℚ) (rd : DdReading) : Prop := 1 ≤ |(b.ddRead (x : ℝ) rd).hi|

/-- The two arguments 1 ± |x| of the quotient's logarithm. -/
theorem ddAtanh_args (b : Build) {a : DD ℝ} (o : a.Ok) (a₀ : 0 ≤ a.hi) (a₁ : a.hi < 1) (lo : |a.lo| ≤ |1 - a.val|) :
    RelDD (b.ddAddOne a 1) (1 + a.val) 2.02 ∧ RelDD (b.ddAddOne (Machine.ddNeg a) 1) (1 - a.val) 6.1
      ∧ a.val < 1 ∧ (1 - a.hi) / 2 ≤ 1 - a.val ∧ U ≤ 1 - a.hi := by
  have one := isDouble_one
  have hU := U_val; have U₀ := U_pos
  have v₀ := DD.val_nonneg o a₀
  have hb := o.hi.below_one a₁
  have vl : a.val = a.hi + a.lo := rfl
  have v₁ : a.val < 1 := by
    by_contra hc
    push Not at hc
    rw [abs_of_nonpos (by linarith : 1 - a.val ≤ 0)] at lo
    have := le_abs_self a.lo
    linarith
  rw [abs_of_pos (by linarith : 0 < 1 - a.val)] at lo
  have far : (1 - a.hi) / 2 ≤ 1 - a.val := by have := le_abs_self a.lo; linarith
  refine ⟨(RelDD.addOne b o a₀ v₀ (k := 0) (by norm_num) (by simp)).mono (by norm_num), ?_, v₁, far, by linarith⟩
  rcases le_total (1 / 2) a.hi with h | h
  · obtain ⟨c₁, c₂⟩ := b.ddAddOne_cancel o.neg one (by change 1 / 4 ≤ |-a.hi|; rw [abs_neg, abs_of_nonneg a₀]; linarith)
      (by change |-a.hi| ≤ 4; rw [abs_neg, abs_of_nonneg a₀]; linarith) (by rw [abs_one]; norm_num)
      (by change |-a.hi + 1| ≤ |-a.hi|; rw [abs_neg, abs_of_nonneg a₀, abs_of_pos (by linarith)]; linarith)
      (by change |-a.hi + 1| ≤ |1|; rw [abs_one, abs_of_pos (by linarith)]; linarith)
    refine ⟨c₁, by linarith, ?_⟩
    rw [c₂, show (Machine.ddNeg a).val + 1 - (1 - a.val) = 0 by unfold DD.val Machine.ddNeg; ring, abs_zero]
    have : 0 ≤ 1 - a.val := by linarith
    positivity
  · obtain ⟨c₁, c₂⟩ := b.ddAddOne_err o.neg one (by
      change |-a.hi| + |1| ≤ 1000 * |-a.hi + 1| + _
      rw [abs_neg, abs_of_nonneg a₀, abs_one, abs_of_pos (by linarith)]; linarith [Build.slack_pos])
    change _ ≤ 2.01 * (U * U) * (|-a.hi| + |1|) at c₂
    rw [abs_neg, abs_of_nonneg a₀, abs_one] at c₂
    refine ⟨c₁, by linarith, ?_⟩
    have e : (Machine.ddNeg a).val + 1 = 1 - a.val := by unfold DD.val Machine.ddNeg; ring
    rw [e] at c₂
    refine c₂.trans ?_
    have : U * U * (a.hi + 1) ≤ U * U * (3.01 * (1 - a.val)) := by
      gcongr; have := (abs_le.1 o.small).2; rw [abs_of_nonneg a₀] at this; nlinarith
    have : 0 ≤ U * U * (1 - a.val) := mul_nonneg (by positivity) (by linarith)
    linarith

set_option maxHeartbeats 10000000 in
/-- **atanh on the double-double tier**: a high part below 1 in magnitude, whose low part keeps it a step from ±1. -/
theorem ddAtanh_result (b : Build) (size : DdAHypSize) {x : ℚ} (x₀ : |(x : ℝ)| < 1) {rd : DdReading} (hrd : rd.Fits x)
    (far : ¬ddAtanhFar b x rd) (full : Bool) :
    DdResult (ddAtanhValue b x rd full) (ddAtanhAttemptBound b size x rd full) (artanh x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  obtain ⟨o, ones, r₂, r₃⟩ := ddRead_spec b hrd
  unfold ddAtanhFar at far
  push Not at far
  obtain ⟨A₀, P₀⟩ := size.nonneg full
  obtain ⟨hK, hR, hC⟩ := size.hAtanh
  unfold ddAtanhAttemptBound ddAtanhValue Machine.ddAtanh
  dsimp only
  set X := b.ddRead (x : ℝ) rd with hX
  obtain ⟨ao, av, ah⟩ := ddSigned_abs o
  set a := Machine.ddSigned X X
  have al : |a.lo| ≤ |1 - a.val| := by
    have l : |a.lo| = |X.lo| := by unfold a Machine.ddSigned; split_ifs <;> simp [Machine.ddNeg]
    rw [l, av]
    rcases le_total 0 X.val with h | h
    · rw [abs_of_nonneg h]; exact ones.1
    · rw [abs_of_nonpos h, show 1 - -X.val = -(-1 - X.val) by ring, abs_neg]; exact ones.2
  obtain ⟨N, D, v₁, f₁, U₁⟩ := ddAtanh_args b ao (by rw [ah]; exact abs_nonneg _) (by rw [ah]; exact far) al
  have α₀ : 0 ≤ a.val := by rw [av]; exact abs_nonneg _
  set α := a.val with hα
  obtain ⟨n₁, n₂, n₃, n₄⟩ := N.bounds (by norm_num)
  obtain ⟨m₁, m₂, m₃, m₄⟩ := D.bounds (by norm_num)
  have dlow : 1 / 2 ^ 56 ≤ (b.ddAddOne (Machine.ddNeg a) 1).hi := by
    have h₁ : U / 2 ≤ 1 - α := by linarith
    have h₂ : (1 : ℝ) / 2 ^ 56 ≤ 0.9999998 * (U / 2) := by rw [hU]; norm_num
    have h₃ : 0.9999998 * (U / 2) ≤ 0.9999998 * (1 - α) := by gcongr
    linarith
  obtain ⟨k₁, k₂⟩ := ddRatio_near b size.toDdLogSize N.ok D.ok (by linarith) (by linarith) dlow (by linarith) full
  set v := b.ddRatioLog full (b.ddAddOne a 1) (b.ddAddOne (Machine.ddNeg a) 1)
  obtain ⟨h₁, h₂, h₃⟩ := ddHalf_spec b (X := X) k₁
  set R := b.ddHalf X v
  -- the quotient's logarithm against atanh |x|
  have lq : |log ((b.ddAddOne a 1).val / (b.ddAddOne (Machine.ddNeg a) 1).val) - log ((1 + α) / (1 - α))| ≤ 8.13 * (U * U) := by
    have p₁ := N.log (by norm_num); have p₂ := D.log (by norm_num)
    have n₀ : 0 < (b.ddAddOne a 1).val := by linarith
    have d₀ : 0 < (b.ddAddOne (Machine.ddNeg a) 1).val := by linarith [N.pos, D.pos]
    rw [log_div n₀.ne' d₀.ne', log_div (by linarith) (by linarith)]
    calc _ = |(log (b.ddAddOne a 1).val - log (1 + α)) - (log (b.ddAddOne (Machine.ddNeg a) 1).val - log (1 - α))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  have at₀ : artanh α = 1 / 2 * log ((1 + α) / (1 - α)) := by
    rw [artanh_eq_half_log ⟨by linarith, by linarith⟩]
  -- what the value is within, for the value read
  have sgn : (if X.hi < 0 then -1 / 2 else 1 / 2) * artanh α * 2 = artanh X.val := by
    rw [av]
    split_ifs with h
    · rw [abs_of_nonpos (DD.val_nonpos o h.le), artanh_neg']; ring
    · rw [abs_of_nonneg (DD.val_nonneg o (not_lt.1 h))]; ring
  have cs : |(if X.hi < 0 then -1 / 2 else 1 / 2 : ℝ)| = 1 / 2 := by split_ifs <;> norm_num
  set Av := size.Abs full + size.Per full * |v.hi| with hAv
  have Pv : 0 ≤ size.Per full * |v.hi| := mul_nonneg P₀ (abs_nonneg _)
  have close : |R.val - artanh X.val| ≤ 1 / 2 * (Av + 20.13 * (U * U)) + 2 * η := by
    rw [← sgn, at₀]
    set c : ℝ := if X.hi < 0 then -1 / 2 else 1 / 2
    have e : R.val - c * (1 / 2 * log ((1 + α) / (1 - α))) * 2 = (R.val - c * v.val) + c * (v.val - log ((b.ddAddOne a 1).val / (b.ddAddOne (Machine.ddNeg a) 1).val))
        + c * (log ((b.ddAddOne a 1).val / (b.ddAddOne (Machine.ddNeg a) 1).val) - log ((1 + α) / (1 - α))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, cs]
    rw [UU_val] at *; linarith
  -- the bound
  have B₀ := ddAtanhBound_ge b size.toDdLogSize full (v := R.hi) (by linarith [(by positivity : (0 : ℝ) ≤ 8 / 2 ^ 106)])
    (by linarith [(by positivity : (0 : ℝ) ≤ 12 / 2 ^ 106)]) hC (K := size.KAtanh) (R := size.RAtanh) (C := size.CAtanh)
  set B := b.ddAtanhBound (size.Abs full) (size.Per full) size.KAtanh size.RAtanh size.CAtanh R.hi
  have twice : |2 * R.hi| = 2 * |R.hi| := by rw [abs_mul, abs_two]
  rw [twice] at B₀
  have PR : size.Per full * |v.hi| ≤ size.Per full * (2 * |R.hi| + 2 * η) := by gcongr
  have Per₁ : size.Per full ≤ 1 := size.perTop full
  have Pη : size.Per full * η ≤ 1 * η := by gcongr
  -- the slope
  have sl := atanhSlope_near b o.hi far
  obtain ⟨l₁, l₂⟩ := sl.bounds (by norm_num)
  have l₀ := sl.pos' (by norm_num)
  set h := |X.hi| with hh
  have hX' : (1 - X.hi) * (1 + X.hi) = (1 - h) * (1 + h) := by rw [hh]; have := abs_mul_abs_self X.hi; linarith
  rw [hX'] at l₁ l₂
  rw [ah] at U₁ f₁
  have q₀ : 0 < (1 - h) * (1 + h) := by have := abs_nonneg X.hi; nlinarith
  have q₁ : U ≤ (1 - h) * (1 + h) := by have := abs_nonneg X.hi; nlinarith
  set sp := b.atanhSlope X.hi
  have sp₁ : sp ≤ 2 ^ 54 := by
    have : 1 / ((1 - h) * (1 + h)) ≤ 1 / U := by gcongr
    have e : (1 : ℝ) / U = 2 ^ 53 := by rw [hU]; norm_num
    rw [e] at this
    generalize 1 / ((1 - h) * (1 + h)) = w at *
    norm_num at this ⊢; linarith
  have η₀ : 500 * η * (1 + sp) ≤ B := by
    have t : 500 * η * (1 + sp) ≤ 500 * η * (1 + 2 ^ 54) := by gcongr
    have hb : 0 ≤ size.Per full * (2 * |R.hi|) := mul_nonneg P₀ (by positivity)
    have e := η_le_200
    have : 500 * η * (1 + 2 ^ 54) ≤ 1 / 2 ^ 106 := by norm_num at e ⊢; linarith
    norm_num at A₀ hK hR; linarith
  have tot := ddInputBound_ge b rd (x := X.hi) l₀.le η₀
  have Bg : 0 ≤ B := le_trans (by positivity) η₀
  refine ⟨h₁, le_trans (by have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ ((rd.rel : ℚ) : ℝ) by
      rcases rd.rel_cases with r0 | r0 <;> rw [r0] <;> norm_num) (abs_nonneg X.hi)) l₀.le; positivity) tot, ?_⟩
  -- the input's part
  have mv : |artanh X.val - artanh x| ≤ 1.1722 * (((rd.rel : ℚ) : ℝ) * |X.hi| * sp) := by
    rcases rd.rel_cases with r0 | r0
    · have : X.val = x := by
        have := r₂; rw [r0] at this; simp at this; linarith
      rw [this, sub_self, abs_zero, r0]; simp
    rw [r0]
    have xa : |(x : ℝ)| ≤ 1.0000001 * |X.val| := by
      have := abs_sub_abs_le_abs_sub (x : ℝ) X.val
      rw [abs_sub_comm] at this
      have : (37.5 : ℝ) / 2 ^ 106 * |(x : ℝ)| ≤ 1e-20 * |(x : ℝ)| := by gcongr; norm_num
      linarith
    have αh : α ≤ 1.0000001 * h := by
      have := (abs_le.1 ao.hi_near).1; rw [ah, abs_of_nonneg α₀, hU] at this; linarith
    have hα' : |X.val| = α := av.symm
    set D := 37.5 / 2 ^ 106 * |(x : ℝ)| with hD
    have D₀ : 0 ≤ D := by positivity
    have Dh : D ≤ 37.5 * 1.0000003 / 2 ^ 106 * h := by
      rw [hD]
      calc 37.5 / 2 ^ 106 * |(x : ℝ)| ≤ 37.5 / 2 ^ 106 * (1.0000001 * (1.0000001 * h)) := by gcongr; rw [hα'] at xa; linarith
        _ ≤ _ := by have := abs_nonneg X.hi; rw [← hh] at this; nlinarith
    have Dκ : D ≤ 1e-9 * (1 - |X.val|) := by
      rw [hα']
      have h₁ : D ≤ 38 / 2 ^ 106 := by have := abs_nonneg X.hi; rw [← hh] at this; nlinarith
      have h₂ : U / 2 ≤ 1 - α := by linarith
      rw [hU] at h₂; norm_num at h₁ h₂ ⊢; linarith
    have m := artanh_move (X := X.val) (x := x) (D := D) (κ := 1e-9) (by rw [hα']; exact v₁) x₀ r₃
      (by have := abs_nonneg X.hi; rw [← hh] at this; nlinarith) Dκ (by norm_num)
    rw [hα'] at m
    refine m.trans ?_
    -- both sides over the slope's denominator
    have p₁ : 0 < 1 - α := by linarith
    have p₂ : (1 - h) / 2 ≤ 1 - α := f₁
    have p₃ : 0.9999999 * (1 + h) ≤ 1 + α := by have := (abs_le.1 ao.hi_near).2; rw [ah, abs_of_nonneg α₀, hU] at this; linarith
    have p₄ : 0 < 1 - h := by have := abs_nonneg X.hi; nlinarith
    have k₀ : D / (1 - α) / (1 - 1e-9) ≤ D * 2.0000001 / (1 - h) := by
      rw [div_div, div_le_div_iff₀ (by positivity) p₄]
      have := mul_le_mul_of_nonneg_left p₂ D₀
      have : 0 ≤ D * (1 - α) := mul_nonneg D₀ p₁.le
      nlinarith
    have k₁' : 1.0011 * D / (1 + α) ≤ 1.0012 * D / (1 + h) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul_of_nonneg_left p₃ D₀
      have : 0 ≤ D * (1 + h) := mul_nonneg D₀ (by have := abs_nonneg X.hi; rw [← hh] at this; linarith)
      linarith
    have k₂' : 1 / 2 * (D * 2.0000001 / (1 - h) + 1.0012 * D / (1 + h)) ≤ 2.0001 * (D / ((1 - h) * (1 + h))) := by
      have n₁ : 1 - h ≠ 0 := p₄.ne'
      have n₂ : 1 + h ≠ 0 := by have := abs_nonneg X.hi; rw [← hh] at this; linarith
      have e : 1 / 2 * (D * 2.0000001 / (1 - h) + 1.0012 * D / (1 + h)) = D / ((1 - h) * (1 + h)) * (1 / 2 * (2.0000001 * (1 + h) + 1.0012 * (1 - h))) := by
        field_simp
      rw [e, mul_comm (2.0001 : ℝ)]
      gcongr
      have := abs_nonneg X.hi; rw [← hh] at this; linarith
    have k₃ : D / ((1 - h) * (1 + h)) ≤ 37.5 * 1.0000003 / 2 ^ 106 * h * (1 / ((1 - h) * (1 + h))) := by
      rw [mul_one_div]; gcongr
    have k₄ : 37.5 * 1.0000003 / 2 ^ 106 * h * (1 / ((1 - h) * (1 + h))) ≤ 0.58601 * ((((1 / 2 ^ 100 : ℚ) : ℝ)) * h * sp) := by
      have : h * (0.9999999 * (1 / ((1 - h) * (1 + h)))) ≤ h * sp := by gcongr
      push_cast
      have e : 37.5 * 1.0000003 / 2 ^ 106 * h * (1 / ((1 - h) * (1 + h))) = 37.5 * 1.0000003 / 2 ^ 106 / 0.9999999 * (h * (0.9999999 * (1 / ((1 - h) * (1 + h))))) := by
        field_simp
      rw [e]
      have : 0 ≤ h * (0.9999999 * (1 / ((1 - h) * (1 + h)))) := by positivity
      nlinarith
    have k₅ : 1 / 2 * (D / (1 - α) / (1 - 1e-9) + 1.0011 * D / (1 + α)) ≤ 1 / 2 * (D * 2.0000001 / (1 - h) + 1.0012 * D / (1 + h)) := by
      gcongr
    push_cast at k₄ ⊢
    rw [← hh]
    have z : 0 ≤ 1 / 2 ^ 100 * h * sp := by have := abs_nonneg X.hi; rw [← hh] at this; positivity
    calc _ ≤ _ := k₅
      _ ≤ _ := k₂'
      _ ≤ 2.0001 * (37.5 * 1.0000003 / 2 ^ 106 * h * (1 / ((1 - h) * (1 + h)))) := mul_le_mul_of_nonneg_left k₃ (by norm_num)
      _ ≤ 2.0001 * (0.58601 * (1 / 2 ^ 100 * h * sp)) := mul_le_mul_of_nonneg_left k₄ (by norm_num)
      _ ≤ _ := by linarith
  -- together
  have hrel : 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| * sp := mul_nonneg (mul_nonneg (by rcases rd.rel_cases with r0 | r0 <;> rw [r0] <;> norm_num) (abs_nonneg _)) l₀.le
  have e₂ := η_le_200
  have η₂ : η ≤ 1e-9 / 2 ^ 106 := by norm_num at e₂ ⊢; linarith
  have hK' : 8 / 2 ^ 106 ≤ size.KAtanh := hK
  have hR' : 12 / 2 ^ 106 ≤ size.RAtanh := hR
  have A₀' : 8 / 2 ^ 106 ≤ size.Abs full := A₀
  rw [hAv] at close
  rw [UU_val] at close
  have ex : size.Per full * (2 * |R.hi|) = 2 * (size.Per full * |R.hi|) := by ring
  have ex' : size.Per full * (2 * |R.hi| + 2 * η) = 2 * (size.Per full * |R.hi|) + 2 * (size.Per full * η) := by ring
  rw [ex] at B₀
  rw [ex'] at PR
  calc |R.val - artanh x| = |(R.val - artanh X.val) + (artanh X.val - artanh x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      have Rh := abs_nonneg R.hi
      have PR₀ : 0 ≤ size.Per full * |R.hi| := mul_nonneg P₀ Rh
      have t₁ : 1.188 * (B + ((rd.rel : ℚ) : ℝ) * |X.hi| * sp) ≤ 1.2 * b.ddInputBound rd B X.hi sp := by linarith only [tot]
      have t₂ : 1.188 * (0.999 * (1 / 2 * (size.Abs full + 2 * (size.Per full * |R.hi|) + size.KAtanh + size.RAtanh))) ≤ 1.188 * B := by
        linarith only [B₀]
      linarith only [close, mv, t₁, t₂, PR, Pη, hK', hR', A₀', η₂, hη, hrel, PR₀]

end Libq
