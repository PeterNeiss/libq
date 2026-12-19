module

public import Libq.AsinFull

/-!
# asin and acos on the double-double tier: the results

The kernels' values with the bounds of `dd_attempt` (include/q/math/detail/tiers.hpp): `Set::Arc`, and for an inexact
reading its 2^-100 times |x.hi| times the slope 1/√((1 − x.hi)(1 + x.hi)) in double. Where the reading's high part
leaves (−1, 1), or reaches ±1 inexactly, that slope is no number or infinite and the tier decides nothing.
-/

@[expose] public section

namespace Libq
open Real

/-- The kernels' bounds `Set::Arc`, as `cases.cpp` prints them. -/
structure DdAsinSize where
  Arc : Bool → ℝ
  hLean : 5.35e-22 ≤ Arc false
  hFull : 36 / 2 ^ 106 ≤ Arc true

/-- What the proofs give each set. -/
noncomputable def arcBound (full : Bool) : ℝ := if full then 35.2 / 2 ^ 106 else 5.35e-22

theorem DdAsinSize.ge (size : DdAsinSize) (full : Bool) : 0.98 * arcBound full ≤ size.Arc full ∧ 0 ≤ arcBound full
    ∧ 1 / 2 ^ 110 ≤ size.Arc full := by
  have h₁ := size.hLean; have h₂ := size.hFull
  cases full
  · simp only [arcBound]; norm_num at h₁ ⊢; exact ⟨by linarith, by linarith⟩
  · simp only [arcBound]; norm_num at h₂ ⊢; exact ⟨by linarith, by linarith⟩

/-- asin or acos. -/
noncomputable def arcFn (acos : Bool) (v : ℝ) : ℝ := if acos then arccos v else arcsin v

/-- **Both kernels** of asin and acos, for a double-double with |x.hi| < 1, or ±1 exactly, 0 or past 2^-257. -/
theorem ddArc_err (b : Build) (full acos : Bool) {X : DD ℝ} (o : X.Ok) (nX : X.Ones)
    (h₁ : |X.hi| < 1 ∨ (|X.hi| = 1 ∧ X.lo = 0)) (h₂ : X = ⟨0, 0⟩ ∨ 1 / 2 ^ 257 ≤ |X.hi|) :
    (b.ddArc full acos X).Ok ∧ |(b.ddArc full acos X).val - arcFn acos X.val| ≤ arcBound full := by
  unfold Machine.ddArc arcBound arcFn
  cases full
  · simpa using ddArcLean_err b acos o nX h₁
  · simpa using ddArcFull_err b acos o nX h₁ h₂

/-! ## The input's rounding -/

/-- arcsin's slope bounds its move where both ends lie within M < 1 in magnitude (mean value theorem). -/
theorem arcsin_lip_near {p q M : ℝ} (hp : |p| ≤ M) (hq : |q| ≤ M) (M₁ : M < 1) :
    |arcsin p - arcsin q| ≤ |p - q| / √((1 - M) * (1 + M)) := by
  wlog h : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p]; exact this hq hp (not_le.1 h).le
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨p₁, p₂⟩ := abs_le.1 hp
  obtain ⟨q₁, q₂⟩ := abs_le.1 hq
  obtain ⟨c, ⟨c₁, c₂⟩, hc⟩ := exists_hasDerivAt_eq_slope arcsin (fun y => 1 / √(1 - y ^ 2)) h
    continuous_arcsin.continuousOn fun y hy => hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])
  have r₀ : 0 < (1 - M) * (1 + M) := by nlinarith
  have e : arcsin p - arcsin q = (p - q) * (1 / √(1 - c ^ 2)) := by
    rw [hc]; field_simp [show (p - q) ≠ 0 by linarith]
  have s : 1 / √(1 - c ^ 2) ≤ 1 / √((1 - M) * (1 + M)) :=
    one_div_le_one_div_of_le (sqrt_pos.2 r₀) (sqrt_le_sqrt (by nlinarith))
  rw [e, abs_mul, abs_of_pos (sub_pos.2 h), abs_of_nonneg (by positivity)]
  calc (p - q) * (1 / √(1 - c ^ 2)) ≤ (p - q) * (1 / √((1 - M) * (1 + M))) := mul_le_mul_of_nonneg_left s (by linarith)
    _ = _ := by ring

/-- 1 − |x| from its high part: at least half of 1 − |x.hi|, where no ±1 is nearer than x.hi. -/
theorem one_sub_abs_half {X : DD ℝ} (o : X.Ok) (n : X.Ones) (h : |X.hi| < 1) : (1 - |X.hi|) / 2 ≤ 1 - |X.val| := by
  rcases le_total 0 X.hi with h₀ | h₀
  · have v₀ := DD.val_nonneg o h₀
    rw [abs_of_nonneg h₀] at h ⊢; rw [abs_of_nonneg v₀]
    have e : X.val = X.hi + X.lo := rfl
    have n₁ := n.1
    rcases le_total X.lo 0 with l | l
    · linarith
    · rcases le_total X.val 1 with c | c
      · rw [abs_of_nonneg l, abs_of_nonneg (by linarith)] at n₁; linarith
      · rw [abs_of_nonneg l, abs_of_nonpos (by linarith)] at n₁; linarith
  · have v₀ := DD.val_nonpos o h₀
    rw [abs_of_nonpos h₀] at h ⊢; rw [abs_of_nonpos v₀]
    have e : X.val = X.hi + X.lo := rfl
    have n₂ := n.2
    rcases le_total 0 X.lo with l | l
    · linarith
    · rcases le_total (-1) X.val with c | c
      · rw [abs_of_nonpos l, abs_of_nonpos (by linarith)] at n₂; linarith
      · rw [abs_of_nonpos l, abs_of_nonneg (by linarith)] at n₂; linarith

set_option maxHeartbeats 2000000 in
/-- **The reading's move** of arcsin: within 0.83 of what the code adds for it, as ddRead is within 37.5·U² of x and
1 − |ξ| stays above half of 1 − |x.hi| between them. -/
theorem arcsin_read_move {X : DD ℝ} {x S : ℝ} (o : X.Ok) (n : X.Ones) (h : |X.hi| < 1) (x₁ : |x| ≤ 1)
    (r₂ : |X.val - x| ≤ 1 / 2 ^ 100 * |X.hi|) (r₃ : |X.val - x| ≤ 37.5 / 2 ^ 106 * |x|)
    (hS : 0.9999999 * (1 / √((1 - X.hi) * (1 + X.hi))) ≤ S) :
    |arcsin X.val - arcsin x| ≤ 1.05 * (1 / 2 ^ 100 * |X.hi| * S) := by
  have hU := U_val; have U₀ := U_pos
  have hd := o.hi.abs.below_one h
  have half := one_sub_abs_half o n h
  set δ := 1 - |X.hi| with hδ
  have δ₀ : U ≤ δ := by rw [hδ]; linarith
  have vl := o.val_le
  have xa : |x| ≤ 1.0000001 * |X.hi| := by
    have := abs_sub_abs_le_abs_sub x X.val
    rw [abs_sub_comm] at this
    have : 1 / 2 ^ 100 * |X.hi| ≤ 1e-30 * |X.hi| := by gcongr; norm_num
    rw [hU] at vl; nlinarith [abs_nonneg X.hi]
  have xv : |x| ≤ |X.val| + 37.5 / 2 ^ 106 := by
    have := abs_sub_abs_le_abs_sub x X.val
    rw [abs_sub_comm x] at this
    have : 37.5 / 2 ^ 106 * |x| ≤ 37.5 / 2 ^ 106 * 1 := by gcongr
    linarith
  set M := 1 - 0.4999 * δ with hM
  have small : (37.5 : ℝ) / 2 ^ 106 ≤ 0.0001 * U := by rw [hU]; norm_num
  have pM : |X.val| ≤ M := by rw [hM]; linarith
  have qM : |x| ≤ M := by rw [hM]; linarith
  have M₁ : M < 1 := by rw [hM]; linarith
  have δ₁ : δ ≤ 1 := by rw [hδ]; linarith [abs_nonneg X.hi]
  have m := arcsin_lip_near pM qM M₁
  -- the root at M against the one at x.hi
  have P : (1 - X.hi) * (1 + X.hi) = δ * (2 - δ) := by
    rw [hδ]; have := sq_abs X.hi; nlinarith
  have P₀ : 0 < δ * (2 - δ) := by nlinarith
  have R : 0.70703 * √((1 - X.hi) * (1 + X.hi)) ≤ √((1 - M) * (1 + M)) := by
    rw [show 0.70703 * √((1 - X.hi) * (1 + X.hi)) = √(0.70703 ^ 2 * ((1 - X.hi) * (1 + X.hi))) by
      rw [sqrt_mul (show (0 : ℝ) ≤ 0.70703 ^ 2 by norm_num) ((1 - X.hi) * (1 + X.hi)), sqrt_sq (by norm_num)]]
    refine sqrt_le_sqrt ?_
    rw [P, hM]; nlinarith
  have S₀ : 0 < √((1 - X.hi) * (1 + X.hi)) := by rw [P]; exact sqrt_pos.2 P₀
  set T := √((1 - X.hi) * (1 + X.hi))
  refine m.trans ?_
  rw [abs_sub_comm] at r₃
  rw [abs_sub_comm X.val]
  calc |x - X.val| / √((1 - M) * (1 + M)) ≤ 37.5 / 2 ^ 106 * (1.0000001 * |X.hi|) / (0.70703 * T) := by
        gcongr
        exact r₃.trans (by gcongr)
    _ ≤ 1.05 * (1 / 2 ^ 100 * |X.hi| * (0.9999999 * (1 / T))) := by
        rw [div_le_iff₀ (by positivity)]
        have : |X.hi| * (1 / T) * T = |X.hi| := by field_simp
        nlinarith [abs_nonneg X.hi]
    _ ≤ _ := by gcongr

/-! ## The results -/

noncomputable def ddArcValue (b : Build) (acos : Bool) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  b.ddArc full acos (b.ddRead x rd)
noncomputable def ddArcBound (b : Build) (size : DdAsinSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  b.ddInputBound rd (size.Arc full) (b.ddRead (x : ℝ) rd).hi (b.asinSlope (b.ddRead (x : ℝ) rd).hi)
/-- Where the code's slope is infinite or no number: a high part past ±1, or ±1 with an inexact reading. -/
def ddAsinFar (b : Build) (x : ℚ) (rd : DdReading) : Prop :=
  ¬(|(b.ddRead (x : ℝ) rd).hi| < 1 ∨ (|(b.ddRead (x : ℝ) rd).hi| = 1 ∧ rd.rel = 0))

set_option maxHeartbeats 2000000 in
/-- **asin and acos on the double-double tier**, for x in [−1, 1] that is 0 or past 2^-256 in magnitude. -/
theorem ddArc_result (b : Build) (size : DdAsinSize) (acos : Bool) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|)
    (x₁ : |(x : ℝ)| ≤ 1) {rd : DdReading} (hrd : rd.Fits x) (far : ¬ddAsinFar b x rd) (full : Bool) :
    DdResult (ddArcValue b acos x rd full) (ddArcBound b size x rd full) (arcFn acos x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  obtain ⟨o, nX, r₂, r₃⟩ := ddRead_spec b hrd
  unfold ddAsinFar at far
  rw [not_not] at far
  set X := b.ddRead (x : ℝ) rd with hX
  have h₁ : |X.hi| < 1 ∨ (|X.hi| = 1 ∧ X.lo = 0) := by
    refine far.imp id (fun ⟨h, rel⟩ => ⟨h, ?_⟩)
    have ex : rd = .exact := by cases rd <;> simp_all [DdReading.rel]
    rw [hX, ex]; rfl
  have X₁ : |X.hi| ≤ 1 := by rcases h₁ with h | ⟨h, -⟩ <;> linarith
  have h₂ : X = ⟨0, 0⟩ ∨ 1 / 2 ^ 257 ≤ |X.hi| :=
    (ddRead_range b hrd x₀ (x₁.trans (one_le_pow₀ (by norm_num)))).imp id (fun h => h.1)
  obtain ⟨k₁, k₂⟩ := ddArc_err b full acos o nX h₁ h₂
  obtain ⟨g₁, g₂, g₃⟩ := size.ge full
  obtain ⟨s₀, s₁⟩ := asinSlope_facts b o.hi X₁
  refine dd_result b hrd (f := arcFn acos) k₁ g₂ k₂ g₁ s₀ ?_ (fun h => ?_)
  · have : η ≤ 1 / 2 ^ 130 := η_tiny.trans (pow_le_pow' (by norm_num))
    have : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 130 := by
      rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 130 ≤ 500))
    have : (1 : ℝ) / 2 ^ 130 ≤ 1e-3 * (1 / 2 ^ 110) := by norm_num
    nlinarith
  · -- an exact reading does not move; an inexact one has |x.hi| < 1
    have A₀ : 0 ≤ 0.05 * arcBound full := by linarith
    rcases rd.rel_cases with r0 | r0
    · have : X.val = x := by
        have := (abs_nonneg _).trans h
        rw [r0] at h; simp at h; linarith
      rw [this, sub_self, abs_zero]
      have : 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| * b.asinSlope X.hi := by rw [r0]; simp
      linarith
    have hX₁ : |X.hi| < 1 := by
      rcases far with h' | ⟨-, rel⟩
      · exact h'
      · exfalso; rw [rel] at r0; norm_num at r0
    rw [r0]
    have sl := (asinSlope_near b o.hi hX₁).bounds (by norm_num)
    have mv := arcsin_read_move o nX hX₁ x₁ (by rw [r0] at r₂; exact r₂) r₃ sl.1
    unfold arcFn
    cases acos
    · simp only [Bool.false_eq_true, ite_false]; linarith
    · simp only [ite_true]
      rw [arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin,
        show π / 2 - arcsin X.val - (π / 2 - arcsin x) = -(arcsin X.val - arcsin x) by ring, abs_neg]
      linarith

end Libq
