module

public import Libq.DD

/-!
# Double-double steps with numbers for their errors

`x.Near v e` says that the double-double `x` is within `e` of the real `v`. One lemma for each operation of the kernels
(include/q/math/detail/dd.hpp) carries it on, and leaves a goal about numbers alone, which `norm_num` closes.
-/

@[expose] public section

namespace Libq

theorem UU_val : U * U = 1 / 2 ^ 106 := by rw [U_val]; norm_num

theorem η_le_200 : 1000 * η ≤ 1 / 2 ^ 200 := by
  calc 1000 * η ≤ 2 ^ (10 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
    _ = 2 ^ (-1065 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    _ ≤ 2 ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = _ := by rw [zpow_neg, one_div]; norm_cast

structure DD.Near (x : DD ℝ) (v e : ℝ) : Prop where
  ok : x.Ok
  err : |x.val - v| ≤ e

namespace DD.Near
variable {x y : DD ℝ} {v w e f : ℝ}

theorem le (h : x.Near v e) (h' : e ≤ f) : x.Near v f := ⟨h.ok, h.err.trans h'⟩

theorem nonneg (h : x.Near v e) : 0 ≤ e := (abs_nonneg _).trans h.err

theorem val_le (h : x.Near v e) {V : ℝ} (hv : |v| ≤ V) : |x.val| ≤ V + e := by
  have := abs_sub_abs_le_abs_sub x.val v
  linarith [h.err]

theorem hi_le (h : x.Near v e) {V : ℝ} (hv : |v| ≤ V) : |x.hi| ≤ 1.000001 * (V + e) := by
  have h₁ := h.ok.hi_le
  have h₂ := h.val_le hv
  have := abs_nonneg x.val
  rw [U_val] at *; linarith

/-- The high part alone, as a double near the value. -/
theorem hi_near (h : x.Near v e) {V : ℝ} (hv : |v| ≤ V) : |x.hi - v| ≤ e + 1.002 / 2 ^ 53 * (V + e) := by
  have h₁ := h.ok.hi_near
  have h₂ := h.val_le hv
  have h₃ := h.err
  have h₄ : |x.hi - v| ≤ |x.hi - x.val| + |x.val - v| := by
    calc _ = |(x.hi - x.val) + (x.val - v)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have := abs_nonneg x.val
  rw [U_val] at *; linarith

theorem le_hi (h : x.Near v e) {L : ℝ} (hv : L ≤ |v|) : 0.999999 * (L - e) ≤ |x.hi| := by
  have h₁ := h.ok.val_le
  have h₂ : |v| ≤ |x.val| + |x.val - v| := by
    calc |v| = |x.val - (x.val - v)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have h₃ := h.err
  have := abs_nonneg x.hi
  rw [U_val] at *; linarith

theorem neg (h : x.Near v e) : (Machine.ddNeg x).Near (-v) e :=
  ⟨h.ok.neg, by
    rw [show (Machine.ddNeg x).val - -v = -(x.val - v) by unfold DD.val Machine.ddNeg; ring, abs_neg]; exact h.err⟩

theorem of_double {t : ℝ} (ht : IsDouble t) : (DD.of t).Near t 0 :=
  ⟨.of ht, by simp [DD.val, DD.of]⟩

variable (b : Build)

theorem mul (hx : x.Near v e) (hy : y.Near w f) {V W E : ℝ} (hv : |v| ≤ V) (hw : |w| ≤ W)
    (h : e * W + V * f + e * f + 8.03 / 2 ^ 106 * ((V + e) * (W + f)) + 1 / 2 ^ 200 ≤ E) :
    (b.ddMul x y).Near (v * w) E := by
  obtain ⟨h₁, h₂⟩ := b.ddMul_err hx.ok hy.ok
  refine ⟨h₁, ?_⟩
  have e₀ := hx.nonneg
  have f₀ := hy.nonneg
  have V₀ := (abs_nonneg v).trans hv
  have W₀ := (abs_nonneg w).trans hw
  have hη := η_le_200
  have hη₀ := η_pos
  have size : |x.hi| * |y.hi| ≤ 1.00001 * ((V + e) * (W + f)) := by
    calc _ ≤ (1.000001 * (V + e)) * (1.000001 * (W + f)) := by gcongr; exacts [hx.hi_le hv, hy.hi_le hw]
      _ = 1.000002000001 * ((V + e) * (W + f)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have move : |x.val * y.val - v * w| ≤ e * W + V * f + e * f := by
    calc _ = |(x.val - v) * w + v * (y.val - w) + (x.val - v) * (y.val - w)| := by congr 1; ring
      _ ≤ |(x.val - v) * w| + |v * (y.val - w)| + |(x.val - v) * (y.val - w)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_mul]; gcongr; exacts [hx.err, hy.err, hx.err, hy.err]
  rw [UU_val] at h₂
  calc _ = |((b.ddMul x y).val - x.val * y.val) + (x.val * y.val - v * w)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      have : 0 ≤ (V + e) * (W + f) := by positivity
      generalize (V + e) * (W + f) = P at *
      generalize |x.hi| * |y.hi| = Q at *
      linarith

theorem mulOne {t : ℝ} (hx : x.Near v e) (ht : IsDouble t) {V T E : ℝ} (hv : |v| ≤ V) (hT : |t| ≤ T)
    (h : e * T + 3.02 / 2 ^ 106 * ((V + e) * T) + 1 / 2 ^ 200 ≤ E) : (b.ddMulOne x t).Near (v * t) E := by
  obtain ⟨h₁, h₂⟩ := b.ddMulOne_err hx.ok ht
  refine ⟨h₁, ?_⟩
  have e₀ := hx.nonneg
  have V₀ := (abs_nonneg v).trans hv
  have T₀ := (abs_nonneg t).trans hT
  have hη := η_le_200
  have hη₀ := η_pos
  have size : |x.hi| * |t| ≤ 1.00001 * ((V + e) * T) := by
    calc _ ≤ (1.000001 * (V + e)) * T := by gcongr; exact hx.hi_le hv
      _ = 1.000001 * ((V + e) * T) := by ring
      _ ≤ _ := by gcongr; norm_num
  have move : |x.val * t - v * t| ≤ e * T := by
    rw [← sub_mul, abs_mul]; gcongr; exact hx.err
  rw [UU_val] at h₂
  calc _ = |((b.ddMulOne x t).val - x.val * t) + (x.val * t - v * t)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      have : 0 ≤ (V + e) * T := by positivity
      generalize (V + e) * T = P at *
      generalize |x.hi| * |t| = Q at *
      linarith

theorem sqr (hx : x.Near v e) {V E : ℝ} (hv : |v| ≤ V)
    (h : 2 * (e * V) + e * e + 6.03 / 2 ^ 106 * ((V + e) * (V + e)) + 1 / 2 ^ 200 ≤ E) :
    (b.ddSqr x).Near (v ^ 2) E := by
  obtain ⟨h₁, h₂⟩ := b.ddSqr_err hx.ok
  refine ⟨h₁, ?_⟩
  have e₀ := hx.nonneg
  have V₀ := (abs_nonneg v).trans hv
  have hη := η_le_200
  have hη₀ := η_pos
  have size : |x.hi| * |x.hi| ≤ 1.00001 * ((V + e) * (V + e)) := by
    calc _ ≤ (1.000001 * (V + e)) * (1.000001 * (V + e)) := by gcongr <;> exact hx.hi_le hv
      _ = 1.000002000001 * ((V + e) * (V + e)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have move : |x.val * x.val - v ^ 2| ≤ 2 * (e * V) + e * e := by
    calc _ = |2 * ((x.val - v) * v) + (x.val - v) * (x.val - v)| := by congr 1; ring
      _ ≤ |2 * ((x.val - v) * v)| + |(x.val - v) * (x.val - v)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_mul, abs_two]; gcongr <;> exact hx.err
  rw [UU_val] at h₂
  calc _ = |((b.ddSqr x).val - x.val * x.val) + (x.val * x.val - v ^ 2)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      have : 0 ≤ (V + e) * (V + e) := by positivity
      generalize (V + e) * (V + e) = P at *
      generalize |x.hi| * |x.hi| = Q at *
      linarith

/-- A second operand below half of the first. -/
theorem lead {x y : ℝ} {L e W : ℝ} (hL : 0.999999 * (L - e) ≤ |x|) (hW : |y| ≤ 1.000001 * W) (h : 2 * W + 2 * e ≤ L)
    (he : 0 ≤ e) : Leads x y ∧ |x| + |y| ≤ 1000 * |x + y| + Build.slack := by
  have s := Build.slack_pos
  have W₀ := abs_nonneg y
  have a : |x| ≤ |x + y| + |y| := by
    calc |x| = |(x + y) - y| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  exact ⟨.inl (by linarith), by linarith⟩

/-- `add_dominant`: the first value at least `L`, twice the second. -/
theorem addBig (hx : x.Near v e) (hy : y.Near w f) {L V W E : ℝ} (hL : L ≤ |v|) (hv : |v| ≤ V) (hw : |w| ≤ W)
    (h₀ : 2 * (W + f) + 2 * e ≤ L) (h : e + f + 3.02 / 2 ^ 106 * (V + e + W + f) ≤ E) :
    (b.ddAddBig x y).Near (v + w) E := by
  have e₀ := hx.nonneg
  have f₀ := hy.nonneg
  have W₀ := (abs_nonneg w).trans hw
  obtain ⟨l₁, l₂⟩ := lead (hx.le_hi hL) (hy.hi_le hw) h₀ e₀
  obtain ⟨h₁, h₂⟩ := b.ddAddBig_err hx.ok hy.ok l₁ l₂
  refine ⟨h₁, ?_⟩
  have s₁ := hx.hi_le hv
  have s₂ := hy.hi_le hw
  have V₀ := (abs_nonneg v).trans hv
  rw [UU_val] at h₂
  calc _ = |((b.ddAddBig x y).val - (x.val + y.val)) + (x.val - v) + (y.val - w)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith [hx.err, hy.err]

/-- `add_dominant(dd, double)`, the double within `f` of `w`. -/
theorem addBigOne {t : ℝ} (hx : x.Near v e) (ht : IsDouble t) (hy : |t - w| ≤ f) {L V W E : ℝ} (hL : L ≤ |v|)
    (hv : |v| ≤ V) (hw : |w| ≤ W) (h₀ : 2 * (W + f) + 2 * e ≤ L) (h : e + f + 2.02 / 2 ^ 106 * (V + e + W + f) ≤ E) :
    (b.ddAddBigOne x t).Near (v + w) E := by
  have e₀ := hx.nonneg
  have f₀ := (abs_nonneg _).trans hy
  have W₀ := (abs_nonneg w).trans hw
  have t₁ : |t| ≤ W + f := by linarith [abs_sub_abs_le_abs_sub t w]
  obtain ⟨l₁, l₂⟩ := lead (y := t) (hx.le_hi hL) (by linarith) h₀ e₀
  obtain ⟨h₁, h₂⟩ := b.ddAddBigOne_err hx.ok ht l₁ l₂
  refine ⟨h₁, ?_⟩
  have s₁ := hx.hi_le hv
  have V₀ := (abs_nonneg v).trans hv
  rw [UU_val] at h₂
  calc _ = |((b.ddAddBigOne x t).val - (x.val + t)) + (x.val - v) + (t - w)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith [hx.err]

end DD.Near
end Libq
