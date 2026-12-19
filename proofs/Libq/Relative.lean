module

public import Libq.Sqrt

/-!
# Relative errors in the last bits

A computed positive value against the exact one, in units of 2^-53 of it: each operation adds its operands' errors and
rounds once. The kernels that take logarithms or arctangents of short expressions count theirs this way.
-/

@[expose] public section

namespace Libq
open Real

/-- `x` is within `k·U` of `y > 0`, relatively. -/
structure Rel (x y k : ℝ) : Prop where
  pos : 0 < y
  err : |x - y| ≤ k * U * y

namespace Rel
variable {x y z w k j : ℝ}

theorem refl (h : 0 < x) : Rel x x 0 := ⟨h, by simp⟩

theorem nonneg (h : Rel x y k) : 0 ≤ k := by
  have h₁ : 0 ≤ k * U * y := (abs_nonneg _).trans h.err
  have h₂ : 0 < U * y := mul_pos U_pos h.pos
  rw [mul_assoc] at h₁
  exact nonneg_of_mul_nonneg_left h₁ h₂

theorem mono (h : Rel x y k) (hk : k ≤ j) : Rel x y j :=
  ⟨h.pos, h.err.trans (by have := U_pos; have := h.pos; gcongr)⟩

/-- Few units are far below 1. -/
theorem small (h : Rel x y k) (hk : k ≤ 1000) : |x - y| ≤ 1.2e-13 * y :=
  h.err.trans (by have := h.pos; gcongr; have := h.nonneg; rw [U_val]; linarith)

theorem bounds (h : Rel x y k) (hk : k ≤ 1000) : 0.9999999 * y ≤ x ∧ x ≤ 1.0000001 * y := by
  have := abs_le.1 (h.small hk); have := h.pos
  constructor <;> linarith [this, (abs_le.1 (h.small hk)).1, (abs_le.1 (h.small hk)).2]

theorem pos' (h : Rel x y k) (hk : k ≤ 1000) : 0 < x := by have := (h.bounds hk).1; have := h.pos; linarith

theorem add (h : Rel x y k) (h' : Rel z w k) : Rel (x + z) (y + w) k := by
  refine ⟨add_pos h.pos h'.pos, ?_⟩
  calc |x + z - (y + w)| = |(x - y) + (z - w)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith [h.err, h'.err]

/-- A sum with an exact part: the error counts for its share alone. -/
theorem one_add (h : Rel x y k) {c : ℝ} (hc : y ≤ c * (1 + y)) : Rel (1 + x) (1 + y) (c * k) := by
  have := h.pos; have k₀ := h.nonneg; have := U_pos
  refine ⟨by linarith, ?_⟩
  rw [show 1 + x - (1 + y) = x - y by ring]
  calc |x - y| ≤ k * U * y := h.err
    _ ≤ k * U * (c * (1 + y)) := by gcongr
    _ = _ := by ring

theorem mul (h : Rel x y k) (h' : Rel z w j) (hk : k ≤ 1000) (hj : j ≤ 1000) : Rel (x * z) (y * w) (k + j + 0.001) := by
  have y₀ := h.pos; have w₀ := h'.pos; have U₀ := U_pos; have j₀ := h'.nonneg; have k₀ := h.nonneg
  refine ⟨mul_pos y₀ w₀, ?_⟩
  have e : x * z - y * w = (x - y) * w + (z - w) * y + (x - y) * (z - w) := by ring
  have h₁ : |(x - y) * w| ≤ k * U * y * w := by rw [abs_mul, abs_of_pos w₀]; gcongr; exact h.err
  have h₂ : |(z - w) * y| ≤ j * U * w * y := by rw [abs_mul, abs_of_pos y₀]; gcongr; exact h'.err
  have h₃ : |(x - y) * (z - w)| ≤ 1.2e-13 * y * (j * U * w) := by rw [abs_mul]; gcongr; exacts [h.small hk, h'.err]
  have h₄ : 1.2e-13 * y * (j * U * w) ≤ 0.001 * U * (y * w) := by
    calc _ = (1.2e-13 * j) * (U * (y * w)) := by ring
      _ ≤ 0.001 * (U * (y * w)) := by gcongr; linarith
      _ = _ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith

theorem inv (h : Rel x y k) (hk : k ≤ 1000) : Rel x⁻¹ y⁻¹ (k + 0.001) := by
  have y₀ := h.pos; have x₀ := h.pos' hk; have U₀ := U_pos; have k₀ := h.nonneg
  obtain ⟨b₁, -⟩ := h.bounds hk
  refine ⟨inv_pos.2 y₀, ?_⟩
  have e : x⁻¹ - y⁻¹ = -(x - y) / (x * y) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < x * y), div_le_iff₀ (by positivity)]
  have : (k + 0.001) * U * y⁻¹ * (x * y) = (k + 0.001) * U * x := by field_simp
  rw [this]
  calc |x - y| ≤ k * U * y := h.err
    _ ≤ (k + 0.001) * U * (0.9999999 * y) := by
      have : 0 ≤ U * y := by positivity
      have : k * (U * y) ≤ 1000 * (U * y) := by gcongr
      linarith
    _ ≤ _ := by gcongr

theorem div (h : Rel x y k) (h' : Rel z w j) (hk : k ≤ 999) (hj : j ≤ 999) : Rel (x / z) (y / w) (k + j + 0.002) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (h.mul (h'.inv (by linarith)) (by linarith) (by linarith)).mono (by linarith)

theorem sqrt (h : Rel x y k) (hk : k ≤ 1000) : Rel (√x) (√y) (0.5006 * k) := by
  have k₀ := h.nonneg
  refine ⟨sqrt_pos.2 h.pos, ?_⟩
  refine (sqrt_near h.pos h.err ?_).trans (le_of_eq (by ring))
  rw [U_val]; linarith

theorem rnd (b : Build) (h : Rel x y k) (hk : k ≤ 1000) (hy : 2 ^ (-900 : ℤ) ≤ y) : Rel (b.rnd x) y (k + 1.001) := by
  have y₀ := h.pos; have U₀ := U_pos; have k₀ := h.nonneg
  obtain ⟨b₁, b₂⟩ := h.bounds hk
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x| := by
    rw [abs_of_pos (h.pos' hk)]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * 2 ^ (-900 : ℤ) := by
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-901 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = _ := by rw [show (-901 : ℤ) = -1 + -900 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    linarith
  have r := b.rnd_err_normal big
  rw [abs_of_pos (h.pos' hk)] at r
  refine ⟨y₀, ?_⟩
  calc |b.rnd x - y| = |(b.rnd x - x) + (x - y)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ U * (1.0000001 * y) + k * U * y := add_le_add (r.trans (by gcongr)) h.err
    _ ≤ _ := by have : 0 ≤ U * y := by positivity
                linarith

theorem root (b : Build) (h : Rel x y k) (hk : k ≤ 1000) (hy : 2 ^ (-1800 : ℤ) ≤ y) : Rel (b.root x) (√y) (0.5006 * k + 1.001) := by
  have e : ((2 : ℝ) ^ (-900 : ℤ)) ^ 2 = 2 ^ (-1800 : ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [b.root_eq]
  exact (h.sqrt hk).rnd b (by linarith [h.nonneg]) (le_sqrt_of_sq_le (e.le.trans hy))

/-- The logarithm's move. -/
theorem log (h : Rel x y k) (hk : k ≤ 1000) : |Real.log x - Real.log y| ≤ 1.0011 * k * U := by
  have y₀ := h.pos; have x₀ := h.pos' hk
  have e : Real.log x - Real.log y = Real.log (1 + (x - y) / y) := by
    rw [← Real.log_div x₀.ne' y₀.ne']; congr 1; field_simp; ring
  have d : |(x - y) / y| ≤ k * U := by rw [abs_div, abs_of_pos y₀, div_le_iff₀ y₀]; exact h.err
  rw [e]
  refine (abs_log_le (d.trans ?_)).trans (by linarith)
  have := h.nonneg
  rw [U_val]; linarith

end Rel

/-! ## Double-doubles

The same in units of 2^-106. -/

theorem η_le_UU : η ≤ 1e-12 * (U * U) := by
  have h := η_le_200
  rw [UU_val]; norm_num at h ⊢; linarith

theorem UU_le : U * U ≤ 1e-31 := by rw [UU_val]; norm_num

/-- `x` is within `k·U²` of `y > 0`, relatively. -/
structure RelDD (x : DD ℝ) (y k : ℝ) : Prop where
  ok : x.Ok
  pos : 0 < y
  err : |x.val - y| ≤ k * (U * U) * y

/-- A value's high part is as near as its sign is known. -/
theorem DD.hi_bounds {x : DD ℝ} (h : x.Ok) (h₀ : 0 ≤ x.val) : 0.9999999 * x.val ≤ x.hi ∧ x.hi ≤ 1.0000001 * x.val := by
  have l := abs_le.1 h.hi_near
  rw [abs_of_nonneg h₀, U_val] at l
  constructor <;> linarith [l.1, l.2]

theorem DD.val_nonneg {x : DD ℝ} (h : x.Ok) (h₀ : 0 ≤ x.hi) : 0 ≤ x.val := by
  have l := (abs_le.1 h.small).1
  rw [abs_of_nonneg h₀, U_val] at l
  unfold DD.val; linarith

namespace RelDD
variable {x z : DD ℝ} {y w k j : ℝ}

theorem nonneg (h : RelDD x y k) : 0 ≤ k := by
  have h₁ : 0 ≤ k * (U * U) * y := (abs_nonneg _).trans h.err
  have h₂ : 0 < U * U * y := mul_pos (mul_pos U_pos U_pos) h.pos
  rw [mul_assoc] at h₁
  exact nonneg_of_mul_nonneg_left h₁ h₂

theorem exact (o : x.Ok) (h : 0 < x.val) : RelDD x x.val 0 := ⟨o, h, by simp⟩

theorem mono (h : RelDD x y k) (hk : k ≤ j) : RelDD x y j :=
  ⟨h.ok, h.pos, h.err.trans (by have := U_pos; have := h.pos; gcongr)⟩

theorem small (h : RelDD x y k) (hk : k ≤ 1000) : |x.val - y| ≤ 1e-27 * y :=
  h.err.trans (by
    have := h.pos
    gcongr
    calc k * (U * U) ≤ 1000 * 1e-31 := by have := U_pos; gcongr; exact UU_le
      _ ≤ _ := by norm_num)

theorem bounds (h : RelDD x y k) (hk : k ≤ 1000) :
    0.99999999 * y ≤ x.val ∧ x.val ≤ 1.00000001 * y ∧ 0.9999998 * y ≤ x.hi ∧ x.hi ≤ 1.0000002 * y := by
  have l := abs_le.1 (h.small hk); have := h.pos
  have v₁ : 0.99999999 * y ≤ x.val := by linarith [l.1]
  have v₂ : x.val ≤ 1.00000001 * y := by linarith [l.2]
  obtain ⟨h₁, h₂⟩ := DD.hi_bounds h.ok (by linarith)
  exact ⟨v₁, v₂, by linarith, by linarith⟩

/-- 1 more than a value at least 0, whose error counts against the sum. -/
theorem addOne (b : Build) (o : x.Ok) (h₀ : 0 ≤ x.hi) (y₀ : 0 ≤ y) (hk : k ≤ 1000) (e : |x.val - y| ≤ k * (U * U) * (1 + y)) :
    RelDD (b.ddAddOne x 1) (1 + y) (k + 2.02) := by
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have U₀ : 0 < U * U := mul_pos U_pos U_pos
  have s : k * (U * U) * (1 + y) ≤ 1e-27 * (1 + y) := by
    gcongr
    calc k * (U * U) ≤ 1000 * 1e-31 := by gcongr; exact UU_le
      _ ≤ _ := by norm_num
  have v₀ := DD.val_nonneg o h₀
  obtain ⟨-, h₂⟩ := DD.hi_bounds o v₀
  obtain ⟨c₁, c₂⟩ := b.ddAddOne_err o one (by
    rw [abs_one, abs_of_nonneg h₀, abs_of_pos (by linarith)]; linarith [Build.slack_pos])
  rw [abs_one, abs_of_nonneg h₀] at c₂
  have top : x.hi + 1 ≤ 1.001 * (1 + y) := by linarith [(abs_le.1 e).2]
  have t : U * U * (x.hi + 1) ≤ U * U * (1.001 * (1 + y)) := by gcongr
  have p : 0 ≤ U * U * (1 + y) := by positivity
  refine ⟨c₁, by linarith, ?_⟩
  calc |(b.ddAddOne x 1).val - (1 + y)| = |((b.ddAddOne x 1).val - (x.val + 1)) + (x.val - y)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem mul (b : Build) (h : RelDD x y k) (h' : RelDD z w j) (hk : k ≤ 1000) (hj : j ≤ 1000) (big : 1 / 2 ^ 250 ≤ y * w) :
    RelDD (b.ddMul x z) (y * w) (k + j + 8.05) := by
  have y₀ := h.pos; have w₀ := h'.pos; have U₀ : 0 < U * U := mul_pos U_pos U_pos
  have k₀ := h.nonneg; have j₀ := h'.nonneg
  obtain ⟨c₁, c₂⟩ := b.ddMul_err h.ok h'.ok
  obtain ⟨-, -, p₁, p₂⟩ := h.bounds hk
  obtain ⟨-, -, q₁, q₂⟩ := h'.bounds hj
  have yw : 0 < y * w := mul_pos y₀ w₀
  have xp : 0 < x.hi := by linarith
  have zp : 0 < z.hi := by linarith
  have hh : |x.hi| * |z.hi| ≤ 1.00001 * (y * w) := by
    rw [abs_of_pos xp, abs_of_pos zp]
    calc x.hi * z.hi ≤ (1.0000002 * y) * (1.0000002 * w) := by gcongr
      _ = 1.0000002 ^ 2 * (y * w) := by ring
      _ ≤ _ := by gcongr; norm_num
  have ηs : 8 * η ≤ 0.001 * (U * U) * (y * w) := by
    have e₁ : η ≤ 1 / 2 ^ 250 * (1 / 2 ^ 250) := by
      have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
      rw [e, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e₂ : 8 * (1 / 2 ^ 250) ≤ 0.001 * (U * U) := by rw [UU_val]; norm_num
    calc 8 * η ≤ 8 * (1 / 2 ^ 250 * (1 / 2 ^ 250)) := by gcongr
      _ = 8 * (1 / 2 ^ 250) * (1 / 2 ^ 250) := by ring
      _ ≤ _ := by gcongr
  have e : (b.ddMul x z).val - y * w = ((b.ddMul x z).val - x.val * z.val) + (x.val - y) * w + (z.val - w) * y + (x.val - y) * (z.val - w) := by ring
  have h₁ : |(x.val - y) * w| ≤ k * (U * U) * y * w := by rw [abs_mul, abs_of_pos w₀]; gcongr; exact h.err
  have h₂ : |(z.val - w) * y| ≤ j * (U * U) * w * y := by rw [abs_mul, abs_of_pos y₀]; gcongr; exact h'.err
  have h₃ : |(x.val - y) * (z.val - w)| ≤ 1e-27 * y * (j * (U * U) * w) := by rw [abs_mul]; gcongr; exacts [h.small hk, h'.err]
  have h₄ : 1e-27 * y * (j * (U * U) * w) ≤ 0.001 * (U * U) * (y * w) := by
    calc _ = 1e-27 * j * (U * U * (y * w)) := by ring
      _ ≤ 0.001 * (U * U * (y * w)) := by gcongr; linarith
      _ = _ := by ring
  have h₅ : 8.02 * (U * U) * (|x.hi| * |z.hi|) ≤ 8.02 * (U * U) * (1.00001 * (y * w)) := by gcongr
  have p : 0 ≤ U * U * (y * w) := by positivity
  refine ⟨c₁, yw, ?_⟩
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  linarith

theorem sqrt (b : Build) (h : RelDD x y k) (hk : k ≤ 1000) (hy : 1 / 2 ^ 250 ≤ y) : RelDD (b.ddSqrt x) (√y) (0.5006 * k + 5.31) := by
  have y₀ := h.pos; have U₀ : 0 < U * U := mul_pos U_pos U_pos
  obtain ⟨v₁, v₂, p₁, p₂⟩ := h.bounds hk
  obtain ⟨r₁, r₂, r₃, r₄⟩ := ddSqrt_err b h.ok (by
    have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
    have : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 * 2 ^ (-250 : ℤ) := by
      calc (2 : ℝ) ^ (-600 : ℤ) ≤ 2 ^ (-251 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = _ := by rw [show (-251 : ℤ) = -1 + -250 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [← e] at this; linarith)
  have near := sqrt_near y₀ h.err (by
    calc k * (U * U) ≤ 1000 * 1e-31 := by gcongr; exact UU_le
      _ ≤ _ := by norm_num)
  have S₀ := sqrt_pos.2 y₀
  have k₀ := h.nonneg
  set r := b.ddSqrt x
  have kU : 0.5006 * (k * (U * U)) * √y ≤ 1e-20 * √y := by
    gcongr
    calc 0.5006 * (k * (U * U)) ≤ 0.5006 * (1000 * 1e-31) := by gcongr; exact UU_le
      _ ≤ _ := by norm_num
  have rh : r.hi ≤ 1.001 * √y := by
    have UU := UU_le
    have a₁ := (abs_le.1 r₃).2
    have a₂ := (abs_le.1 near).2
    have a₃ : 5.3 * (U * U) * r.hi ≤ 1e-20 * r.hi := by gcongr; linarith
    obtain ⟨b₁, b₂⟩ := DD.hi_bounds r₁ (DD.val_nonneg r₁ r₂.le)
    linarith
  have t : U * U * r.hi ≤ U * U * (1.001 * √y) := by gcongr
  have p : 0 ≤ U * U * √y := by positivity
  refine ⟨r₁, S₀, ?_⟩
  calc |r.val - √y| = |(r.val - √x.val) + (√x.val - √y)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- `add_positive`, whose operands' errors count against the sum. -/
theorem addPos (b : Build) (ox : x.Ok) (oz : z.Ok) (x₀ : 0 ≤ x.hi) (z₀ : 0 ≤ z.hi) (s₀ : 0 < y + w) (hk : k ≤ 1000)
    (e : |x.val - y| + |z.val - w| ≤ k * (U * U) * (y + w)) : RelDD (b.ddAddPos x z) (y + w) (k + 3.02) := by
  have U₀ : 0 < U * U := mul_pos U_pos U_pos
  obtain ⟨c₁, c₂⟩ := b.ddAddPos_err ox oz x₀ z₀
  obtain ⟨-, h₁⟩ := DD.hi_bounds ox (DD.val_nonneg ox x₀)
  obtain ⟨-, h₂⟩ := DD.hi_bounds oz (DD.val_nonneg oz z₀)
  have s : k * (U * U) * (y + w) ≤ 1e-27 * (y + w) := by
    gcongr
    calc k * (U * U) ≤ 1000 * 1e-31 := by gcongr; exact UU_le
      _ ≤ _ := by norm_num
  have top : x.hi + z.hi ≤ 1.0001 * (y + w) := by
    have := le_abs_self (x.val - y); have := le_abs_self (z.val - w)
    linarith
  have t : U * U * (x.hi + z.hi) ≤ U * U * (1.0001 * (y + w)) := by gcongr
  have p : 0 ≤ U * U * (y + w) := by positivity
  refine ⟨c₁, s₀, ?_⟩
  calc |(b.ddAddPos x z).val - (y + w)| = |((b.ddAddPos x z).val - (x.val + z.val)) + ((x.val - y) + (z.val - w))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ _ := by linarith

theorem log (h : RelDD x y k) (hk : k ≤ 1000) : |Real.log x.val - Real.log y| ≤ 1.0011 * k * (U * U) := by
  have y₀ := h.pos; have x₀ : 0 < x.val := by linarith [(h.bounds hk).1]
  have e : Real.log x.val - Real.log y = Real.log (1 + (x.val - y) / y) := by
    rw [← Real.log_div x₀.ne' y₀.ne']; congr 1; field_simp; ring
  have d : |(x.val - y) / y| ≤ k * (U * U) := by rw [abs_div, abs_of_pos y₀, div_le_iff₀ y₀]; exact h.err
  rw [e]
  refine (abs_log_le (d.trans ?_)).trans (by linarith)
  calc k * (U * U) ≤ 1000 * 1e-31 := by have := U_pos; gcongr; exact UU_le
    _ ≤ _ := by norm_num

end RelDD

end Libq
