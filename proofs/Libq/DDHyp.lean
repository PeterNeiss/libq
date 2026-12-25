module

public import Libq.Exp2
public import Libq.HypCore

/-!
# sinh, cosh and tanh of the double-double tier

`kernels::sinh`, `cosh` and `tanh` (include/q/math/detail/dd.hpp), from a set's exp and its reciprocal. Near x = ±700 one
of the two is so small that its low part falls below the normal range, and with it the other's error grows: the bounds
hold for |x| ≤ 278, and past 277 the values lie past every output that the tier takes, so it decides nothing there.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def ddExpK (full : Bool) (x : DD α) : DD α := if full then b.fullExp x else b.leanExp x

/-- `kernels::cosh` and `sinh` from a set's exp. -/
def ddHyp (exp : DD α → DD α) (cosine : Bool) (x : DD α) : DD α :=
  let e := exp x
  let i := b.ddDiv ⟨1, 0⟩ e
  b.ddScale (b.ddAdd e (if cosine then i else ddNeg i)) (-1)

/-- `kernels::tanh`. -/
def ddTanh (exp : DD α → DD α) (x : DD α) : DD α :=
  let e := exp (b.ddScale x 1)
  b.ddDiv (b.ddAddOne e (-1)) (b.ddAddOne e 1)

/-- The bounds: `C` is the double 36·U², and `K` 1 + 2^-40. -/
def ddHypBound (cosine : Bool) (Rel Red C K x v : α) : α :=
  b.rnd (b.prod 37 (b.rnd (b.rnd (b.ddExpRel Rel Red x + C) * K)) (if cosine then v else b.rnd (|v| + 1)) + 1 / 2 ^ 500)
def ddTanhBound (Rel Red C K x : α) : α := b.rnd (b.rnd (b.prod 38 (b.ddExpRel Rel Red (2 * x)) (1 / 2) + C) * K)

end Machine

/-! ## e^x and its reciprocal -/

/-- `e` is e^x = E within `κ` relatively. -/
structure ExpNear (e : DD ℝ) (E κ : ℝ) : Prop where
  ok : e.Ok
  pos : 0 < e.hi
  close : |e.val - E| ≤ κ * E
  tight : e.Tight

theorem ExpNear.hi_le {e : DD ℝ} {E κ : ℝ} (h : ExpNear e E κ) (hκ : κ ≤ 1e-5) (E₀ : 0 < E) :
    e.hi ≤ 1.00002 * E ∧ 0.99998 * E ≤ e.hi ∧ e.val ≤ 1.00001 * E ∧ 0.99999 * E ≤ e.val := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h.close
  have : κ * E ≤ 1e-5 * E := by gcongr
  have v : 0 < e.val := by linarith
  have a₁ := h.ok.hi_le
  have a₂ := h.ok.val_le
  rw [abs_of_pos v, abs_of_pos h.pos, U_val] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Both sets' exp, where the subnormal range is at most `ω` of the result. -/
theorem ddExpK_near (b : Build) (size : DdExpSize) (full : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701) {ω : ℝ}
    (hω : η ≤ ω * exp x.val) (ω₁ : ω ≤ 1e-9) :
    ExpNear (b.ddExpK full x) (exp x.val) (1.0102 * (size.Rel full + size.Red full * max 1 |x.hi|) + 1.01 * ω)
      ∧ size.Rel full + size.Red full * max 1 |x.hi| ≤ 2e-6 ∧ 19.4 / 2 ^ 106 ≤ size.Rel full + size.Red full * max 1 |x.hi| := by
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := ddExpKernel_err b size full hx hx'
  obtain ⟨t₁, t₂⟩ := size.top full
  have M₂ : max 1 |x.hi| ≤ 701 := max_le (by norm_num) hx'
  have M₁ : 1 ≤ max 1 |x.hi| := le_max_left _ _
  set K := size.Rel full + size.Red full * max 1 |x.hi| with hK
  have K₁ : K ≤ 2e-6 := by
    have : size.Red full * max 1 |x.hi| ≤ 1 / 10 ^ 9 * 701 := mul_le_mul t₂ M₂ (by linarith) (by norm_num)
    rw [hK]; norm_num at *; linarith
  have K₀ : 0 ≤ K := le_trans (by positivity) k₄
  change (b.ddExpK full x).Ok at k₁
  change _ ≤ (b.ddExpK full x).hi at k₂
  change |(b.ddExpK full x).val - _| ≤ _ * (b.ddExpK full x).hi + η at k₃
  change (b.ddExpK full x).Tight at k₇
  set e := b.ddExpK full x
  have E₀ := exp_pos x.val
  set E := exp x.val
  have p : 0 < e.hi := lt_of_lt_of_le (by positivity) k₂
  have a := k₁.hi_le
  rw [abs_of_pos p, U_val] at a
  have ωE : ω * E ≤ 1e-9 * E := by gcongr
  have η₀ := η_pos
  have Ke : 1.0101 * K * e.hi ≤ 1.0101 * 2e-6 * e.hi := by gcongr
  have v := abs_sub_abs_le_abs_sub e.val E
  rw [abs_of_pos E₀] at v
  have top : e.hi ≤ 1.00001 * E := by linarith
  refine ⟨⟨k₁, p, k₃.trans ?_, k₇⟩, K₁, k₄⟩
  have : K * e.hi ≤ K * (1.00001 * E) := by gcongr
  have : 0 ≤ K * E := by positivity
  linarith

/-- `div(1, e)`. -/
theorem ddRecip_err (b : Build) {e : DD ℝ} {E κ : ℝ} (h : ExpNear e E κ) (κ₁ : κ ≤ 1e-5) (E₀ : 0 < E)
    (E₂ : E ≤ 2 ^ (1013 : ℤ)) : (b.ddDiv ⟨1, 0⟩ e).Ok ∧ 0 < (b.ddDiv ⟨1, 0⟩ e).hi
      ∧ |(b.ddDiv ⟨1, 0⟩ e).val * e.val - 1| ≤ 21.3 / 2 ^ 106 + 1.002 * (η * E)
      ∧ |(b.ddDiv ⟨1, 0⟩ e).val - E⁻¹| ≤ (1.0001 * κ + 21.32 / 2 ^ 106 + 1.003 * (η * E)) * E⁻¹
      ∧ η * E ≤ 1 / 2 ^ 62 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.hi_le κ₁ E₀
  have one : (⟨1, 0⟩ : DD ℝ).Ok := DD.Ok.of (by simpa using isDouble_int (n := 1) (by norm_num))
  have η₀ := η_pos
  have two : (2 : ℝ) * 2 ^ (1013 : ℤ) = 2 ^ (1014 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
  have ea : |e.hi| = e.hi := abs_of_pos h.pos
  have e₁ : e.hi ≤ 2 ^ (1014 : ℤ) := by
    rw [← two]; exact (by linarith only [h₁, E₀] : e.hi ≤ 2 * E).trans (by gcongr)
  obtain ⟨i₁, i₂⟩ := b.ddDiv_wide one h.ok (by rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    h.pos.ne' (by
      rw [abs_one, ea]
      calc _ ≤ (2 : ℝ) ^ (-1020 : ℤ) * 2 ^ (1014 : ℤ) := by gcongr
        _ ≤ 1 := by rw [← zpow_add₀ (by norm_num)]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (by rw [ea]; exact e₁.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  set i := b.ddDiv ⟨1, 0⟩ e
  have small : η * E ≤ 1 / 2 ^ 62 := by
    calc _ ≤ η * 2 ^ (1013 : ℤ) := by gcongr
      _ = 1 / 2 ^ 62 := by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num
  have ηE : 0 ≤ η * E := by positivity
  have ηe : η * e.hi ≤ 1.00002 * (η * E) := by
    calc _ ≤ η * (1.00002 * E) := by gcongr
      _ = _ := by ring
  have i₃ : |i.val * e.val - 1| ≤ 21.3 / 2 ^ 106 + 1.002 * (η * E) := by
    have : (⟨1, 0⟩ : DD ℝ).val = 1 := by simp [DD.val]
    rw [this, UU_val, ea, abs_one] at i₂
    linarith
  have v₀ : 0 < e.val := by linarith
  have κ₀ : 0 ≤ κ := by
    have := (abs_nonneg _).trans h.close
    exact nonneg_of_mul_nonneg_left this E₀
  have I₀ : 0 < E⁻¹ := by positivity
  set δ := 21.3 / 2 ^ 106 + 1.002 * (η * E) with hδ
  have δ₀ : 0 ≤ δ := by positivity
  have δ₁ : δ ≤ 1e-9 := by rw [hδ]; norm_num at small ⊢; linarith
  have i₄ : |i.val - E⁻¹| ≤ 1.00002 * (κ + δ) * E⁻¹ := by
    have e' : i.val - E⁻¹ = ((i.val * e.val - 1) * E - (e.val - E)) / e.val * E⁻¹ := by field_simp; ring
    rw [e', abs_mul, abs_of_pos I₀, abs_div, abs_of_pos v₀]
    refine mul_le_mul_of_nonneg_right ?_ I₀.le
    rw [div_le_iff₀ v₀]
    have c := h.close
    calc _ ≤ |(i.val * e.val - 1) * E| + |e.val - E| := abs_sub _ _
      _ ≤ δ * E + κ * E := by rw [abs_mul, abs_of_pos E₀]; gcongr
      _ = (κ + δ) * E := by ring
      _ ≤ (κ + δ) * (1.00002 * e.val) := by gcongr; linarith
      _ = _ := by ring
  have pos : 0 < i.hi := by
    have h₅ := (abs_le.1 i₄).1
    have : 1.00002 * (κ + δ) * E⁻¹ ≤ 0.001 * E⁻¹ := by gcongr; linarith
    have iv : 0 < i.val := by linarith
    have h₆ := i₁.hi_near
    rw [abs_of_pos iv, U_val] at h₆
    linarith [(abs_le.1 h₆).1]
  refine ⟨i₁, pos, i₃, i₄.trans ?_, small⟩
  gcongr
  rw [hδ]; linarith

/-! ## The sum -/

/-- E + 1/E, or E − 1/E. -/
noncomputable def hypSum (cosine : Bool) (E : ℝ) : ℝ := if cosine then E + E⁻¹ else E - E⁻¹

theorem two_le_sum {E : ℝ} (E₀ : 0 < E) : 2 ≤ E + E⁻¹ := by
  have : E + E⁻¹ - 2 = (E - 1) ^ 2 * E⁻¹ := by field_simp; ring
  have : 0 ≤ (E - 1) ^ 2 * E⁻¹ := by positivity
  linarith

theorem ddHypSum_form (b : Build) (cosine : Bool) {e : DD ℝ} {E κ : ℝ} (h : ExpNear e E κ) (κ₁ : κ ≤ 1e-5) (E₀ : 0 < E)
    (E₂ : E ≤ 2 ^ (1013 : ℤ)) :
    let i := b.ddDiv ⟨1, 0⟩ e
    ∃ X Y, IsDouble X ∧ IsDouble Y ∧ Leads X Y ∧ b.ddAdd e (if cosine then i else Machine.ddNeg i) = b.fastTwoSum X Y
      ∧ |X + Y - hypSum cosine E| ≤ (1.0001 * κ + 24.4 / 2 ^ 106 + 1.003 * (η * E)) * (E + E⁻¹)
      ∧ |X + Y - (if cosine then e.val + i.val else e.val - i.val)| ≤ 3.02 / 2 ^ 106 * (e.hi + i.hi) := by
  intro i
  obtain ⟨i₁, i₂, i₃, i₄, small⟩ := ddRecip_err b h κ₁ E₀ E₂
  change i.Ok at i₁
  change 0 < i.hi at i₂
  change |i.val * _ - 1| ≤ _ at i₃
  change |i.val - _| ≤ _ at i₄
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.hi_le κ₁ E₀
  have I₀ : 0 < E⁻¹ := by positivity
  have hU := U_val
  have κ₀ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.close) E₀
  have sum₂ := two_le_sum E₀
  have ηE : 0 ≤ η * E := by have := η_pos; positivity
  have c₀ : 1.0001 * κ + 21.32 / 2 ^ 106 + 1.003 * (η * E) ≤ 1.1e-5 := by norm_num at small ⊢; linarith
  have iv₂ : i.val ≤ 1.000011 * E⁻¹ ∧ 0.999989 * E⁻¹ ≤ i.val := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 i₄
    have : (1.0001 * κ + 21.32 / 2 ^ 106 + 1.003 * (η * E)) * E⁻¹ ≤ 1.1e-5 * E⁻¹ := by gcongr
    constructor <;> linarith
  have iv₀ : 0 < i.val := by linarith [iv₂.2]
  have ih : i.hi ≤ 1.00002 * E⁻¹ ∧ 0.99998 * E⁻¹ ≤ i.hi := by
    have a₁ := i₁.hi_le; have a₂ := i₁.val_le
    rw [abs_of_pos i₂, abs_of_pos iv₀, hU] at *
    constructor <;> linarith [iv₂.1, iv₂.2]
  -- the operands against E and 1/E
  have near : ∀ t s : ℝ, |t| = 1 → |s - (e.val + t * i.val)| ≤ 3.02 / 2 ^ 106 * (e.hi + i.hi) →
      |s - (E + t * E⁻¹)| ≤ (1.0001 * κ + 24.4 / 2 ^ 106 + 1.003 * (η * E)) * (E + E⁻¹) := fun t s ht hs => by
    have a₁ : |t * (i.val - E⁻¹)| ≤ (1.0001 * κ + 21.32 / 2 ^ 106 + 1.003 * (η * E)) * E⁻¹ := by rw [abs_mul, ht, one_mul]; exact i₄
    have a₂ := h.close
    have κE : 0 ≤ κ * E := by positivity
    have κI : 0 ≤ κ * E⁻¹ := by positivity
    have ηEE : 0 ≤ η * E * E := by positivity
    calc _ = |(s - (e.val + t * i.val)) + (e.val - E) + t * (i.val - E⁻¹)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith [ih.1]
  have pack : ∀ t : ℝ, |t| = 1 → (∃ X Y, IsDouble X ∧ IsDouble Y ∧ Leads X Y ∧ b.ddAdd e (if cosine then i else Machine.ddNeg i) = b.fastTwoSum X Y
      ∧ |X + Y - (e.val + t * i.val)| ≤ 3.02 / 2 ^ 106 * (e.hi + i.hi)) → hypSum cosine E = E + t * E⁻¹ →
      (if cosine then e.val + i.val else e.val - i.val) = e.val + t * i.val →
      ∃ X Y, IsDouble X ∧ IsDouble Y ∧ Leads X Y ∧ b.ddAdd e (if cosine then i else Machine.ddNeg i) = b.fastTwoSum X Y
      ∧ |X + Y - hypSum cosine E| ≤ (1.0001 * κ + 24.4 / 2 ^ 106 + 1.003 * (η * E)) * (E + E⁻¹)
      ∧ |X + Y - (if cosine then e.val + i.val else e.val - i.val)| ≤ 3.02 / 2 ^ 106 * (e.hi + i.hi) :=
    fun t ht ⟨X, Y, x₁, x₂, x₃, x₄, x₅⟩ p₁ p₂ => ⟨X, Y, x₁, x₂, x₃, x₄, by rw [p₁]; exact near t _ ht x₅, by rw [p₂]; exact x₅⟩
  have widen : 3.01 * (U * U) * (e.hi + i.hi) ≤ 3.02 / 2 ^ 106 * (e.hi + i.hi) := by
    rw [UU_val]; have := h.pos; gcongr; norm_num
  have slack₀ := Build.slack_pos
  cases cosine
  · refine pack (-1) (by norm_num) ?_ (by simp [hypSum]; ring) (by simp; ring)
    simp only [Bool.false_eq_true, ite_false]
    have nv : (Machine.ddNeg i).val = -i.val := by unfold DD.val Machine.ddNeg; ring
    have nh : (Machine.ddNeg i).hi = -i.hi := rfl
    by_cases hc : |e.hi| + |(Machine.ddNeg i).hi| ≤ 1000 * |e.hi + (Machine.ddNeg i).hi| + Build.slack
    · obtain ⟨X, Y, x₁, x₂, x₃, x₄, x₅⟩ := b.ddAdd_form h.ok i₁.neg hc
      refine ⟨X, Y, x₁, x₂, x₃, x₄, ?_⟩
      rw [nv, nh, abs_neg, abs_of_pos h.pos, abs_of_pos i₂] at x₅
      rw [neg_one_mul]; exact x₅.trans widen
    · -- both are 1 but for a thousandth
      rw [nh, abs_neg, abs_of_pos h.pos, abs_of_pos i₂] at hc
      push Not at hc
      obtain ⟨d₁, d₂⟩ := abs_le.1 (by linarith : |e.hi + -i.hi| ≤ (e.hi + i.hi) / 1000)
      have prod : 0.9999 ≤ e.hi * i.hi ∧ e.hi * i.hi ≤ 1.0001 := by
        have EI : E * E⁻¹ = 1 := mul_inv_cancel₀ E₀.ne'
        constructor
        · calc (0.9999 : ℝ) ≤ 0.99998 * 0.99998 * (E * E⁻¹) := by rw [EI]; norm_num
            _ = (0.99998 * E) * (0.99998 * E⁻¹) := by ring
            _ ≤ _ := by have := h.pos; gcongr; exact ih.2
        · calc _ ≤ (1.00002 * E) * (1.00002 * E⁻¹) := by gcongr; exact ih.1
            _ = 1.00002 * 1.00002 * (E * E⁻¹) := by ring
            _ ≤ _ := by rw [EI]; norm_num
      have pe := h.pos
      have e₁ : 0.9 ≤ e.hi := by by_contra hh; push Not at hh; nlinarith [prod.1]
      have e₂ : e.hi ≤ 1.1 := by by_contra hh; push Not at hh; nlinarith [prod.2]
      have i₅ : 0.8 ≤ i.hi := by linarith
      have i₆ : i.hi ≤ 1.2 := by linarith
      have sm : |e.hi + -i.hi| ≤ 0.8 := by rw [abs_le]; constructor <;> linarith
      obtain ⟨X, Y, x₁, x₂, x₃, x₄, x₅⟩ := b.ddAdd_cancel h.ok i₁.neg (by rw [abs_of_pos pe]; linarith) (by rw [abs_of_pos pe]; linarith)
        (by rw [nh, abs_neg, abs_of_pos i₂]; linarith) (by rw [nh, abs_neg, abs_of_pos i₂]; linarith)
        (by rw [nh, abs_of_pos pe]; linarith) (by rw [nh, abs_neg, abs_of_pos i₂]; linarith)
      refine ⟨X, Y, x₁, x₂, x₃, x₄, ?_⟩
      rw [nv, nh] at x₅
      rw [neg_one_mul]
      refine x₅.trans ?_
      have : 1.01 * (U * U) * |e.hi + -i.hi| ≤ 1.01 * (U * U) * 0.8 := by rw [UU_val]; gcongr
      rw [hU] at this ⊢; norm_num at *; linarith
  · refine pack 1 abs_one ?_ (by simp [hypSum]) (by simp)
    simp only [ite_true]
    obtain ⟨X, Y, x₁, x₂, x₃, x₄, x₅⟩ := b.ddAdd_form h.ok i₁ (by
      have := h.pos
      rw [abs_of_pos h.pos, abs_of_pos i₂, abs_of_pos (by linarith : 0 < e.hi + i.hi)]; linarith)
    refine ⟨X, Y, x₁, x₂, x₃, x₄, ?_⟩
    rw [abs_of_pos h.pos, abs_of_pos i₂] at x₅
    rw [one_mul]; exact x₅.trans widen

/-! ## Halved -/

/-- 1 with a tiny low part, or away from 1. -/
theorem near_one {x : DD ℝ} (hx : x.Ok) (ht : x.Tight) (x₀ : 0 < x.hi) (h : ¬(x.hi = 1 ∧ |x.lo| ≤ 1 / 2 ^ 55)) :
    1 / 2 ^ 55 ≤ |x.val - 1| := by
  have xa : |x.hi| = x.hi := abs_of_pos x₀
  have e : x.val - 1 = (x.hi - 1) + x.lo := by unfold DD.val; ring
  rw [e]
  rcases lt_trichotomy x.hi 1 with h₁ | h₁ | h₁
  · have l := ht 0 (by rw [xa]; simpa using h₁)
    have l₁ : |x.lo| ≤ 1 / 2 ^ 54 := l.trans (by norm_num)
    obtain ⟨l₂, l₃⟩ := abs_le.1 l₁
    rcases le_or_gt (1 / 2) x.hi with h₂ | h₂
    · obtain ⟨n, hn⟩ : Mult (-53) x.hi := hx.hi.multiple_of (by rw [xa]; norm_num; linarith)
      have p : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      rw [p] at hn
      have n₁ : (n : ℝ) < 2 ^ 53 := by rw [hn] at h₁; norm_num at h₁ ⊢; linarith
      have n₂ : (n : ℝ) ≤ 2 ^ 53 - 1 := by
        have : n < 2 ^ 53 := by exact_mod_cast n₁
        have : n ≤ 2 ^ 53 - 1 := by omega
        exact_mod_cast this
      rw [le_abs]; right; rw [hn]; norm_num at *; linarith
    · rw [le_abs]; right; norm_num at *; linarith
  · rw [h₁, sub_self, zero_add]
    exact (not_le.1 fun hl => h ⟨h₁, hl⟩).le
  · obtain ⟨n, hn⟩ : Mult (-52) x.hi := hx.hi.multiple_of (by rw [xa]; norm_num; linarith)
    have p : (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
    rw [p] at hn
    have n₁ : (2 : ℝ) ^ 52 < n := by rw [hn] at h₁; norm_num at h₁ ⊢; linarith
    have n₂ : (2 : ℝ) ^ 52 + 1 ≤ n := by
      have : 2 ^ 52 < n := by exact_mod_cast n₁
      have : 2 ^ 52 + 1 ≤ n := by omega
      exact_mod_cast this
    rcases lt_or_ge x.hi 2 with h₂ | h₂
    · have l := ht 1 (by rw [xa]; simpa using h₂)
      have l₁ : |x.lo| ≤ 1 / 2 ^ 53 := l.trans (by norm_num)
      obtain ⟨l₂, l₃⟩ := abs_le.1 l₁
      rw [le_abs]; left; rw [hn]; norm_num at *; linarith
    · have l := hx.small
      rw [xa, U_val] at l
      obtain ⟨l₂, l₃⟩ := abs_le.1 l
      rw [le_abs]; left; norm_num at *; linarith

theorem rnd_one_add (b : Build) {l : ℝ} (h : |l| ≤ 1 / 2 ^ 55) : b.rnd (1 + l) = 1 := by
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have n := b.rnd_nearest (1 + l) 1 one
  rw [show (1 : ℝ) - (1 + l) = -l by ring, abs_neg] at n
  obtain ⟨l₁, l₂⟩ := abs_le.1 h
  obtain ⟨n₁, n₂⟩ := abs_le.1 (n.trans h)
  obtain ⟨m, hm⟩ : Mult (-53) (b.rnd (1 + l)) := (b.rnd_double _).multiple_of (by
    rw [abs_of_nonneg (by norm_num at *; linarith)]; norm_num at *; linarith)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hm
  rw [hm] at n₁ n₂ ⊢
  have m₁ : (m : ℝ) < 2 ^ 53 + 1 := by norm_num at *; linarith
  have m₂ : (2 : ℝ) ^ 53 - 1 < m := by norm_num at *; linarith
  have m₃ : m < 2 ^ 53 + 1 := by exact_mod_cast m₁
  have m₄ : 2 ^ 53 - 1 < m := by exact_mod_cast m₂
  have : m = 2 ^ 53 := by omega
  rw [this]; norm_num

/-- Next to x = 0, where e = 1 + l, sinh is `l` without a rounding. -/
theorem ddSinh_unit (b : Build) {l : ℝ} (hl : IsDouble l) (h : |l| ≤ 1 / 2 ^ 55) :
    b.ddAdd ⟨1, l⟩ (Machine.ddNeg (b.ddDiv ⟨1, 0⟩ ⟨1, l⟩)) = ⟨2 * l, 0⟩ ∧ b.ddScale ⟨2 * l, 0⟩ (-1) = ⟨l, 0⟩ := by
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have r₁ := b.rnd_eq one
  have r₀ := b.rnd_zero
  have rl := b.rnd_eq hl
  have rn := b.rnd_eq hl.neg
  have rm : b.rnd (-1) = -1 := b.rnd_eq one.neg
  have d₂ : IsDouble (2 * l) := by have := hl.mul_zpow (k := 1) (by norm_num); rwa [zpow_one, mul_comm] at this
  have r₂ := b.rnd_eq d₂
  have p : b.prod 24 1 l = l := by unfold Machine.prod; split_ifs <;> simp [rl]
  have m : b.rnd (1 + -l) = 1 := rnd_one_add b (by rwa [abs_neg])
  have inv : b.ddDiv ⟨1, 0⟩ ⟨1, l⟩ = ⟨1, -l⟩ := by
    simp only [Machine.ddDiv, Machine.twoProd, Machine.fastTwoSum, div_one, mul_one, r₁, sub_self, r₀, sub_zero, p, zero_sub, rn,
      zero_add, m]
  have s₁ : b.twoSum 1 (-1) = ⟨0, 0⟩ := by
    simp only [Machine.twoSum, add_neg_cancel, r₀, zero_sub, rm, sub_neg_eq_add, zero_add, r₁, sub_self, add_zero]
  have s₂ : b.twoSum l l = ⟨2 * l, 0⟩ := by
    obtain ⟨-, t₂, t₃⟩ := b.twoSum_spec hl hl
    rw [← two_mul, r₂] at t₃
    have lo : (b.twoSum l l).lo = 0 := by unfold DD.val at t₂; linarith
    calc b.twoSum l l = ⟨(b.twoSum l l).hi, (b.twoSum l l).lo⟩ := rfl
      _ = _ := by rw [t₃, lo]
  constructor
  · rw [inv]
    simp only [Machine.ddAdd, Machine.ddNeg, neg_neg, s₁, s₂, Machine.fastTwoSum, zero_add, r₂, sub_zero, sub_self, r₀, add_zero]
  · simp only [Machine.ddScale, zpow_neg_one, zero_mul, r₀]
    rw [show 2 * l * 2⁻¹ = l by ring, rl]

/-- `kernels::cosh` and `sinh` at an `e` within `κ` of E. -/
theorem ddHyp_half (b : Build) (cosine : Bool) {e : DD ℝ} {E κ : ℝ} (h : ExpNear e E κ) (κ₁ : κ ≤ 1e-5) (E₀ : 0 < E)
    (E₂ : E ≤ 2 ^ (1013 : ℤ)) :
    let i := b.ddDiv ⟨1, 0⟩ e
    let v := b.ddScale (b.ddAdd e (if cosine then i else Machine.ddNeg i)) (-1)
    v.Ok ∧ |v.val - hypSum cosine E / 2| ≤ (1.0001 * κ + 24.4 / 2 ^ 106 + 1.003 * (η * E)) * ((E + E⁻¹) / 2) + η := by
  intro i v
  obtain ⟨X, Y, x₁, x₂, x₃, x₄, x₅, x₆⟩ := ddHypSum_form b cosine h κ₁ E₀ E₂
  obtain ⟨i₁, i₂, i₃, i₄, small⟩ := ddRecip_err b h κ₁ E₀ E₂
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.hi_le κ₁ E₀
  obtain ⟨w₁, w₂, -⟩ := b.fastTwoSum_spec x₁ x₂ x₃
  have η₀ := η_pos
  have hU := U_val
  have κ₀ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.close) E₀
  have ηE : 0 ≤ η * E := by positivity
  have sum₂ := two_le_sum E₀
  have c₀ : 1.0001 * κ + 24.4 / 2 ^ 106 + 1.003 * (η * E) ≤ 1.1e-5 := by norm_num at small ⊢; linarith
  set c := 1.0001 * κ + 24.4 / 2 ^ 106 + 1.003 * (η * E)
  -- halving a normal sum
  have scaled : ∀ P : ℤ, -1019 ≤ P → 2 ^ P ≤ |(b.fastTwoSum X Y).hi| →
      v.Ok ∧ |v.val - hypSum cosine E / 2| ≤ c * ((E + E⁻¹) / 2) + η := fun P hP big => by
    obtain ⟨v₁, -, v₃, -⟩ := b.ddScale_normal x₁ x₂ x₃ x₄ (P := P) (by rw [x₄]; exact big) (by omega) (m := -1) (by omega)
    refine ⟨v₁, ?_⟩
    rw [show (b.ddAdd e (if cosine then i else Machine.ddNeg i)).val = X + Y by rw [x₄, w₂], zpow_neg_one] at v₃
    change |v.val - _| ≤ _ at v₃
    calc |v.val - hypSum cosine E / 2| = |(v.val - (X + Y) * 2⁻¹) + (X + Y - hypSum cosine E) / 2| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_div, abs_two]; linarith
  have wv := w₁.val_le
  rw [w₂, hU] at wv
  cases cosine
  · by_cases unit : e.hi = 1 ∧ |e.lo| ≤ 1 / 2 ^ 55
    · -- exact
      obtain ⟨u₁, u₂⟩ := ddSinh_unit b h.ok.lo unit.2
      have ee : e = ⟨1, e.lo⟩ := by rw [← unit.1]
      have ve : v = ⟨e.lo, 0⟩ := by
        change b.ddScale (b.ddAdd e (Machine.ddNeg (b.ddDiv ⟨1, 0⟩ e))) (-1) = _
        rw [ee, u₁, u₂]
      have XY : X + Y = 2 * e.lo := by
        rw [← w₂, ← x₄]
        change (b.ddAdd e (Machine.ddNeg (b.ddDiv ⟨1, 0⟩ e))).val = _
        rw [ee, u₁]; simp [DD.val]
      rw [XY] at x₅
      have vv : v.val = e.lo := by rw [ve]; simp [DD.val]
      refine ⟨by rw [ve]; exact DD.Ok.of h.ok.lo, ?_⟩
      rw [vv]
      calc |e.lo - hypSum false E / 2| = |(2 * e.lo - hypSum false E) / 2| := by congr 1; ring
        _ ≤ _ := by rw [abs_div, abs_two]; linarith
    · -- away from 1 by more than every error
      have far := near_one h.ok h.tight h.pos unit
      change |i.val * _ - 1| ≤ _ at i₃
      change |X + Y - (e.val - i.val)| ≤ 3.02 / 2 ^ 106 * (e.hi + i.hi) at x₆
      have p₀ : 0 < e.val := by linarith
      have δ₁ : |i.val * e.val - 1| ≤ 1 / 2 ^ 56 := i₃.trans (by norm_num at small ⊢; linarith)
      have q₀ : 0 < i.val := by
        have := (abs_le.1 δ₁).1
        by_contra hc
        push Not at hc
        have : i.val * e.val ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc p₀.le
        norm_num at *; linarith
      have hp := h.ok.hi_le
      have hq := i₁.hi_le
      change |i.hi| ≤ _ * |i.val| at hq
      change 0 < i.hi at i₂
      rw [abs_of_pos h.pos, abs_of_pos p₀, hU] at hp
      rw [abs_of_pos i₂, abs_of_pos q₀, hU] at hq
      set p := e.val
      set q := i.val
      obtain ⟨d₁, d₂⟩ := abs_le.1 δ₁
      have key : |p - 1| ≤ |p - q| ∧ p + q ≤ |p - q| + 2.1 := by
        rcases le_total 1 p with hp1 | hp1
        · rw [abs_of_nonneg (by linarith : 0 ≤ p - 1)] at far ⊢
          have q₁ : q ≤ 1 := by
            by_contra hc
            push Not at hc
            have : p * 1 ≤ q * p := by rw [mul_comm q]; gcongr
            norm_num at *; linarith
          rw [abs_of_nonneg (by linarith)]
          exact ⟨by linarith, by linarith⟩
        · rw [abs_of_nonpos (by linarith : p - 1 ≤ 0)] at far ⊢
          have q₁ : 1 ≤ q := by
            by_contra hc
            push Not at hc
            have : q * p ≤ 1 * p := by gcongr
            norm_num at *; linarith
          rw [abs_of_nonpos (by linarith)]
          exact ⟨by linarith, by linarith⟩
      have low := abs_sub_abs_le_abs_sub (p - q) (X + Y)
      rw [abs_sub_comm (p - q)] at low
      refine scaled (-56) (by norm_num) ?_
      rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num]
      have s₁ : 3.02 / 2 ^ 106 * (e.hi + i.hi) ≤ 3.03 / 2 ^ 106 * (|p - q| + 2.1) := by
        have t : e.hi + i.hi ≤ 1.001 * (|p - q| + 2.1) := by linarith [key.2]
        calc _ ≤ 3.02 / 2 ^ 106 * (1.001 * (|p - q| + 2.1)) := mul_le_mul_of_nonneg_left t (by norm_num)
          _ ≤ _ := by have := abs_nonneg (p - q)
                      rw [← mul_assoc]; gcongr; norm_num
      have := key.1
      norm_num at *; linarith
  · -- e + 1/e is at least 2
    refine scaled 0 (by norm_num) ?_
    change |X + Y - (E + E⁻¹)| ≤ _ at x₅
    have : c * (E + E⁻¹) ≤ 1.1e-5 * (E + E⁻¹) := by gcongr
    have := (abs_le.1 x₅).1
    have := le_abs_self (X + Y)
    rw [zpow_zero]; linarith

/-! ## The values -/

theorem hypSum_exp (cosine : Bool) (x : ℝ) : hypSum cosine (exp x) / 2 = hyp cosine x ∧ (exp x + (exp x)⁻¹) / 2 = cosh x := by
  unfold hypSum hyp
  rw [← exp_neg]
  refine ⟨?_, (cosh_eq x).symm⟩
  split_ifs
  · exact (cosh_eq x).symm
  · exact (sinh_eq x).symm

theorem exp_between {x M : ℝ} {P : ℤ} (h : |x| ≤ M) (hP : M ≤ P * 0.6931) (P₀ : 0 ≤ P) : 2 ^ (-P) ≤ exp x ∧ exp x ≤ 2 ^ P := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have l := log_two_gt_d9
  have p : (0 : ℝ) ≤ P := by exact_mod_cast P₀
  have : (P : ℝ) * 0.6931 ≤ P * log 2 := by gcongr; linarith
  rw [← exp_int_mul_log_two, ← exp_int_mul_log_two]
  constructor
  · refine exp_le_exp.2 ?_; push_cast; linarith
  · refine exp_le_exp.2 ?_; linarith

/-- **`kernels::sinh` and `cosh` of both sets** for |x| ≤ 279, in every build. -/
theorem ddHyp_err (b : Build) (size : DdExpSize) (full cosine : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 279) :
    (b.ddHyp (b.ddExpK full) cosine x).Ok ∧ |(b.ddHyp (b.ddExpK full) cosine x).val - hyp cosine x.val|
      ≤ (1.0104 * (size.Rel full + size.Red full * max 1 |x.hi|) + 24.5 / 2 ^ 106) * cosh x.val := by
  have v := hx.val_le
  rw [U_val] at v
  obtain ⟨r₁, r₂⟩ := exp_between (P := 404) (by linarith : |x.val| ≤ 280) (by norm_num) (by norm_num)
  have η₀ := η_pos
  have t₁ : η ≤ 1e-9 / 2 ^ 106 * 2 ^ (-404 : ℤ) := by
    calc η ≤ 2 ^ (-136 : ℤ) * 2 ^ (-404 : ℤ) := by
          unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by gcongr; norm_num
  have t₂ : η * 2 ^ (404 : ℤ) ≤ 1e-9 / 2 ^ 106 := by
    calc _ = (2 : ℝ) ^ (-671 : ℤ) := by unfold η; rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 2 ^ (-136 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  obtain ⟨h, K₁, K₂⟩ := ddExpK_near b size full hx (by linarith only [hx']) (ω := 1e-9 / 2 ^ 106) (t₁.trans (by gcongr)) (by norm_num)
  set K := size.Rel full + size.Red full * max 1 |x.hi|
  obtain ⟨v₁, v₂⟩ := ddHyp_half b cosine h (by linarith only [K₁, (by norm_num : (1e-9 : ℝ) / 2 ^ 106 ≤ 1e-9)]) (exp_pos _)
    (r₂.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨s₁, s₂⟩ := hypSum_exp cosine x.val
  rw [s₁, s₂] at v₂
  refine ⟨v₁, v₂.trans ?_⟩
  have C := one_le_cosh x.val
  have ηE : η * exp x.val ≤ 1e-9 / 2 ^ 106 := le_trans (by gcongr) t₂
  have η₁ : η ≤ 1e-9 / 2 ^ 106 := t₁.trans (mul_le_of_le_one_right (by norm_num) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
  have K₀ : 0 ≤ K := le_trans (by positivity) K₂
  calc _ ≤ (1.0001 * (1.0102 * K + 1.01 * (1e-9 / 2 ^ 106)) + 24.4 / 2 ^ 106 + 1.003 * (1e-9 / 2 ^ 106)) * cosh x.val
        + 1e-9 / 2 ^ 106 * cosh x.val := by
          refine add_le_add ?_ (η₁.trans (le_mul_of_one_le_right (by norm_num) C))
          gcongr
    _ = (1.0001 * (1.0102 * K + 1.01 * (1e-9 / 2 ^ 106)) + 24.4 / 2 ^ 106 + 1.003 * (1e-9 / 2 ^ 106) + 1e-9 / 2 ^ 106) * cosh x.val := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num; linarith only [K₀]) (by linarith only [C])

/-- Past 276 the values lie past 2^390. -/
theorem ddHyp_far (b : Build) (size : DdExpSize) (full cosine : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701)
    (far : 276.5 ≤ |x.hi|) :
    (b.ddHyp (b.ddExpK full) cosine x).Ok ∧ 2 ^ (390 : ℤ) ≤ |(b.ddHyp (b.ddExpK full) cosine x).hi| := by
  have v := hx.val_le
  have v' := hx.hi_le
  rw [U_val] at v v'
  obtain ⟨r₁, r₂⟩ := exp_between (P := 1012) (by linarith : |x.val| ≤ 701.1) (by norm_num) (by norm_num)
  have η₀ := η_pos
  have t₁ : η ≤ 1 / 2 ^ 62 * 2 ^ (-1012 : ℤ) := by
    rw [show (1 / 2 ^ 62 : ℝ) = 2 ^ (-62 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨h, K₁, K₂⟩ := ddExpK_near b size full hx hx' (ω := 1 / 2 ^ 62) (t₁.trans (by gcongr)) (by norm_num)
  set K := size.Rel full + size.Red full * max 1 |x.hi|
  have E₀ := exp_pos x.val
  have E₂ : exp x.val ≤ 2 ^ (1013 : ℤ) := r₂.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have κ₁ : 1.0102 * K + 1.01 * (1 / 2 ^ 62) ≤ 1e-5 := by norm_num at K₁ ⊢; linarith
  have κ₀ : 0 ≤ K := le_trans (by positivity) K₂
  obtain ⟨v₁, v₂⟩ := ddHyp_half b cosine h κ₁ E₀ E₂
  obtain ⟨-, -, -, -, small⟩ := ddRecip_err b h κ₁ E₀ E₂
  change (b.ddHyp (b.ddExpK full) cosine x).Ok at v₁
  change |(b.ddHyp (b.ddExpK full) cosine x).val - _| ≤ _ at v₂
  refine ⟨v₁, ?_⟩
  set w := b.ddHyp (b.ddExpK full) cosine x
  -- the sum's size
  set S := exp x.val + (exp x.val)⁻¹ with hS
  have I₀ : 0 < (exp x.val)⁻¹ := by positivity
  have big : (2 : ℝ) ^ (394 : ℤ) ≤ S := by
    have e : exp |x.val| ≤ S := by
      rw [hS, ← exp_neg]
      rcases abs_choice x.val with h | h <;> rw [h]
      · linarith [exp_pos (-x.val)]
      · linarith
    refine le_trans ?_ e
    rw [← exp_int_mul_log_two]
    refine exp_le_exp.2 ?_
    have := log_two_lt_d9
    push_cast; linarith
  have sum : S - 2 ≤ |hypSum cosine (exp x.val)| := by
    unfold hypSum; split_ifs
    · rw [abs_of_pos (by positivity)]; linarith
    · rcases le_total 1 (exp x.val) with h₁ | h₁
      · have : (exp x.val)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
        have := le_abs_self (exp x.val - (exp x.val)⁻¹); linarith
      · have := neg_le_abs (exp x.val - (exp x.val)⁻¹); linarith
  have S₂ : 1000 ≤ S := le_trans (by
    calc (1000 : ℝ) ≤ 2 ^ (10 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big
  have c₁ : (1.0001 * (1.0102 * K + 1.01 * (1 / 2 ^ 62)) + 24.4 / 2 ^ 106 + 1.003 * (η * exp x.val)) * (S / 2) ≤ 1.1e-5 * (S / 2) := by
    gcongr; norm_num at κ₁ small ⊢; linarith
  have η₁ : η ≤ 1 := by have := η_le_200; norm_num at this ⊢; linarith
  have v₃ := abs_sub_abs_le_abs_sub (hypSum cosine (exp x.val) / 2) w.val
  rw [abs_sub_comm, abs_div, abs_two] at v₃
  have v₄ := v₁.val_le
  rw [U_val] at v₄
  have four : (2 : ℝ) ^ (390 : ℤ) = 1 / 16 * 2 ^ (394 : ℤ) := by
    rw [show (1 / 16 : ℝ) = 2 ^ (-4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  rw [four]
  generalize (2 : ℝ) ^ (394 : ℤ) = t at *
  have := abs_nonneg w.hi
  linarith

/-- A value past 2^370 lies past the output, which the tier then leaves. -/
theorem ddAnswer_far (b : Build) {o : Out} {lo hi margin : ℝ} (h : DdConsts o lo hi margin) {v : DD ℝ} (hv : v.Ok) {bound : ℝ}
    (far : 2 ^ (370 : ℤ) ≤ |v.hi|) : b.ddAnswer o false lo hi margin v bound = none := by
  obtain ⟨p₁, q₁, l₁, l₂, l₃, -⟩ := h
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := ddFactor_spec b p₁ q₁
  have η₀ := η_pos
  have η₁ : η ≤ 1 / 1000 := by have := η_le_200; norm_num at this ⊢; linarith
  -- the index
  have sh : 0.999 * 2 ^ (-256 : ℤ) ≤ |(b.ddFactor o).hi| := by
    have a₁ := abs_sub_abs_le_abs_sub o.factor (b.ddFactor o).val
    rw [abs_sub_comm] at a₁
    have f₀ : 0 < o.factor := lt_of_lt_of_le (by positivity) s₄
    rw [abs_of_pos f₀] at a₁
    have a₂ := s₁.val_le
    rw [U_val] at a₂
    have : 25.7 / 2 ^ 106 * o.factor ≤ 1e-9 * o.factor := by gcongr; norm_num
    have := abs_nonneg (b.ddFactor o).hi
    generalize (2 : ℝ) ^ (-256 : ℤ) = t at *
    linarith
  have prod : 0.999 * 2 ^ (114 : ℤ) ≤ |v.hi| * |(b.ddFactor o).hi| := by
    calc _ = (2 : ℝ) ^ (370 : ℤ) * (0.999 * 2 ^ (-256 : ℤ)) := by
          rw [show (114 : ℤ) = 370 + -256 by norm_num, zpow_add₀ (by norm_num)]; ring
      _ ≤ _ := by gcongr
  have index : 2 ^ (102 : ℤ) ≤ |(b.ddValueIndex o v).hi| := by
    have P : (2 : ℝ) ^ (102 : ℤ) ≤ 0.99 * (0.999 * 2 ^ (114 : ℤ)) - 1 := by norm_num
    refine P.trans ?_
    unfold Machine.ddValueIndex
    dsimp only
    split_ifs
    · have r := b.rnd_err (v.hi * (b.ddFactor o).hi)
      have r' := abs_sub_abs_le_abs_sub (v.hi * (b.ddFactor o).hi) (b.rnd (v.hi * (b.ddFactor o).hi))
      rw [abs_sub_comm] at r'
      rw [abs_mul, U_val] at *
      change _ ≤ |b.rnd (v.hi * (b.ddFactor o).hi)|
      generalize (2 : ℝ) ^ (114 : ℤ) = t at *
      linarith
    · have r := (ddMul_hi b hv s₁).2
      generalize (2 : ℝ) ^ (114 : ℤ) = t at *
      linarith
  obtain ⟨δ, -, -, low, -⟩ := ddValueIndex_near b p₁ q₁ (.inl hv) le_rfl
  have n := b.nint_near (b.ddValueIndex o v).hi
  set t := b.ddValueIndex o v
  have m₁ : -lo ≤ Machine.ddMost lo hi := le_max_left _ _
  have m₂ : hi ≤ Machine.ddMost lo hi := le_max_right _ _
  have out : ¬(lo ≤ (b.nint t.hi : ℝ) ∧ (b.nint t.hi : ℝ) ≤ hi) := fun ⟨j₁, j₂⟩ => by
    have ja : |(b.nint t.hi : ℝ)| ≤ 2 ^ 95 := by rw [abs_le]; constructor <;> linarith
    have := abs_sub_abs_le_abs_sub t.hi (b.nint t.hi : ℝ)
    norm_num at index ja; linarith
  unfold Machine.ddAnswer
  dsimp only
  rw [ite_eq_left ⟨rfl, out⟩]
  unfold Machine.ddPast
  dsimp only
  refine ite_eq_right fun ⟨_, _, h, _⟩ => ?_
  change |b.rnd (t.hi + t.lo)| ≤ 2 ^ 100 at h
  have r := b.rnd_err (t.hi + t.lo)
  have r₁ := abs_sub_abs_le_abs_sub (t.hi + t.lo) (b.rnd (t.hi + t.lo))
  have r₂ := abs_sub_abs_le_abs_sub t.hi (-t.lo)
  rw [abs_sub_comm] at r₁
  rw [sub_neg_eq_add, abs_neg] at r₂
  rw [U_val] at *
  norm_num at index h; linarith

/-! ## tanh -/

theorem tanh_eq_exp_two (x : ℝ) : tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  have q : exp (2 * x) * exp (-(2 * x)) = 1 := by rw [← exp_add]; simp
  have p := exp_pos (2 * x)
  have i := exp_pos (-(2 * x))
  rw [tanh_eq_exp, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2) * q

/-- e − 1 and e + 1, also next to 1, where the first one is exact. -/
theorem ddMinusPlus_err (b : Build) {e : DD ℝ} (he : e.Ok) (e₀ : 0 < e.hi) :
    (b.ddAddOne e (-1)).Ok ∧ |(b.ddAddOne e (-1)).val - (e.val - 1)| ≤ 2.02 / 2 ^ 106 * (e.hi + 1)
      ∧ (b.ddAddOne e 1).Ok ∧ |(b.ddAddOne e 1).val - (e.val + 1)| ≤ 2.02 / 2 ^ 106 * (e.hi + 1) := by
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have slack₀ := Build.slack_pos
  have ea : |e.hi| = e.hi := abs_of_pos e₀
  obtain ⟨p₁, p₂⟩ := b.ddAddOne_err he one (by rw [ea, abs_one, abs_of_pos (by linarith)]; linarith)
  rw [ea, abs_one, UU_val] at p₂
  have widen : 2.01 * (1 / 2 ^ 106) * (e.hi + 1) ≤ 2.02 / 2 ^ 106 * (e.hi + 1) := by gcongr; norm_num
  have minus : (b.ddAddOne e (-1)).Ok ∧ |(b.ddAddOne e (-1)).val - (e.val - 1)| ≤ 2.02 / 2 ^ 106 * (e.hi + 1) := by
    by_cases hc : |e.hi| + |(-1 : ℝ)| ≤ 1000 * |e.hi + -1| + Build.slack
    · obtain ⟨h₁, h₂⟩ := b.ddAddOne_err he one.neg hc
      rw [ea, abs_neg, abs_one, UU_val] at h₂
      exact ⟨h₁, by rw [sub_eq_add_neg e.val]; exact h₂.trans widen⟩
    · rw [ea, abs_neg, abs_one] at hc
      push Not at hc
      obtain ⟨d₁, d₂⟩ := abs_le.1 (by linarith : |e.hi + -1| ≤ (e.hi + 1) / 1000)
      have sm : |e.hi + -1| ≤ 0.8 := by rw [abs_le]; constructor <;> linarith
      obtain ⟨h₁, h₂⟩ := b.ddAddOne_cancel he one.neg (by rw [ea]; linarith) (by rw [ea]; linarith) (by norm_num)
        (by rw [ea]; linarith) (by rw [abs_neg, abs_one]; linarith)
      refine ⟨h₁, ?_⟩
      rw [h₂, sub_eq_add_neg, sub_eq_add_neg, add_neg_cancel, abs_zero]; positivity
  exact ⟨minus.1, minus.2, p₁, p₂.trans widen⟩

set_option maxHeartbeats 1000000 in
/-- **`kernels::tanh` of both sets** for |x| ≤ 301, in every build. -/
theorem ddTanh_err (b : Build) (size : DdExpSize) (full : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 301) :
    (b.ddTanh (b.ddExpK full) x).Ok ∧ |(b.ddTanh (b.ddExpK full) x).val - tanh x.val|
      ≤ 0.506 * (size.Rel full + size.Red full * max 1 |2 * x.hi|) + 25.8 / 2 ^ 106 := by
  -- 2x
  have twice : ∀ {t : ℝ}, IsDouble t → b.rnd (t * 2 ^ (1 : ℤ)) = 2 * t := fun {t} ht => by
    rw [b.rnd_eq (ht.mul_zpow (by norm_num)), zpow_one, mul_comm]
  have d₂ : ∀ {t : ℝ}, IsDouble t → IsDouble (2 * t) := fun {t} ht => by rw [← twice ht]; exact b.rnd_double _
  have sc : b.ddScale x 1 = ⟨2 * x.hi, 2 * x.lo⟩ := by unfold Machine.ddScale; rw [twice hx.hi, twice hx.lo]
  have ok₂ : (⟨2 * x.hi, 2 * x.lo⟩ : DD ℝ).Ok := ⟨d₂ hx.hi, d₂ hx.lo, by
    have := hx.small
    change |2 * x.lo| ≤ U * |2 * x.hi|
    rw [abs_mul, abs_mul, abs_two]; linarith⟩
  have val₂ : (⟨2 * x.hi, 2 * x.lo⟩ : DD ℝ).val = 2 * x.val := by unfold DD.val; ring
  have hi₂ : |2 * x.hi| ≤ 602 := by rw [abs_mul, abs_two]; linarith
  have v := ok₂.val_le
  rw [val₂, U_val] at v
  change |2 * x.val| ≤ _ * |2 * x.hi| at v
  obtain ⟨r₁, r₂⟩ := exp_between (P := 870) (by linarith only [v, hi₂] : |2 * x.val| ≤ 602.1) (by norm_num) (by norm_num)
  have η₀ := η_pos
  have t₁ : η ≤ 1e-9 / 2 ^ 106 * 2 ^ (-870 : ℤ) := by
    calc η ≤ 2 ^ (-136 : ℤ) * 2 ^ (-870 : ℤ) := by
          unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨h, K₁, K₂⟩ := ddExpK_near b size full ok₂ (hi₂.trans (by norm_num)) (ω := 1e-9 / 2 ^ 106)
    (by rw [val₂]; exact t₁.trans (by gcongr)) (by norm_num)
  rw [val₂] at h
  change size.Rel full + size.Red full * max 1 |2 * x.hi| ≤ _ at K₁
  change _ ≤ size.Rel full + size.Red full * max 1 |2 * x.hi| at K₂
  set K := size.Rel full + size.Red full * max 1 |2 * x.hi|
  change ExpNear _ _ (1.0102 * K + _) at h
  have E₀ := exp_pos (2 * x.val)
  have up : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have η₁ : η ≤ 1e-9 / 2 ^ 106 := t₁.trans (mul_le_of_le_one_right (by norm_num) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)))
  have top : 1.02 * (exp (2 * x.val) + 1) ≤ 2 ^ (1020 : ℤ) := by
    have one : (1 : ℝ) ≤ 2 ^ (870 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    calc _ ≤ 4 * (2 : ℝ) ^ (870 : ℤ) := by
          generalize (2 : ℝ) ^ (870 : ℤ) = t at *
          linarith only [one, r₂]
      _ = 2 ^ (872 : ℤ) := by rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := up (by norm_num)
  clear r₁ r₂ t₁ -- linarith stumbles over their powers
  have κ₁ : 1.0102 * K + 1.01 * (1e-9 / 2 ^ 106) ≤ 1e-5 := by linarith only [K₁, (by norm_num : (1e-9 : ℝ) / 2 ^ 106 ≤ 1e-9)]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.hi_le κ₁ E₀
  rw [tanh_eq_exp_two]
  have shape : b.ddTanh (b.ddExpK full) x = b.ddDiv (b.ddAddOne (b.ddExpK full ⟨2 * x.hi, 2 * x.lo⟩) (-1))
      (b.ddAddOne (b.ddExpK full ⟨2 * x.hi, 2 * x.lo⟩) 1) := by unfold Machine.ddTanh; dsimp only; rw [sc]
  rw [shape]
  set e := b.ddExpK full ⟨2 * x.hi, 2 * x.lo⟩
  set E := exp (2 * x.val)
  set κ := 1.0102 * K + 1.01 * (1e-9 / 2 ^ 106) with hκ
  have κ₀ : 0 ≤ κ := by rw [hκ]; have : 0 ≤ K := le_trans (by positivity) K₂
                        positivity
  obtain ⟨n₁, n₂, m₁, m₂⟩ := ddMinusPlus_err b h.ok h.pos
  set n := b.ddAddOne e (-1)
  set m := b.ddAddOne e 1
  have close := h.close
  have pos := h.pos
  set p := e.val
  -- e against E, in the quotient
  have E1 : 0 < E + 1 := by linarith
  have p₀ : 0 < p := by linarith
  have p1 : 0 < p + 1 := by linarith
  have move : |(p - 1) / (p + 1) - (E - 1) / (E + 1)| ≤ 0.50001 * κ := by
    have s : (p - 1) / (p + 1) - (E - 1) / (E + 1) = 2 * (p - E) / ((p + 1) * (E + 1)) := by field_simp; ring
    rw [s, abs_div, abs_mul, abs_two, abs_of_pos (by positivity : 0 < (p + 1) * (E + 1)), div_le_iff₀ (by positivity)]
    have low : 0.99999 * (E + 1) ≤ p + 1 := by linarith
    have sq : 4 * E ≤ (E + 1) * (E + 1) := by nlinarith [sq_nonneg (E - 1)]
    calc 2 * |p - E| ≤ 2 * (κ * E) := by gcongr
      _ = 0.5 * κ * (4 * E) := by ring
      _ ≤ 0.5 * κ * ((E + 1) * (E + 1)) := by gcongr
      _ ≤ 0.50001 * κ * (0.99999 * (E + 1) * (E + 1)) := by
        have : 0 ≤ κ * ((E + 1) * (E + 1)) := by positivity
        linarith only [this]
      _ ≤ _ := by gcongr
  have fin : 0.50001 * κ ≤ 0.5052 * K + 0.01 / 2 ^ 106 := by
    rw [hκ]; have : 0 ≤ K := le_trans (by positivity) K₂
    norm_num; linarith only [this]
  have hiₑ : e.hi + 1 ≤ 1.0001 * (p + 1) := by linarith
  have e₁ : 2.02 / 2 ^ 106 * (e.hi + 1) ≤ 2.021 / 2 ^ 106 * (p + 1) := by
    calc _ ≤ 2.02 / 2 ^ 106 * (1.0001 * (p + 1)) := mul_le_mul_of_nonneg_left hiₑ (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num
  have n₃ := n₂.trans e₁
  have m₃ := m₂.trans e₁
  have mv : 0.99999 * (p + 1) ≤ m.val ∧ m.val ≤ 1.00001 * (p + 1) := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 m₃
    have : 2.021 / 2 ^ 106 * (p + 1) ≤ 1e-6 * (p + 1) := by gcongr; norm_num
    constructor <;> linarith
  have m₀ : 0 < m.val := by linarith [mv.1]
  have mh₁ := m₁.hi_le
  have mh₂ := m₁.hi_near
  rw [abs_of_pos m₀, U_val] at mh₁ mh₂
  have mh₀ : 0 < m.hi := by linarith [(abs_le.1 mh₂).1]
  rw [abs_of_pos mh₀] at mh₁
  have nv : |n.val| ≤ 1.00001 * (p + 1) := by
    have a₁ := abs_sub_abs_le_abs_sub n.val (p - 1)
    have a₂ : |p - 1| ≤ p + 1 := by rw [abs_le]; constructor <;> linarith
    have : 2.021 / 2 ^ 106 * (p + 1) ≤ 1e-6 * (p + 1) := by gcongr; norm_num
    linarith
  have nh := n₁.hi_le
  have nh' := n₁.val_le
  rw [U_val] at nh nh'
  rcases le_total |n.hi| (1 / 2 ^ 200) with tiny | big
  · -- x is 0 but for a hair, and so is the result
    clear top
    have c₁ : |n.val| ≤ 1 / 2 ^ 199 := nh'.trans (by norm_num at *; linarith)
    have c₂ : |p - 1| ≤ 5 / 2 ^ 106 := by
      have a₁ := abs_sub_abs_le_abs_sub (p - 1) n.val
      rw [abs_sub_comm (p - 1)] at a₁
      have p₂ : p ≤ 1.1 := by
        have := le_abs_self (p - 1)
        have : 2.021 / 2 ^ 106 * (p + 1) ≤ 1e-6 * (p + 1) := by gcongr; norm_num
        norm_num at c₁; linarith
      have : 2.021 / 2 ^ 106 * (p + 1) ≤ 2.021 / 2 ^ 106 * 2.1 := by gcongr; linarith
      norm_num at *; linarith
    obtain ⟨c₃, c₄⟩ := abs_le.1 c₂
    have c₅ := (abs_le.1 mh₂).1
    obtain ⟨q₁, q₂⟩ := b.ddDiv_small n₁ m₁ tiny (by rw [abs_of_pos mh₀]; norm_num at *; linarith)
      (by rw [abs_of_pos mh₀]; norm_num at *; linarith)
    refine ⟨q₁, ?_⟩
    have w : |(p - 1) / (p + 1)| ≤ 5 / 2 ^ 106 := by
      rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]
      refine c₂.trans ?_
      have : (1 : ℝ) ≤ p + 1 := by linarith
      exact le_mul_of_one_le_right (by norm_num) this
    set q := (b.ddDiv n m).val
    calc _ = |q - (p - 1) / (p + 1) + ((p - 1) / (p + 1) - (E - 1) / (E + 1))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by
        have K₀ : 0 ≤ K := le_trans (by positivity) K₂
        have : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 106 := by norm_num
        have : 1 / 2 ^ 190 + 5 / 2 ^ 106 + (0.5052 * K + 0.01 / 2 ^ 106) ≤ 0.506 * K + 25.8 / 2 ^ 106 := by norm_num; linarith only [K₀]
        linarith only [this, q₂, w, move, fin]
  · have big' : (2 : ℝ) ^ (-200 : ℤ) ≤ |n.hi| := by rw [zpow_neg]; rw [one_div] at big; exact_mod_cast big
    have mn : m.hi ≤ 1.01 * |n.hi| + 2.1 := by
      clear top big'
      have a₁ := abs_sub_abs_le_abs_sub (p - 1) n.val
      rw [abs_sub_comm (p - 1)] at a₁
      have := le_abs_self (p - 1)
      have : 2.021 / 2 ^ 106 * (p + 1) ≤ 1e-6 * (p + 1) := by gcongr; norm_num
      linarith
    obtain ⟨q₁, q₂⟩ := b.ddDiv_wide n₁ m₁ ((up (by norm_num)).trans big') mh₀.ne' (by
      rw [abs_of_pos mh₀]
      have t₂ : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 / 16 * 2 ^ (-200 : ℤ) := by
        calc _ ≤ (2 : ℝ) ^ (-4 + -200 : ℤ) := up (by norm_num)
          _ = _ := by rw [zpow_add₀ (by norm_num)]; norm_num
      have t₃ : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      calc _ ≤ 1 / 16 * 2 ^ (-200 : ℤ) * (1.01 * |n.hi| + 2.1) := by gcongr
        _ = 1 / 16 * 1.01 * (2 ^ (-200 : ℤ) * |n.hi|) + 2.1 / 16 * 2 ^ (-200 : ℤ) := by ring
        _ ≤ 1 / 16 * 1.01 * (1 * |n.hi|) + 2.1 / 16 * |n.hi| := by gcongr
        _ ≤ _ := by have := abs_nonneg n.hi; linarith)
      (by
        rw [abs_of_pos mh₀]
        exact le_trans (by clear top; linarith [mv.2]) top)
    refine ⟨q₁, ?_⟩
    rw [UU_val, abs_of_pos mh₀] at q₂
    set q := (b.ddDiv n m).val
    have w₁ : |(p - 1) / (p + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos p1, div_le_one p1, abs_le]; constructor <;> linarith
    have step : |q - (p - 1) / (p + 1)| ≤ 25.5 / 2 ^ 106 := by
      have s : q - (p - 1) / (p + 1) = ((q * m.val - n.val) + (n.val - (p - 1)) - (p - 1) / (p + 1) * (m.val - (p + 1))) / m.val := by
        field_simp; ring
      rw [s, abs_div, abs_of_pos m₀, div_le_iff₀ m₀]
      have a₁ := abs_mul_le w₁ m₃
      have a₂ : η * m.hi ≤ 1e-9 / 2 ^ 106 * (1.0001 * (p + 1)) := by gcongr; linarith [mv.2]
      have a₃ : 21.3 * (1 / 2 ^ 106) * |n.hi| ≤ 21.3 * (1 / 2 ^ 106) * (1.0001 * (p + 1)) := by gcongr; linarith
      calc _ ≤ |q * m.val - n.val| + |n.val - (p - 1)| + |(p - 1) / (p + 1) * (m.val - (p + 1))| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 25.4 / 2 ^ 106 * (p + 1) := by norm_num at *; linarith only [q₂, n₃, a₁, a₂, a₃, p1]
        _ ≤ 25.5 / 2 ^ 106 * (0.99999 * (p + 1)) := by rw [← mul_assoc]; gcongr; norm_num
        _ ≤ _ := by gcongr; exact mv.1
    calc _ = |(q - (p - 1) / (p + 1)) + ((p - 1) / (p + 1) - (E - 1) / (E + 1))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 25.5 / 2 ^ 106 + (0.5052 * K + 0.01 / 2 ^ 106) := add_le_add step (move.trans fin)
      _ ≤ _ := by have K₀ : 0 ≤ K := le_trans (by positivity) K₂
                  norm_num; linarith only [K₀]

end Libq
