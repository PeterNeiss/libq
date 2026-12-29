module

public import Libq.GaExpPair

/-!
# exp of a multivector in double-double: the kernels

e^a, sin and cos, and sinh and cosh as pairs with the bounds that the code computes, for both sets of kernels.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## cosh and sinh from 0 up -/

/-- The sets of kernels, with the constants that the code states for them. -/
noncomputable def gaSetOf (b : Build) (full : Bool) (e : DdExpSize) (t : DdTrigSize) : GaSet ℝ :=
  ⟨b.ddExpK full, fun c x => if full then b.fullTrig c x else b.leanTrig c x, e.Rel full, e.Red full, t.Abs full, t.Red⟩

/-- `exp_rel` as a real number. -/
noncomputable def GaSet.rel (k : GaSet ℝ) (x : ℝ) : ℝ := k.Rel + k.RelX * max 1 |x|

/-- cosh and sinh past the range of `ddHyp_err`: 1/e is far below the sum's last bits. -/
theorem ddHyp_past (b : Build) (size : DdExpSize) (full cosine : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 701)
    (far : 278 ≤ x.hi) :
    (b.ddHyp (b.ddExpK full) cosine x).Ok ∧ |(b.ddHyp (b.ddExpK full) cosine x).val - hyp cosine x.val|
      ≤ (1.0104 * (size.Rel full + size.Red full * max 1 |x.hi|) + 24.5 / 2 ^ 106) * cosh x.val := by
  have hU := U_val
  have v := hx.val_le
  have v' := hx.hi_le
  rw [U_val] at v v'
  have low : 277 ≤ x.val := by
    have a : |x.hi| = x.hi := abs_of_nonneg (by linarith)
    have := hx.hi_near
    rw [hU] at this
    have := abs_le.1 this
    rw [a] at v'
    linarith [this.2]
  have ax : |x.val| = x.val := abs_of_nonneg (by linarith)
  obtain ⟨-, r₂⟩ := exp_between (P := 1012) (by linarith : |x.val| ≤ 701.1) (by norm_num) (by norm_num)
  have E₀ := exp_pos x.val
  have E₁ : (2 : ℝ) ^ (390 : ℤ) ≤ exp x.val := by
    rw [← exp_int_mul_log_two]
    refine exp_le_exp.2 ?_
    have := log_two_lt_d9
    push_cast; linarith
  have E₂ : exp x.val ≤ 2 ^ (1013 : ℤ) := r₂.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have η₁ : η ≤ 1 / 2 ^ 150 * exp x.val := by
    have : η ≤ 1 / 2 ^ 150 * 2 ^ (390 : ℤ) := by
      have one : (1 : ℝ) ≤ 2 ^ (390 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      have t := η_tri
      generalize (2 : ℝ) ^ (390 : ℤ) = P at one ⊢
      norm_num at t ⊢; linarith
    exact this.trans (by gcongr)
  obtain ⟨h, K₁, K₂⟩ := ddExpK_near b size full hx hx' (ω := 1 / 2 ^ 150) η₁ (by norm_num)
  set K := size.Rel full + size.Red full * max 1 |x.hi|
  set E := exp x.val
  have κ₁ : 1.0102 * K + 1.01 * (1 / 2 ^ 150) ≤ 1e-5 := by norm_num at K₁ ⊢; linarith
  obtain ⟨i₁, i₂, -, i₄, small⟩ := ddRecip_err b h κ₁ E₀ E₂
  obtain ⟨X, Y, x₁, x₂, x₃, x₄, -, x₆⟩ := ddHypSum_form b cosine h κ₁ E₀ E₂
  set e := b.ddExpK full x
  set i := b.ddDiv ⟨1, 0⟩ e
  obtain ⟨w₁, w₂, -⟩ := b.fastTwoSum_spec x₁ x₂ x₃
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.hi_le κ₁ E₀
  -- 1/e
  have I₀ : 0 < E⁻¹ := by positivity
  have I₁ : E⁻¹ ≤ 1 / 2 ^ 250 := by
    rw [inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ E₁)
    calc (2 : ℝ) ^ 250 = 2 ^ (250 : ℤ) := by norm_cast
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ 100 ≤ E := le_trans (by
    calc (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) := by norm_cast
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)) E₁
  have I₃ : E⁻¹ ≤ 1 / 2 ^ 150 * E := by
    norm_num at I₁ big ⊢
    linarith only [I₁, big]
  have c₀ : 1.0001 * (1.0102 * K + 1.01 * (1 / 2 ^ 150)) + 21.32 / 2 ^ 106 + 1.003 * (η * E) ≤ 1 := by
    norm_num at small K₁ ⊢; linarith
  have i₅ : |i.val - E⁻¹| ≤ E⁻¹ := i₄.trans (by nlinarith)
  have i₆ : |i.val| ≤ 2 * E⁻¹ := by have := abs_left_le i.val E⁻¹; rw [abs_of_pos I₀] at this; linarith
  have i₇ := i₁.hi_le
  change |i.hi| ≤ _ * |i.val| at i₇
  rw [hU] at i₇
  have i₈ := le_abs_self i.hi
  have C : cosh x.val = (E + E⁻¹) / 2 := by rw [cosh_eq, exp_neg]
  have S : hyp cosine x.val = hypSum cosine E / 2 := by
    unfold hyp hypSum; cases cosine
    · simp only [Bool.false_eq_true, ite_false]; rw [sinh_eq, exp_neg]
    · simp only [ite_true]; rw [C]
  have sum : |X + Y - hypSum cosine E| ≤ (1.0102 * K + 3.03 / 2 ^ 106) * E := by
    have e₁ : |e.val - E| ≤ _ := h.close
    have t : |(if cosine then e.val + i.val else e.val - i.val) - hypSum cosine E| ≤ |e.val - E| + |i.val - E⁻¹| := by
      unfold hypSum; cases cosine
      · simp only [Bool.false_eq_true, ite_false]
        rw [show e.val - i.val - (E - E⁻¹) = (e.val - E) - (i.val - E⁻¹) by ring]; exact abs_sub _ _
      · simp only [ite_true]
        rw [show e.val + i.val - (E + E⁻¹) = (e.val - E) + (i.val - E⁻¹) by ring]; exact abs_add_le _ _
    have m := abs_sub_le (X + Y) (if cosine then e.val + i.val else e.val - i.val) (hypSum cosine E)
    have i₉ : i.hi ≤ 3 * E⁻¹ := by linarith
    have q : 3.02 / 2 ^ 106 * (e.hi + i.hi) ≤ 3.02 / 2 ^ 106 * (1.00002 * E + 3 * E⁻¹) := by gcongr
    norm_num at q ⊢ e₁ x₆ I₃
    linarith only [m, t, q, e₁, x₆, i₅, I₃, E₀]
  have K₀ : 0 ≤ K := le_trans (by positivity) K₂
  -- halving
  have wv := w₁.val_le
  rw [w₂, hU] at wv
  have small₂ : E⁻¹ ≤ 0.001 * E := by norm_num at I₃ ⊢; linarith only [I₃, E₀]
  have hs : 0.99 * E ≤ |hypSum cosine E| := by
    refine le_trans ?_ (le_abs_self _)
    unfold hypSum; cases cosine
    · simp only [Bool.false_eq_true, ite_false]; linarith only [small₂, E₀]
    · simp only [ite_true]; linarith only [I₀, E₀]
  have KE : K * E ≤ 2e-6 * E := by gcongr
  obtain ⟨v₁, -, v₃, -⟩ := b.ddScale_normal x₁ x₂ x₃ x₄ (P := 0) (by
    rw [x₄, zpow_zero]
    have m := abs_right_le (X + Y) (hypSum cosine E)
    norm_num at sum big ⊢
    linarith only [m, sum, hs, KE, big, wv]) (by norm_num) (m := -1) (by norm_num)
  change (b.ddHyp (b.ddExpK full) cosine x).Ok at v₁
  refine ⟨v₁, ?_⟩
  rw [show (b.ddAdd e (if cosine then i else Machine.ddNeg i)).val = X + Y by rw [x₄, w₂], zpow_neg_one] at v₃
  change |(b.ddHyp (b.ddExpK full) cosine x).val - _| ≤ _ at v₃
  have KI : 0 ≤ K * E⁻¹ := by positivity
  rw [S, C]
  refine (abs_of_add ((b.ddHyp (b.ddExpK full) cosine x).val - (X + Y) * 2⁻¹)
    ((X + Y - hypSum cosine E) / 2) (by ring)).trans ?_
  rw [abs_div, abs_two]
  have η₂ : η ≤ 1 / 2 ^ 106 * E := η₁.trans (by gcongr <;> norm_num)
  have KI' : 0 ≤ 1.0104 * (K * E⁻¹) := by positivity
  norm_num at sum v₃ η₂ KI' ⊢
  linarith only [sum, v₃, η₂, KI', KE, I₀, E₀, mul_nonneg K₀ E₀.le]

theorem ddHyp_all (b : Build) (size : DdExpSize) (full cosine : Bool) {x : DD ℝ} (hx : x.Ok) (x₀ : 0 ≤ x.hi)
    (hx' : x.hi ≤ 701) :
    (b.ddHyp (b.ddExpK full) cosine x).Ok ∧ |(b.ddHyp (b.ddExpK full) cosine x).val - hyp cosine x.val|
      ≤ (1.0104 * (size.Rel full + size.Red full * max 1 |x.hi|) + 24.5 / 2 ^ 106) * cosh x.val := by
  have a : |x.hi| = x.hi := abs_of_nonneg x₀
  rcases le_or_gt x.hi 278 with h | h
  · exact ddHyp_err b size full cosine hx (by rw [a]; linarith)
  · exact ddHyp_past b size full cosine hx (by rw [a]; exact hx') h.le

/-! ## A pair with its bound -/

/-- The pair `w` for the true `t`, with its bound `B` and the size `m` that the code takes for it. -/
structure FitsP (w : DD ℝ) (B m t : ℝ) : Prop where
  ok : w.Ok
  bound : 0 ≤ B
  size : 0 ≤ m
  close : |w.val - t| ≤ 1.3 * B
  most : |t| ≤ 1.001 * m + 1.3 * B

/-- The same once e^a is in; `40η` covers what is below the normal range. -/
structure FitsPE (w : DD ℝ) (B m t : ℝ) : Prop where
  ok : w.Ok
  bound : 0 ≤ B
  size : 0 ≤ m
  close : |w.val - t| ≤ 1.42 * B + 40 * η
  most : |t| ≤ 1.002 * m + 1.42 * B + 40 * η

theorem FitsP.done {w : DD ℝ} {B m t : ℝ} (h : FitsP w B m t) : FitsPE w B m t := by
  have := h.bound; have := h.size; have := η_pos
  exact ⟨h.ok, h.bound, h.size, by linarith [h.close], by linarith [h.most]⟩

/-- e^a and its bound. -/
structure ScaleFitsP (E : DD ℝ) (bE T : ℝ) : Prop where
  ok : E.Ok
  bound : 0 ≤ bE
  close : |E.val - T| ≤ 1.06 * bE

theorem uu_eq : (Machine.uu : ℝ) = U * U := by rw [Machine.uu, U_val]; norm_num

/-! ## The kernels' values with their bounds -/

theorem k50_ge : (1 : ℝ) ≤ Machine.k50 ∧ (Machine.k50 : ℝ) ≤ 1.000001 := by unfold Machine.k50; norm_num
theorem k40_ge : (1 : ℝ) ≤ Machine.k40 := by unfold Machine.k40; norm_num

theorem ddRel_facts (e : DdExpSize) (full : Bool) (x : ℝ) :
    0 ≤ e.Rel full ∧ 0 ≤ e.Red full ∧ 19.4 / 2 ^ 106 ≤ e.rel full x := by
  have M : (1 : ℝ) ≤ max 1 |x| := le_max_left _ _
  have hU := U_val
  have r₀ : 0 ≤ e.Rel full ∧ 19.4 / 2 ^ 106 ≤ e.Rel full := by
    cases full
    · have := e.hLean; rw [hU] at this
      constructor <;> norm_num at this ⊢ <;> linarith
    · have := e.hFull
      constructor <;> norm_num at this ⊢ <;> linarith
  have r₁ : 0 ≤ e.Red full := by
    cases full
    · rw [e.hZero]
    · have := e.hRed; norm_num at this ⊢; linarith
  refine ⟨r₀.1, r₁, ?_⟩
  unfold DdExpSize.rel
  have : 0 ≤ e.Red full * max 1 |x| := by positivity
  linarith [r₀.2]

/-- e^a in double-double, at the pair `x` within `r·|x|` of `a`. -/
theorem gaScaleP_err (b : Build) (full : Bool) (e : DdExpSize) (t : DdTrigSize) {x : DD ℝ} {a r : ℝ} (hx : x.Ok)
    (hx' : |x.hi| ≤ 701) (r₀ : 0 ≤ r ∧ r ≤ 1 / 2 ^ 100) (h : |x.val - a| ≤ r * |x.hi|) :
    let s := b.gaScaleP (gaSetOf b full e t) (some (x, r))
    ScaleFitsP s.1 s.2 (exp a) ∧ 2 ^ (-500 : ℤ) ≤ s.2 := by
  intro s
  have hU := U_val
  have hη := η_pos
  have η₁ := η_le_tiny500
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  obtain ⟨R₀, X₀, R₁⟩ := ddRel_facts e full x.hi
  obtain ⟨T₁, T₂⟩ := e.top full
  -- the kernel, in one form for both sets
  obtain ⟨o, p, c⟩ : (b.ddExpK full x).Ok ∧ 0 < (b.ddExpK full x).hi
      ∧ |(b.ddExpK full x).val - exp x.val| ≤ 1.02 * (e.rel full x.hi * (b.ddExpK full x).hi) + η := by
    have M : (1 : ℝ) ≤ max 1 |x.hi| := le_max_left _ _
    have M' : max 1 |x.hi| ≤ 701 := max_le (by norm_num) hx'
    have pos : (0 : ℝ) < 2 ^ (-1015 : ℤ) := by positivity
    cases full
    · obtain ⟨h₁, h₂, h₃, -⟩ := leanExp_err b hx hx'
      refine ⟨h₁, pos.trans_le h₂, h₃.trans ?_⟩
      have H := (pos.trans_le h₂).le
      have := e.hLean
      have q : 2.602e-8 * U + 3.03 / 2 ^ 106 * max 1 |x.hi| ≤ 1.02 * e.rel false x.hi := by
        have m₁ : 3.03 / 2 ^ 106 * max 1 |x.hi| ≤ 3.03 / 2 ^ 106 * 701 := by gcongr
        unfold DdExpSize.rel
        rw [e.hZero, zero_mul, add_zero]
        rw [hU] at this ⊢
        norm_num at m₁ this ⊢; linarith
      calc _ ≤ 1.02 * e.rel false x.hi * (b.leanExp x).hi + η := by gcongr
        _ = _ := by rw [mul_assoc]; rfl
    · obtain ⟨h₁, h₂, h₃, -⟩ := fullExp_err b hx hx'
      refine ⟨h₁, pos.trans_le h₂, h₃.trans ?_⟩
      have H := (pos.trans_le h₂).le
      have h₄ := e.hFull; have h₅ := e.hRed
      have q : 19.41 / 2 ^ 106 + 3.03 / 2 ^ 106 * max 1 |x.hi| ≤ 1.02 * e.rel true x.hi := by
        have m₁ : 3 / 2 ^ 106 * max 1 |x.hi| ≤ e.Red true * max 1 |x.hi| := by gcongr
        unfold DdExpSize.rel
        linarith only [m₁, h₄, M]
      calc _ ≤ 1.02 * e.rel true x.hi * (b.fullExp x).hi + η := by gcongr
        _ = _ := by rw [mul_assoc]; rfl
  change s.1.Ok at o
  change 0 < s.1.hi at p
  change |s.1.val - _| ≤ 1.02 * (_ * s.1.hi) + η at c
  -- the input's move
  have a₀ := abs_nonneg x.hi
  have ra₀ : 0 ≤ r * |x.hi| := mul_nonneg r₀.1 a₀
  have ra₁ : r * |x.hi| ≤ 1 / 2 ^ 90 := by
    calc _ ≤ 1 / 2 ^ 100 * (701 : ℝ) := by gcongr; exact r₀.2
      _ ≤ _ := by norm_num
  have mv := gaExp_move (h.trans (ra₁.trans (by norm_num)))
  have sv : s.1.val ≤ 1.0001 * s.1.hi := by
    have := o.val_le; rw [hU, abs_of_pos p] at this; linarith [le_abs_self s.1.val]
  have rl : e.rel full x.hi ≤ 2e-6 := by
    unfold DdExpSize.rel
    have : e.Red full * max 1 |x.hi| ≤ 1 / 10 ^ 9 * 701 := by gcongr; exact max_le (by norm_num) hx'
    norm_num at *; linarith
  have rs : e.rel full x.hi * s.1.hi ≤ 2e-6 * s.1.hi := by gcongr
  have ex : exp x.val ≤ 1.001 * s.1.hi + 2 * η := by linarith [(abs_le.1 c).1]
  have mv' : |exp x.val - exp a| ≤ 1.022 * (s.1.hi * (r * |x.hi|)) + η := by
    refine mv.trans ?_
    calc _ ≤ 1.02 * (r * |x.hi|) * (1.001 * s.1.hi + 2 * η) := by gcongr
      _ = 1.02 * 1.001 * (s.1.hi * (r * |x.hi|)) + 2.04 * (r * |x.hi|) * η := by ring
      _ ≤ 1.02 * 1.001 * (s.1.hi * (r * |x.hi|)) + 2.04 * (1 / 2 ^ 90) * η := by gcongr
      _ ≤ _ := by have : 0 ≤ s.1.hi * (r * |x.hi|) := by positivity
                  norm_num; linarith
  -- the bound
  obtain ⟨g₁, g₂⟩ := ddExpRel_ge b e full (x := x.hi) X₀ R₀
  obtain ⟨p₁, q₁⟩ := prod_low b 32 g₂ p.le
  obtain ⟨p₂, q₂⟩ := rnd_low b (add_nonneg p₁ t₀.le)
  obtain ⟨p₃, q₃⟩ := rnd_low b (mul_nonneg p.le a₀)
  obtain ⟨p₄, q₄⟩ := prod_low b 250 p₃ r₀.1
  obtain ⟨p₅, q₅⟩ := rnd_low b (add_nonneg p₂ p₄)
  have B₁ : 2 ^ (-500 : ℤ) ≤ b.rnd (b.prod 32 (b.ddExpRel (e.Rel full) (e.Red full) x.hi) s.1.hi + 2 ^ (-500 : ℤ)) :=
    b.zpow_le_rnd (by linarith)
  have se : s.2 = b.rnd (b.rnd (b.prod 32 (b.ddExpRel (e.Rel full) (e.Red full) x.hi) s.1.hi + 2 ^ (-500 : ℤ))
      + b.prod 250 (b.rnd (s.1.hi * |x.hi|)) r) := by rw [← tiny_eq]; rfl
  have big : 2 ^ (-500 : ℤ) ≤ s.2 := by rw [se]; exact b.zpow_le_rnd (by linarith)
  refine ⟨⟨o, t₀.le.trans big, ?_⟩, big⟩
  have m₁ := mul_le_mul_of_nonneg_right g₁ p.le
  have m₂ := mul_le_mul_of_nonneg_right q₃ r₀.1
  have m₃ : η * r ≤ η := by nlinarith [r₀.2.trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)]
  have m₄ : 3 * η * s.1.hi ≤ 0.001 * (e.rel full x.hi * s.1.hi) := by
    have : 3 * η ≤ 0.001 * e.rel full x.hi := by have := η_tri; norm_num at this R₁ ⊢; linarith
    calc _ ≤ 0.001 * e.rel full x.hi * s.1.hi := by gcongr
      _ = _ := by ring
  have x₁ : 0 ≤ e.rel full x.hi * s.1.hi := by have : 0 ≤ e.rel full x.hi := le_trans (by positivity) R₁
                                               positivity
  have x₂ : 0 ≤ s.1.hi * (r * |x.hi|) := by positivity
  have low : 0.99 * (e.rel full x.hi * s.1.hi + s.1.hi * (r * |x.hi|)) + 0.99 * 2 ^ (-500 : ℤ) - 10 * η ≤ s.2 := by
    rw [se]; linarith
  have := abs_sub_le s.1.val (exp x.val) (exp a)
  linarith

/-- sin and cos of a pair, with the bound that has `δ` for the argument's own error. -/
theorem gaTrigP_fits (b : Build) (full : Bool) (e : DdExpSize) (t : DdTrigSize) {x : DD ℝ} {y δ : ℝ}
    (hx : x.Ok) (hx' : |x.hi| ≤ 2 ^ 20 + 1) (δ₀ : 0 ≤ δ) (h : |x.val - y| ≤ 1.06 * δ + 2 * η) :
    let k := gaSetOf b full e t
    let B := b.rnd (b.ddTrigBound k.Abs k.Red x.hi + δ)
    FitsP (k.trig true x) B 1 (cos y) ∧ FitsP (k.trig false x) B 1 (sin y) := by
  intro k B
  have hU := U_val
  have hη := η_pos
  have M : (1 : ℝ) ≤ max 1 |x.hi| := le_max_left _ _
  have A₀ : 0 ≤ t.Abs full := by
    cases full
    · exact le_trans (by norm_num) t.hLean
    · exact le_trans (by norm_num) t.hFull
  have bd := ddTrigBound_ge b (x := x.hi) A₀ t.hRed
  have Rm : 3.02 / 2 ^ 106 * max 1 |x.hi| ≤ t.Red * max 1 |x.hi| := by gcongr; exact t.hRed
  have kern : ∀ c : Bool, (k.trig c x).Ok ∧ |(k.trig c x).val - sin (x.val + (if c then 1 else 0) * (π / 2))|
      ≤ t.Abs full + t.Red * max 1 |x.hi| := by
    intro c
    change ((if full then b.fullTrig c x else b.leanTrig c x)).Ok
      ∧ |(if full then b.fullTrig c x else b.leanTrig c x).val - _| ≤ _
    cases full
    · obtain ⟨h₁, h₂⟩ := leanTrig_err b c hx hx'
      exact ⟨h₁, h₂.trans (add_le_add t.hLean Rm)⟩
    · obtain ⟨h₁, h₂⟩ := fullTrig_err b c hx hx'
      exact ⟨h₁, h₂.trans (add_le_add t.hFull Rm)⟩
  have g₀ : 0 ≤ t.Abs full + t.Red * max 1 |x.hi| := le_trans (abs_nonneg _) (kern true).2
  have g₁ : 3 / 2 ^ 106 ≤ t.Abs full + t.Red * max 1 |x.hi| := by
    have : 3.02 / 2 ^ 106 * 1 ≤ 3.02 / 2 ^ 106 * max 1 |x.hi| := by gcongr
    linarith only [this, Rm, A₀]
  have b₀ : 0 ≤ b.ddTrigBound (t.Abs full) t.Red x.hi := by linarith
  obtain ⟨B₀, B₁⟩ := rnd_low b (add_nonneg b₀ δ₀)
  change 0 ≤ B at B₀
  change _ ≤ B at B₁
  have fit : ∀ {c : Bool} {s s' : ℝ}, sin (x.val + (if c then 1 else 0) * (π / 2)) = s → |s| ≤ 1 → |s'| ≤ 1 →
      |s - s'| ≤ |x.val - y| → FitsP (k.trig c x) B 1 s' := by
    intro c s s' e h₁ h₂ h₃
    obtain ⟨o, near⟩ := kern c
    rw [e] at near
    have := abs_sub_le (k.trig c x).val s s'
    exact ⟨o, B₀, by norm_num, by linarith, by linarith⟩
  exact ⟨fit (by rw [ite_eq_left rfl, one_mul, sin_add_pi_div_two]) (abs_cos_le_one _) (abs_cos_le_one _)
      (abs_cos_sub_cos_le _ _),
    fit (by simp) (abs_sin_le_one _) (abs_sin_le_one _) (abs_sin_sub_sin_le _ _)⟩

set_option maxHeartbeats 1000000 in
/-- cosh and sinh of a pair from 0 up, with the bound that has `d` for the argument's own error. -/
theorem gaHypP_fits (b : Build) (full : Bool) (e : DdExpSize) (t : DdTrigSize) {x : DD ℝ} {y d : ℝ} (hx : x.Ok)
    (x₀ : 0 ≤ x.hi) (x₁ : x.hi ≤ 701) (d₀ : 0 ≤ d) (d₁ : d ≤ 1e-6) (h : |x.val - y| ≤ 1.06 * d + 2 * η) :
    let v := b.gaHypP (gaSetOf b full e t) x d
    let m := b.rnd (v.1.hi * Machine.k50)
    FitsP v.1 v.2.2 m (cosh y) ∧ FitsP v.2.1 v.2.2 m (sinh y) := by
  intro v m
  have hU := U_val
  have hη := η_pos
  have ht := η_tri
  obtain ⟨oc, ec⟩ := ddHyp_all b e full true hx x₀ x₁
  obtain ⟨os, es⟩ := ddHyp_all b e full false hx x₀ x₁
  change |_ - _| ≤ (1.0104 * e.rel full x.hi + _) * _ at ec es
  change v.1.Ok at oc
  change v.2.1.Ok at os
  change |v.1.val - cosh x.val| ≤ _ at ec
  change |v.2.1.val - sinh x.val| ≤ _ at es
  obtain ⟨R₀, X₀, R₁⟩ := ddRel_facts e full x.hi
  obtain ⟨T₁, T₂⟩ := e.top full
  have rl : e.rel full x.hi ≤ 2e-6 := by
    unfold DdExpSize.rel
    have : e.Red full * max 1 |x.hi| ≤ 1 / 10 ^ 9 * 701 := by
      gcongr; exact max_le (by norm_num) (by rw [abs_of_nonneg x₀]; exact x₁)
    norm_num at *; linarith
  set ρ := e.rel full x.hi with hρ
  have C₁ := one_le_cosh x.val
  have C₀ : 0 ≤ cosh x.val := by linarith
  have rC : ρ * cosh x.val ≤ 2e-6 * cosh x.val := by gcongr
  obtain ⟨mc, ms⟩ := gaHyp_move (h.trans (by norm_num at ht; linarith))
  have dv : |x.val - y| * cosh x.val ≤ (1.06 * d + 2 * η) * cosh x.val := by gcongr
  have dC : d * cosh x.val ≤ 1e-6 * cosh x.val := by gcongr
  have ηC : η * cosh x.val ≤ 1e-9 / 2 ^ 106 * cosh x.val := by gcongr; norm_num at ht ⊢; linarith
  -- C's high part against cosh
  have c₁ := abs_le.1 ec
  have vv := oc.val_le; have vh := oc.hi_le
  rw [hU] at vv vh
  have U₂ : 24.5 / 2 ^ 106 * cosh x.val ≤ 1e-20 * cosh x.val := by gcongr; norm_num
  have v₀ : 0.999 * cosh x.val ≤ v.1.val := by linarith [c₁.1]
  have vp : 0 < v.1.val := by linarith
  rw [abs_of_pos vp] at vv vh
  have hp : 0 < v.1.hi := by
    by_contra n
    push Not at n
    have := abs_le.1 (oc.hi_near)
    rw [hU, abs_of_pos vp] at this
    linarith [this.1]
  rw [abs_of_pos hp] at vv vh
  have up : cosh x.val ≤ 1.00001 * v.1.hi := by linarith [c₁.1]
  -- the bound
  obtain ⟨g₁, g₂⟩ := ddExpRel_ge b e full (x := x.hi) X₀ R₀
  change 0.99999 * ρ - _ ≤ _ at g₁
  have u₀ : (0 : ℝ) ≤ 20 * Machine.uu := by unfold Machine.uu; positivity
  have uV : (20 * Machine.uu : ℝ) = 20 / 2 ^ 106 := by unfold Machine.uu; ring
  obtain ⟨p₁, q₁⟩ := rnd_low b (add_nonneg g₂ u₀)
  obtain ⟨p₂, q₂⟩ := rnd_low b (mul_nonneg p₁ hp.le)
  obtain ⟨p₃, q₃⟩ := prod_low b 251 p₂ (by linarith [k40_ge] : (0 : ℝ) ≤ Machine.k40)
  obtain ⟨p₄, q₄⟩ := prod_low b 252 hp.le d₀
  obtain ⟨p₅, q₅⟩ := rnd_low b (add_nonneg p₃ p₄)
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  obtain ⟨p₆, q₆⟩ := rnd_low b (add_nonneg p₅ t₀.le)
  have se : v.2.2 = b.rnd (b.rnd (b.prod 251 (b.rnd (b.rnd (b.ddExpRel (e.Rel full) (e.Red full) x.hi + 20 * Machine.uu)
    * v.1.hi))
      Machine.k40 + b.prod 252 v.1.hi d) + 2 ^ (-500 : ℤ)) := by rw [← tiny_eq]; rfl
  have m₁ := mul_le_mul_of_nonneg_left k40_ge p₂
  have g₃ : 0.9999 * (ρ + 20 / 2 ^ 106) ≤ b.rnd (b.ddExpRel (e.Rel full) (e.Red full) x.hi + 20 * Machine.uu) := by
    rw [uV] at q₁ ⊢
    norm_num at ht q₁ R₁ ⊢; linarith
  have m₂ := mul_le_mul_of_nonneg_right g₃ hp.le
  have ρh : 0 ≤ ρ * v.1.hi := by have : 0 ≤ ρ := le_trans (by positivity) R₁
                                 positivity
  have dh : 0 ≤ v.1.hi * d := by positivity
  have η₂ : η ≤ 1e-9 / 2 ^ 106 * v.1.hi := by
    have : 1e-9 / 2 ^ 106 * 0.9 ≤ 1e-9 / 2 ^ 106 * v.1.hi := by gcongr; linarith
    norm_num at ht ⊢
    linarith only [ht, this]
  have low : 0.999 * (ρ * v.1.hi + 20 / 2 ^ 106 * v.1.hi + v.1.hi * d) ≤ v.2.2 := by
    rw [se]
    linarith only [q₆, q₅, q₄, q₃, q₂, m₁, m₂, ρh, dh, η₂, hp, hη, t₀, p₁, p₂]
  have B₀ : 0 ≤ v.2.2 := by rw [se]; exact p₆
  have m₀ : 0 ≤ m := b.rnd_nonneg (by have := k50_ge.1; positivity)
  have mv : v.1.hi ≤ m := by
    have : v.1.hi = b.rnd v.1.hi := (b.rnd_eq oc.hi).symm
    rw [this]; exact b.rnd_mono (by nlinarith [k50_ge.1])
  -- both errors, in units of C's high part
  have e₁ : ρ * cosh x.val ≤ 1.00001 * (ρ * v.1.hi) := by
    have : 0 ≤ ρ := le_trans (by positivity) R₁
    calc _ ≤ ρ * (1.00001 * v.1.hi) := by gcongr
      _ = _ := by ring
  have e₂ : d * cosh x.val ≤ 1.00001 * (v.1.hi * d) := by
    calc _ ≤ d * (1.00001 * v.1.hi) := by gcongr
      _ = _ := by ring
  have tot : (1.0104 * ρ + 24.5 / 2 ^ 106) * cosh x.val + 1.02 * |x.val - y| * cosh x.val ≤ 1.29 * v.2.2 := by
    linarith only [low, e₁, e₂, dv, ηC, up, ρh, dh, hp, C₀]
  have close : |v.1.val - cosh y| ≤ 1.29 * v.2.2 := by
    have := abs_sub_le v.1.val (cosh x.val) (cosh y); linarith
  have cy : cosh y ≤ 1.0001 * m + 1.29 * v.2.2 := by linarith [(abs_le.1 close).1]
  refine ⟨⟨oc, B₀, m₀, by linarith, ?_⟩, ⟨os, B₀, m₀, ?_, ?_⟩⟩
  · rw [abs_of_pos (cosh_pos y)]; linarith
  · have := abs_sub_le v.2.1.val (sinh x.val) (sinh y); linarith
  · have : |sinh y| ≤ cosh y := by rw [abs_sinh]; exact (sinh_lt_cosh _).le.trans_eq (cosh_abs y)
    linarith

end Libq

end
