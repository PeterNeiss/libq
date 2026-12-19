module

public import Libq.CbrtNewton
public import Libq.SqrtCall

/-!
# cbrt stores the same result in every build

A call of `math::cbrt`, with the kernels of both tiers and the integer path: no open hypothesis.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The double-double attempts -/

/-- What an inexact input adds on the double-double tier for a value as large as x itself, relatively, from below. -/
theorem ddSlope_ge (b : Build) (rd : DdReading) {B X V : ℝ} (X₀ : X ≠ 0) (h₁ : 2 ^ (-900 : ℤ) ≤ |V / X|)
    (h₂ : |V / X| ≤ 2 ^ (300 : ℤ)) (hB : 2 ^ (-760 : ℤ) ≤ B) :
    0.99 * (B + ((rd.rel : ℚ) : ℝ) * (0.9999 * |V|)) ≤ b.ddInputBound rd B X |b.rnd (V / X)| := by
  have hU := U_val
  have hη := η_pos
  have n := b.rnd_err_normal (x := V / X) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h₁)
  have up : |b.rnd (V / X)| ≤ |V / X| + |b.rnd (V / X) - V / X| := by
    calc |b.rnd (V / X)| = |V / X + (b.rnd (V / X) - V / X)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have lo : |V / X| ≤ |b.rnd (V / X)| + |b.rnd (V / X) - V / X| := by
    calc |V / X| = |b.rnd (V / X) - (b.rnd (V / X) - V / X)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  set s := |b.rnd (V / X)|
  have s₀ : 0 ≤ s := abs_nonneg _
  have q₀ := abs_nonneg (V / X)
  have s₁ : 0.9999 * |V / X| ≤ s := by rw [hU] at n; linarith
  have s₂ : s ≤ 2 * |V / X| := by rw [hU] at n; linarith
  have VX : |X| * |V / X| = |V| := by rw [← abs_mul]; congr 1; field_simp
  have small : 500 * η * (1 + s) ≤ B := by
    have one : (1 : ℝ) ≤ 2 ^ (300 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have e : 2 ^ (12 : ℤ) * η * 2 ^ (300 : ℤ) = (2 : ℝ) ^ (-763 : ℤ) := by
      unfold η; rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
    have f : (2 : ℝ) ^ (12 : ℤ) = 4096 := by norm_num
    rw [f] at e
    have big : 500 * η * (1 + s) ≤ 4096 * η * 2 ^ (300 : ℤ) := by
      generalize (2 : ℝ) ^ (300 : ℤ) = P at *
      calc 500 * η * (1 + s) ≤ 500 * η * (3 * P) := by gcongr; linarith
        _ ≤ 4096 * η * P := by
          have : 0 ≤ η * P := by positivity
          linarith
    calc 500 * η * (1 + s) ≤ 4096 * η * 2 ^ (300 : ℤ) := big
      _ = 2 ^ (-763 : ℤ) := e
      _ ≤ 2 ^ (-760 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ B := hB
  have g := ddInputBound_ge b rd (x := X) s₀ small
  refine le_trans ?_ g
  have ρ₀ : (0 : ℝ) ≤ ((rd.rel : ℚ) : ℝ) := by rcases rd.rel_cases with h | h <;> rw [h] <;> norm_num
  have : ((rd.rel : ℚ) : ℝ) * (0.9999 * |V|) ≤ ((rd.rel : ℚ) : ℝ) * |X| * s := by
    rw [← VX]
    calc _ = ((rd.rel : ℚ) : ℝ) * |X| * (0.9999 * |V / X|) := by ring
      _ ≤ _ := by gcongr
  gcongr

/-- The relative bounds of the two kernels, for the lean one (`false`) and the full one. -/
structure DdCbrtSize where
  Rel : Bool → ℝ
  hLean : 2.12e-5 * U ≤ Rel false
  hFull : 7 / 2 ^ 106 ≤ Rel true

noncomputable def ddCbrtValue (b : Build) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  if full then b.fullCbrt (b.ddRead x rd) else b.leanCbrt (b.ddRead x rd)
noncomputable def ddCbrtBound (b : Build) (size : DdCbrtSize) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead (x : ℝ) rd
  let v := ddCbrtValue b x rd full
  b.ddInputBound rd (b.ddRootBound (size.Rel full) |v.hi|) X.hi |if X.hi = 0 then 0 else b.rnd (v.hi / X.hi)|

/-- Roots of the same sign, the argument's relative error a third as large. -/
theorem cbrt_rel {s t ε : ℝ} (t₀ : t ≠ 0) (h : |s - t| ≤ ε * |t|) (hε : ε ≤ 1 / 1000) : |cbrt s - cbrt t| ≤ 0.34 * ε * |cbrt t| := by
  have T : 0 < |t| := abs_pos.2 t₀
  have ε₀ : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) T
  set a := cbrt s
  set c := cbrt t
  have ca : a ^ 3 = s := cbrt_cube s
  have cc : c ^ 3 = t := cbrt_cube t
  have c₀ : c ≠ 0 := fun h => t₀ (by rw [← cc, h]; norm_num)
  set r := a / c with hr
  have ar : a = r * c := by rw [hr]; field_simp
  have h₁ : |r ^ 3 - 1| ≤ ε := by
    have : s - t = (r ^ 3 - 1) * t := by rw [← ca, ← cc, ar]; ring
    rw [this, abs_mul] at h
    exact le_of_mul_le_mul_right h T
  have h₂ := abs_le.1 h₁
  have r₁ : 0.999 ≤ r := cube_le (by norm_num at *; linarith)
  have e : (r - 1) * (r ^ 2 + r + 1) = r ^ 3 - 1 := by ring
  have p : 2.99 ≤ r ^ 2 + r + 1 := by nlinarith
  have h₃ : |r - 1| * 2.99 ≤ ε := by
    calc _ ≤ |r - 1| * (r ^ 2 + r + 1) := by gcongr
      _ = |r ^ 3 - 1| := by rw [← e, abs_mul, abs_of_pos (by linarith : 0 < r ^ 2 + r + 1)]
      _ ≤ ε := h₁
  have h₄ : |r - 1| ≤ 0.34 * ε := by linarith
  calc |a - c| = |r - 1| * |c| := by rw [ar, ← abs_mul]; congr 1; ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- **cbrt's double-double attempts keep their bound**, at 0 and from 2^-256 to 2^400 in magnitude. -/
theorem ddCbrt_result (b : Build) (size : DdCbrtSize) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 400)
    {rd : DdReading} (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddCbrtValue b x rd full) (ddCbrtBound b size x rd full) (cbrt x) := by
  have hη := η_pos
  have hU := U_val
  have U₀ := U_pos
  have R₀ : 7 / 2 ^ 106 ≤ size.Rel full := by
    cases full
    · have := size.hLean; rw [hU] at this; norm_num at this ⊢; linarith
    · exact size.hFull
  unfold ddCbrtBound
  dsimp only
  rcases x₀ with rfl | x₀
  · -- at 0 every step is exact
    have z := ddRead_zero b hrd
    have v₀ : ddCbrtValue b 0 rd full = ⟨0, 0⟩ := by
      unfold ddCbrtValue Machine.fullCbrt Machine.leanCbrt
      cases full <;> simp only [z, ite_true, ite_false, Bool.false_eq_true]
    rw [v₀, z, ite_eq_left rfl, abs_zero]
    have g := ddRootBound_ge b R₀ le_rfl
    rw [mul_zero, mul_zero, zero_add] at g
    have g' := ddInputBound_ge b rd (x := 0) (slope := 0) (bound := b.ddRootBound (size.Rel full) 0) le_rfl (by linarith)
    simp only [mul_zero, abs_zero, add_zero] at g'
    refine ⟨.inl ⟨isDouble_zero, isDouble_zero, by simp⟩, by linarith, ?_⟩
    rw [Rat.cast_zero, cbrt_zero]; simp [DD.val]; linarith
  obtain ⟨o, r₂, r₃⟩ := ddRead_near b hrd
  have xp : 0 < |(x : ℝ)| := lt_of_lt_of_le (by positivity) x₀
  unfold ddCbrtValue
  set X := b.ddRead (x : ℝ) rd
  -- the sizes of what is read
  have hv := o.val_le
  have hn := o.hi_near
  have hl := o.hi_le
  have Xv : |X.val| ≤ 1.0001 * |(x : ℝ)| ∧ 0.9999 * |(x : ℝ)| ≤ |X.val| := by
    have a := abs_le.1 ((abs_abs_sub_abs_le_abs_sub X.val (x : ℝ)).trans r₃)
    norm_num at a; constructor <;> linarith [a.1, a.2]
  have Xh : |X.hi| ≤ 1.0002 * |(x : ℝ)| ∧ 0.9998 * |(x : ℝ)| ≤ |X.hi| := by
    rw [hU] at hv hl; constructor <;> linarith [Xv.1, Xv.2]
  have X₁ : 2 ^ (-257 : ℤ) ≤ |X.hi| := by
    have e : (2 : ℝ) ^ (-256 : ℤ) = 1 / 2 ^ 256 := by rw [zpow_neg, one_div]; rfl
    have h : (2 : ℝ) ^ (-256 : ℤ) = 2 ^ (-257 : ℤ) * 2 := by
      rw [show (-256 : ℤ) = -257 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    rw [← e, h] at x₀
    have p : (0 : ℝ) < 2 ^ (-257 : ℤ) := by positivity
    calc (2 : ℝ) ^ (-257 : ℤ) ≤ 0.9998 * (2 ^ (-257 : ℤ) * 2) := by linarith
      _ ≤ 0.9998 * |(x : ℝ)| := by gcongr
      _ ≤ _ := Xh.2
  have X₂ : |X.hi| ≤ 2 ^ (401 : ℤ) := by
    have h : (2 : ℝ) ^ (401 : ℤ) = 2 ^ 400 * 2 := by
      rw [show (401 : ℤ) = 400 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; rfl
    have p : (0 : ℝ) < 2 ^ 400 := by positivity
    rw [h]
    calc |X.hi| ≤ 1.0002 * |(x : ℝ)| := Xh.1
      _ ≤ 1.0002 * 2 ^ 400 := by gcongr
      _ ≤ _ := by rw [mul_comm]; gcongr; norm_num
  have Xp : 0 < |X.hi| := lt_of_lt_of_le (by positivity) X₁
  have X₀ := abs_pos.1 Xp
  have lo₁ : (2 : ℝ) ^ (-700 : ℤ) ≤ |X.hi| := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans X₁
  have hi₁ : |X.hi| ≤ 2 ^ (700 : ℤ) := X₂.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  -- either kernel
  have kernel : (if full then b.fullCbrt X else b.leanCbrt X).Ok
      ∧ |(if full then b.fullCbrt X else b.leanCbrt X).val - cbrt X.val|
        ≤ 1.0001 * size.Rel full * |(if full then b.fullCbrt X else b.leanCbrt X).hi|
      ∧ |(if full then b.fullCbrt X else b.leanCbrt X).val - cbrt X.val|
        ≤ 1 / 1000 * |(if full then b.fullCbrt X else b.leanCbrt X).hi|
      ∧ 2 ^ (-301 : ℤ) ≤ |(if full then b.fullCbrt X else b.leanCbrt X).hi| := by
    cases full <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · obtain ⟨k₁, k₂, k₃⟩ := leanCbrt_err b o lo₁ hi₁
      refine ⟨k₁, k₂.trans ?_, k₂.trans ?_, (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans k₃⟩
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); linarith only [size.hLean, U₀]
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); rw [hU]; norm_num
    · obtain ⟨k₁, k₂, k₃⟩ := fullCbrt_err b o lo₁ hi₁
      refine ⟨k₁, k₂.trans ?_, k₂.trans ?_, k₃⟩
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have := size.hFull; rw [UU_val]; norm_num at this ⊢; linarith only [this]
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); rw [hU]; norm_num
  obtain ⟨k₁, k₂, k₃, k₄⟩ := kernel
  set V := if full then b.fullCbrt X else b.leanCbrt X
  rw [ite_eq_right X₀]
  have Vp : 0 < |V.hi| := lt_of_lt_of_le (by positivity) k₄
  have vv := k₁.val_le
  have vh := k₁.hi_le
  have c₁ : |cbrt X.val| ≤ 1.002 * |V.hi| := by
    have : |cbrt X.val| ≤ |V.val| + |V.val - cbrt X.val| := by
      calc |cbrt X.val| = |V.val - (V.val - cbrt X.val)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [hU] at vv; linarith
  have c₂ : |V.hi| ≤ 1.002 * |cbrt X.val| := by
    have : |V.val| ≤ |cbrt X.val| + |V.val - cbrt X.val| := by
      calc |V.val| = |cbrt X.val + (V.val - cbrt X.val)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at vh; linarith
  -- the slope stays within the doubles
  have c₃ : |cbrt X.val| ≤ 1 + |X.val| := by
    rw [cbrt_abs]
    refine cube_le ?_
    rw [cbrt_cube]
    have := abs_nonneg X.val
    nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this]
  have q₂ : |V.hi / X.hi| ≤ 2 ^ (300 : ℤ) := by
    rw [abs_div, div_le_iff₀ Xp]
    have one : (1 : ℝ) ≤ 2 ^ (40 : ℤ) * |X.hi| * 2 ^ (257 : ℤ) := by
      have e : (2 : ℝ) ^ (-257 : ℤ) * 2 ^ (257 : ℤ) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
      have f : (1 : ℝ) ≤ 2 ^ (40 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      calc (1 : ℝ) = 1 * (2 ^ (-257 : ℤ) * 2 ^ (257 : ℤ)) := by rw [e, one_mul]
        _ ≤ 2 ^ (40 : ℤ) * (|X.hi| * 2 ^ (257 : ℤ)) := by gcongr
        _ = _ := by ring
    have e : (2 : ℝ) ^ (300 : ℤ) = 8 * (2 ^ (40 : ℤ) * 2 ^ (257 : ℤ)) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
    have g : (1 : ℝ) ≤ 2 ^ (40 : ℤ) * 2 ^ (257 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact one_le_zpow₀ (by norm_num) (by norm_num)
    have h : 1 * |X.hi| ≤ 2 ^ (40 : ℤ) * 2 ^ (257 : ℤ) * |X.hi| := by gcongr
    rw [e]
    have i : |X.val| ≤ 1.001 * |X.hi| := by rw [hU] at hv; linarith
    have j : (2 : ℝ) ^ (40 : ℤ) * |X.hi| * 2 ^ (257 : ℤ) = 2 ^ (40 : ℤ) * 2 ^ (257 : ℤ) * |X.hi| := by ring
    rw [j] at one
    rw [mul_assoc]
    generalize (2 : ℝ) ^ (40 : ℤ) * 2 ^ (257 : ℤ) * |X.hi| = W at *
    linarith only [c₂, c₃, i, h, one]
  have q₁ : 2 ^ (-900 : ℤ) ≤ |V.hi / X.hi| := by
    rw [abs_div, le_div_iff₀ Xp]
    calc (2 : ℝ) ^ (-900 : ℤ) * |X.hi| ≤ 2 ^ (-900 : ℤ) * 2 ^ (401 : ℤ) := by gcongr
      _ = 2 ^ (-499 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 2 ^ (-301 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := k₄
  have g := ddRootBound_ge b R₀ Vp.le
  have rV : 7 / 2 ^ 106 * |V.hi| ≤ size.Rel full * |V.hi| := by gcongr
  have big : 2 ^ (-760 : ℤ) ≤ b.ddRootBound (size.Rel full) |V.hi| := by
    have e : (2 : ℝ) ^ (-760 : ℤ) ≤ 2 ^ (-106 : ℤ) * 2 ^ (-301 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have f : (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 := by rw [zpow_neg, one_div]; rfl
    have h : (2 : ℝ) ^ (-106 : ℤ) * 2 ^ (-301 : ℤ) ≤ 1 / 2 ^ 106 * |V.hi| := by rw [f]; gcongr
    refine (e.trans h).trans ?_
    norm_num at rV ⊢; linarith
  have total := ddSlope_ge b rd X₀ q₁ q₂ big
  -- the input's rounding
  have ρ₀ : (0 : ℝ) ≤ ((rd.rel : ℚ) : ℝ) ∧ ((rd.rel : ℚ) : ℝ) ≤ 1 / 2 ^ 100 := by
    rcases rd.rel_cases with h | h <;> rw [h] <;> constructor <;> norm_num
  set ρ := ((rd.rel : ℚ) : ℝ)
  have Xv₀ : X.val ≠ 0 := abs_pos.1 (by linarith [Xv.2] : 0 < |X.val|)
  have mv := cbrt_rel (s := (x : ℝ)) (t := X.val) (ε := 1.001 * ρ) Xv₀ (by
    rw [abs_sub_comm]
    calc _ ≤ ρ * |X.hi| := r₂
      _ ≤ ρ * (1.001 * |X.val|) := by gcongr; exacts [ρ₀.1, by rw [hU] at hl; linarith [abs_nonneg X.val]]
      _ = _ := by ring) (by have := ρ₀.2; norm_num at this ⊢; linarith)
  have ρV : 0 ≤ ρ * |V.hi| := mul_nonneg ρ₀.1 Vp.le
  have mv' : |cbrt (x : ℝ) - cbrt X.val| ≤ 0.35 * (ρ * |V.hi|) := by
    refine mv.trans ?_
    calc _ ≤ 0.34 * (1.001 * ρ) * (1.002 * |V.hi|) := by gcongr; have := ρ₀.1; positivity
      _ = 0.34102068 * (ρ * |V.hi|) := by ring
      _ ≤ _ := by gcongr; norm_num
  have RV : 0 ≤ size.Rel full * |V.hi| := le_trans (by positivity) rV
  refine ⟨k₁, by linarith, ?_⟩
  calc |V.val - cbrt x| = |(V.val - cbrt X.val) - (cbrt x - cbrt X.val)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

/-! ## The call -/

/-- The call `cbrt(x)`, whose grid has `bits` bits. -/
noncomputable def cbrtCall (x : ℚ) (bits W : ℕ) (quick : ℕ → Quick) : Call where
  y := cbrt x
  exact := cbrtExact x
  steps := steps (cbrtCore x) quick (precisions W (3 * bits - 76))

theorem cbrtExact_zero : cbrtExact 0 = some 0 := by
  have z : iroot 3 0 = 0 := by unfold iroot; rfl
  unfold cbrtExact; simp [z]

/-- **cbrt stores the same result in every build**, for `x` 0 or from 2^-256 to 2^400 in magnitude, and on the double tier
from 2^-64 to 2^64. The tiers are as in `trig_determinism`. -/
theorem cbrt_determinism {o : Out} {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 400)
    {bits W : ℕ} (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : PowSize) {rd : Reading}
    (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|) ∧ |(x : ℝ)| ≤ 2 ^ 64)
    {dd : Bool} (ddSize : DdCbrtSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (cbrtCall x bits W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (cbrtFpValue b size x rd) (cbrtFpBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, (b.ddTry o false lo hi margin (ddCbrtValue b x ddRd full) (ddCbrtBound b ddSize x ddRd full)).bind
          (o.finish false) = some s))
    (b₁ b₂ : Build) : (cbrtCall x bits W quick).result o fast b₁ = (cbrtCall x bits W quick).result o fast b₂ := by
  have exact_eq : ∀ r, (cbrtCall x bits W quick).exact = some r → (cbrtCall x bits W quick).y = r := fun r h => cbrtExact_spec h
  have core : ∀ V, (cbrtCore x V).Holds (cbrt x) ∧ (cbrtCore x V).error = 1 ∧ (cbrtCore x V).scale = (V + 2 : ℕ) :=
    fun V => ⟨cbrtCore_holds x V, rfl, rfl⟩
  rcases eq_or_ne x 0 with rfl | xn
  · -- at 0 the double tier's answer is the exact one
    have ex : (cbrtCall 0 bits W quick).exact = some 0 := cbrtExact_zero
    refine rootLike_determinism (c := cbrtCall 0 bits W quick) rfl hW hf' core exact_eq hq (dbl := false)
      (by simp) (by simp) (value := fun _ => 0) (bound := fun _ => 0) (by simp) (dd := dd) (fun h => (hdd h).1)
      (ddv := fun b => ddCbrtValue b 0 ddRd) (ddb := fun b => ddCbrtBound b ddSize 0 ddRd)
      (fun h b full => ddCbrt_result b ddSize x₀ x₁ (hdd h).2 full) (fun b s h => ?_) b₁ b₂
    rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, h⟩
    · exact .inl h
    · left
      obtain ⟨ho, hrd, -, -⟩ := hdbl hb
      have X₀ : rd.double b 0 = 0 := (reading_size b hrd (.inl rfl)).resolve_right (fun h => by
        obtain ⟨-, n, r₀, r₁⟩ := reading_near b hrd
        rw [Rat.cast_zero, sub_zero] at n
        have : ((rd.rel : ℚ) : ℝ) * |rd.double b 0| ≤ 1 / 2 ^ 50 * |rd.double b 0| := by gcongr
        norm_num at this h; linarith)
      have v₀ : cbrtFpValue b size 0 rd = 0 := by unfold cbrtFpValue Machine.cbrtValue; rw [X₀, ite_eq_left rfl]
      have B₀ : cbrtFpBound b size 0 rd = 0 := by
        unfold cbrtFpBound Machine.cbrtBound; dsimp only; rw [v₀, X₀, ite_eq_left rfl, ite_eq_left rfl]
        cases rd <;> simp [Machine.fpInputBound, Machine.prod, b.rnd_eq isDouble_zero]
      rw [v₀, B₀] at h
      obtain ⟨j, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      have j₀ := fpDecide_zero b h₁
      refine ⟨0, ?_⟩
      have r : round o.mode (o.index ((0 : ℚ) : ℝ)) = 0 := by
        rw [Rat.cast_zero, o.index_eq, zero_mul]; exact_mod_cast round_int o.mode 0
      unfold Call.tableEntry
      rw [ex]
      dsimp only
      have fin := o.finish_sound (inRange := false) (s := s) (y := ((0 : ℚ) : ℝ)) (by simp) (by rw [r, ← j₀]; exact h₂)
      exact congrArg some fin.symm
    · exact .inr (.inr ⟨hb, h⟩)
  refine rootLike_determinism (c := cbrtCall x bits W quick) rfl hW hf' core exact_eq hq (dbl := dbl)
    (fun h => (hdbl h).1) (fun h _ => ?_) (value := fun b => cbrtFpValue b size x rd) (bound := fun b => cbrtFpBound b size x rd)
    (fun h b => ?_) (dd := dd) (fun h => (hdd h).1) (ddv := fun b => ddCbrtValue b x ddRd)
    (ddb := fun b => ddCbrtBound b ddSize x ddRd) (fun h b full => ddCbrt_result b ddSize x₀ x₁ (hdd h).2 full) hf b₁ b₂
  · change 1 / 2 ^ 64 ≤ |cbrt (x : ℝ)|
    rw [cbrt_abs]
    have := (hdbl h).2.2.1.resolve_left xn
    refine cube_le ?_
    rw [cbrt_cube]; exact le_trans (by norm_num) this
  · obtain ⟨-, hrd, a, c⟩ := hdbl h
    exact cbrt_kernel b size hrd (a.resolve_left xn) c

end Libq
