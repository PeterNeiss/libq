module

public import Libq.GaExpPairMany

/-!
# exp of a multivector in double-double: each part within its bound

From the kernels of both sets to the parts, up to `DdResult`, what `dd_decide` asks for, and what the tier decides.
-/

@[expose] public section

namespace Libq
open Finset Real

/-- **`times_e`** on pairs, and the size that `dd_pass` takes for the product. -/
theorem gaPairTimes_fits (b : Build) {v : GaSharedDD ℝ} {T t B m : ℝ} {w : DD ℝ} (e : ScaleFitsP v.E v.bE T)
    (h : FitsP w B m t) {scaled : Bool} (hs : scaled = false → T = 1) (hs' : scaled = true → 2 ^ (-500 : ℤ) ≤ v.bE) :
    let r := b.gaPairTimes scaled v w B m
    FitsPE r.1 r.2 (if scaled then b.rnd (b.rnd (b.gaPairE v * m) * Machine.k50) else m) (T * t) := by
  intro r
  have hU := U_val
  have hη := η_pos
  cases scaled with
  | false => rw [hs rfl, one_mul]; exact h.done
  | true =>
    obtain ⟨ow, B₀, m₀, c, mo⟩ := h
    obtain ⟨oE, bE₀, ec⟩ := e
    -- aE
    have k₅ : (1 : ℝ) ≤ Machine.k50 ∧ (Machine.k50 : ℝ) ≤ 1.000001 := by unfold Machine.k50; norm_num
    have Eh := abs_nonneg v.E.hi
    set A := b.gaPairE v with hA
    have A₀ : 0 ≤ A := b.rnd_nonneg (by have := k₅.1; positivity)
    have A₁ : |v.E.hi| ≤ A := by
      have : |v.E.hi| = b.rnd |v.E.hi| := (b.rnd_eq oE.hi.abs).symm
      rw [this]; exact b.rnd_mono (by nlinarith [k₅.1])
    have Ev : |v.E.val| ≤ 1.000001 * A := by
      have := oE.val_le; rw [hU] at this; linarith
    have x₁ := mul_nonneg A₀ B₀
    have x₂ := mul_nonneg m₀ bE₀
    have x₃ := mul_nonneg bE₀ B₀
    have x₄ := mul_nonneg A₀ m₀
    have u₀ : (0 : ℝ) ≤ 8 * Machine.uu := by unfold Machine.uu; positivity
    have k₀ : (0 : ℝ) ≤ Machine.k50 := by linarith [k₅.1]
    have low : 0 ≤ r.2 ∧ 0.99999 * (A * B + m * v.bE + v.bE * B + 8 * (U * U) * (A * m)) - 10 * η ≤ r.2 := by
      change 0 ≤ b.rnd _ ∧ _ ≤ b.rnd _
      obtain ⟨p₁, q₁⟩ := prod_low b 258 A₀ B₀
      obtain ⟨p₂, q₂⟩ := prod_low b 259 m₀ bE₀
      obtain ⟨p₃, q₃⟩ := prod_low b 260 bE₀ B₀
      obtain ⟨p₄, q₄⟩ := rnd_low b (mul_nonneg u₀ A₀)
      obtain ⟨p₅, q₅⟩ := rnd_low b (mul_nonneg p₄ m₀)
      obtain ⟨p₆, q₆⟩ := prod_low b 261 p₅ k₀
      obtain ⟨p₇, q₇⟩ := rnd_low b (add_nonneg p₁ p₂)
      obtain ⟨p₈, q₈⟩ := rnd_low b (add_nonneg p₇ p₃)
      obtain ⟨p₉, q₉⟩ := rnd_low b (add_nonneg p₈ p₆)
      have m₁ := mul_le_mul_of_nonneg_right q₄ m₀
      have m₂ := mul_le_mul_of_nonneg_left k₅.1 p₅
      have m₃ : 1000000 * η * m ≤ m * v.bE := by
        have := hs' rfl
        have := η_le_tiny500
        have : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
        have : (1000000 : ℝ) * η ≤ v.bE := by linarith
        nlinarith
      rw [uu_eq] at *
      have x₄' : 0 ≤ U * U * (A * m) := by have := U_pos; positivity
      refine ⟨p₉, ?_⟩
      clear hU
      linarith
    obtain ⟨M₀, M₁⟩ : 0 ≤ b.rnd (b.rnd (A * m) * Machine.k50)
      ∧ 0.99999 * (A * m) - 3 * η ≤ b.rnd (b.rnd (A * m) * Machine.k50) := by
      obtain ⟨p₁, q₁⟩ := rnd_low b x₄
      obtain ⟨p₂, q₂⟩ := rnd_low b (mul_nonneg p₁ k₀)
      have := mul_le_mul_of_nonneg_left k₅.1 p₁
      exact ⟨p₂, by linarith⟩
    obtain ⟨r₁, r₂⟩ := b.ddMul_err oE ow
    -- the product's own error
    have wv : |w.val| ≤ 1.001 * m + 2.6 * B := by have := abs_left_le w.val t; linarith
    have wh : |w.hi| ≤ 1.0011 * m + 2.61 * B := by have := ow.hi_le; rw [hU] at this; linarith
    have UU₁ : U * U ≤ 1e-31 := by rw [hU]; norm_num
    have UU₀ : 0 ≤ U * U := by have := U_pos; positivity
    have a₁ : 8.02 * (U * U) * (|v.E.hi| * |w.hi|) ≤ 8.03 * (U * U * (A * m)) + 1e-9 * (A * B) := by
      have : |v.E.hi| * |w.hi| ≤ A * (1.0011 * m + 2.61 * B) := by gcongr
      calc _ ≤ 8.02 * (U * U) * (A * (1.0011 * m + 2.61 * B)) := by gcongr
        _ = 8.02 * 1.0011 * (U * U * (A * m)) + 8.02 * 2.61 * (U * U) * (A * B) := by ring
        _ ≤ 8.02 * 1.0011 * (U * U * (A * m)) + 8.02 * 2.61 * 1e-31 * (A * B) := by gcongr
        _ ≤ _ := by have : 0 ≤ U * U * (A * m) := by positivity
                    linarith
    have a₂ : |v.E.val * (w.val - t)| ≤ 1.000001 * A * (1.3 * B) := abs_mul_le Ev c
    have a₃ : |(v.E.val - T) * t| ≤ 1.06 * v.bE * (1.001 * m + 1.3 * B) := abs_mul_le ec mo
    have a₄ : |v.E.val * t| ≤ 1.000001 * A * (1.001 * m + 1.3 * B) := abs_mul_le Ev mo
    have x₄' : 0 ≤ U * U * (A * m) := by positivity
    refine ⟨r₁, low.1, by simpa using M₀, ?_, ?_⟩
    · rw [show r.1.val - T * t = (r.1.val - v.E.val * w.val) + v.E.val * (w.val - t) + (v.E.val - T) * t by ring]
      refine (abs_add_three _ _ _).trans ?_
      change |r.1.val - _| ≤ _ at r₂
      linarith [low.2]
    · simp only [ite_true]
      rw [show T * t = v.E.val * t - (v.E.val - T) * t by ring]
      refine (abs_sub _ _).trans ?_
      linarith [low.2]

/-- `dd_pass`'s last step: twice the bound, for the decision. -/
theorem result_of_fits (b : Build) {v : DD ℝ} {B y : ℝ} (o : v.Ok) (B₀ : 0 ≤ B)
    (c : |v.val - y| ≤ 2.35 * B + 2 ^ (-600 : ℤ)) :
    DdResult v (b.gaPairFinal B) y := by
  have t₂ : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 1000 * 2 ^ (-500 : ℤ) := by
    have : (2 : ℝ) ^ (-600 : ℤ) = 2 ^ (-100 : ℤ) * 2 ^ (-500 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [this]; gcongr; norm_num
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have η₁ := η_le_tiny500
  have k₄ : (1 : ℝ) ≤ Machine.k40 := by unfold Machine.k40; norm_num
  obtain ⟨p₁, q₁⟩ := prod_low b 267 (by linarith : 0 ≤ 2 * B) (by linarith : (0 : ℝ) ≤ Machine.k40)
  obtain ⟨p₂, q₂⟩ := rnd_low b (add_nonneg p₁ t₀.le)
  have := mul_le_mul_of_nonneg_left k₄ (by linarith : 0 ≤ 2 * B)
  unfold Machine.gaPairFinal
  rw [tiny_eq]
  exact ⟨.inl o, p₂, by linarith⟩

theorem FitsPE.result {w : DD ℝ} {B m t : ℝ} (b : Build) (h : FitsPE w B m t) : DdResult w (b.gaPairFinal B) t := by
  refine result_of_fits b h.ok h.bound ?_
  have : 40 * η ≤ 2 ^ (-600 : ℤ) := by
    calc 40 * η ≤ 2 ^ (10 : ℤ) * 2 ^ (-1075 : ℤ) := by unfold η; gcongr; norm_num
      _ = 2 ^ (-1065 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  linarith [h.close, h.bound]

/-! ## A blade's part from `e^a W`, for two parts or more -/

set_option maxHeartbeats 2000000 in
theorem pairBlade_result (b : Build) {p I Y : DD ℝ} {B m t rL L y r : ℝ} (h : FitsPE p B m t) (oI : I.Ok) (oY : Y.Ok)
    (hr : 0 ≤ rL ∧ rL ≤ 0.6) (hI : |I.val - L| ≤ 1.06 * rL * |I.hi|) (hI' : |I.hi| ≤ 2 ^ (252 : ℤ))
    (hY : |Y.hi| ≤ 2 ^ 21) (r₀ : 0 ≤ r ∧ r ≤ 1 / 2 ^ 100) (cY : |Y.val - y| ≤ 1.01 * r * |Y.hi|) (exact : Bool)
    (hx : exact = true → r = 0 ∧ Y.lo = 0) :
    let l := b.rnd (|I.hi| * Machine.k50)
    let w := b.ddMul p I
    let n := b.rnd (b.rnd (m * l) * Machine.k50)
    let bw := b.rnd (b.prod 262 (b.rnd (b.rnd (B + b.prod 263 m rL) * l)) Machine.k40 + b.prod 264 (8 * Machine.uu) n)
    let ay := b.rnd (|Y.hi| * Machine.k50)
    let z := if exact then (b.ddMulOne w Y.hi, b.rnd (ay * b.rnd (bw + b.prod 265 (8 * Machine.uu) n)))
      else (b.ddMul w Y, b.rnd (ay * b.rnd (bw + b.prod 266 (b.rnd (b.rnd (r + 8 * Machine.uu) * n)) Machine.k50)))
    DdResult z.1 (b.gaPairFinal z.2) (t * L * y) := by
  intro l w n bw ay z
  have hU := U_val
  have hη := η_pos
  obtain ⟨op, B₀, m₀, c, mo⟩ := h
  have k₅ : (1 : ℝ) ≤ Machine.k50 ∧ (Machine.k50 : ℝ) ≤ 1.000001 := by unfold Machine.k50; norm_num
  have k₄ : (1 : ℝ) ≤ Machine.k40 := by unfold Machine.k40; norm_num
  have k₅' : (0 : ℝ) ≤ Machine.k50 := by linarith [k₅.1]
  have k₄' : (0 : ℝ) ≤ Machine.k40 := by linarith
  have UU₀ : 0 < U * U := by have := U_pos; positivity
  have UU₁ : U * U ≤ 1e-31 := by rw [hU]; norm_num
  have u₀ : (0 : ℝ) ≤ 8 * Machine.uu := by rw [uu_eq]; positivity
  -- |I| and |Y| from above
  have Ih := abs_nonneg I.hi; have Yh := abs_nonneg Y.hi
  have up : ∀ {q : ℝ}, IsDouble q → |q| ≤ b.rnd (|q| * Machine.k50) := fun {q} hq => by
    have : |q| = b.rnd |q| := (b.rnd_eq hq.abs).symm
    conv_lhs => rw [this]
    exact b.rnd_mono (by nlinarith [k₅.1, abs_nonneg q])
  have l₁ : |I.hi| ≤ l := up oI.hi
  have y₁ : |Y.hi| ≤ ay := up oY.hi
  have l₀ : 0 ≤ l := Ih.trans l₁
  have y₀ : 0 ≤ ay := Yh.trans y₁
  have top : ∀ {q Q : ℝ}, 0 ≤ q → q ≤ Q → 1 ≤ Q → b.rnd (q * Machine.k50) ≤ 1.00001 * Q := fun {q Q} h₀ h₁ h₂ => by
    have p₀ : 0 ≤ q * Machine.k50 := by positivity
    have e := (abs_le.1 (b.rnd_err (q * Machine.k50))).2
    rw [abs_of_nonneg p₀, hU] at e
    have : q * Machine.k50 ≤ Q * 1.000001 := mul_le_mul h₁ k₅.2 k₅' (by linarith)
    have t := η_tri
    norm_num at t
    linarith
  have l₂ : l ≤ 1.00001 * 2 ^ (252 : ℤ) := top Ih hI' (one_le_zpow₀ (by norm_num) (by norm_num))
  have y₂ : ay ≤ 1.00001 * 2 ^ 21 := top Yh hY (by norm_num)
  -- the bounds as computed
  have x₁ := mul_nonneg m₀ l₀
  obtain ⟨p₁, q₁⟩ := rnd_low b x₁
  obtain ⟨n₀, q₂⟩ := rnd_low b (mul_nonneg p₁ k₅')
  replace n₀ : 0 ≤ n := n₀
  have n₁ : 0.99999 * (m * l) - 3 * η ≤ n := by
    have := mul_le_mul_of_nonneg_left k₅.1 p₁
    change _ ≤ n at q₂; linarith
  obtain ⟨p₃, q₃⟩ := prod_low b 263 m₀ hr.1
  obtain ⟨p₄, q₄⟩ := rnd_low b (add_nonneg B₀ p₃)
  obtain ⟨p₅, q₅⟩ := rnd_low b (mul_nonneg p₄ l₀)
  obtain ⟨p₆, q₆⟩ := prod_low b 262 p₅ k₄'
  obtain ⟨p₇, q₇⟩ := prod_low b 264 u₀ n₀
  obtain ⟨bw₀, q₈⟩ := rnd_low b (add_nonneg p₆ p₇)
  replace bw₀ : 0 ≤ bw := bw₀
  have s₁ := mul_le_mul_of_nonneg_right q₄ l₀
  have s₂ := mul_le_mul_of_nonneg_left k₄ p₅
  have Bl := mul_nonneg B₀ l₀
  have ml : 0 ≤ m * rL * l := mul_nonneg (mul_nonneg m₀ hr.1) l₀
  have ηl : 0 ≤ η * l := by positivity
  have ηl' : η * l ≤ η * (1.00001 * 2 ^ (252 : ℤ)) := by gcongr
  have s₃ := mul_le_mul_of_nonneg_right q₃ l₀
  -- everything below the normal range, before the product with y
  set J := η * (1.00001 * 2 ^ (252 : ℤ)) with hJ
  have Jη : η ≤ 1e-12 * J := by
    have : (1e13 : ℝ) ≤ 1.00001 * 2 ^ (252 : ℤ) := by norm_num
    rw [hJ]; nlinarith
  have w₁ : 0.9999 * (B * l + m * rL * l + 8 * (U * U) * (m * l)) - 5 * J ≤ bw := by
    have q₈' : (1 - 1e-9) * (b.prod 262 (b.rnd (b.rnd (B + b.prod 263 m rL) * l)) Machine.k40
      + b.prod 264 (8 * Machine.uu) n) - η ≤ bw := q₈
    have q₇' : (1 - 1e-9) * (8 * (U * U) * n) - η ≤ b.prod 264 (8 * Machine.uu) n := by rw [← uu_eq]; exact q₇
    have m₁ := mul_le_mul_of_nonneg_left n₁ UU₀.le
    have m₂ : U * U * η ≤ η := by nlinarith
    have m₃ : 0 ≤ U * U * (m * l) := by positivity
    linarith only [q₈', q₇', m₁, m₂, m₃, q₆, s₂, q₅, s₁, s₃, Bl, ml, ηl, ηl', Jη, hη, p₃]
  -- w against t·L
  obtain ⟨ow, ew⟩ := b.ddMul_err op oI
  change w.Ok at ow
  change |w.val - _| ≤ _ at ew
  have Iv : |I.val| ≤ 1.000001 * l := by have := oI.val_le; rw [hU] at this; linarith
  have pv : |p.val| ≤ 1.002 * m + 2.84 * B + 80 * η := by have := abs_left_le p.val t; linarith
  have ph : |p.hi| ≤ 1.0021 * m + 2.85 * B + 81 * η := by have := op.hi_le; rw [hU] at this; linarith
  have mUl : 0 ≤ U * U * (m * l) := by positivity
  have a₁ : 8.02 * (U * U) * (|p.hi| * |I.hi|) ≤ 8.04 * (U * U * (m * l)) + 1e-9 * (B * l) + 1e-9 * J := by
    have q : |p.hi| * |I.hi| ≤ (1.0021 * m + 2.85 * B + 81 * η) * l := by gcongr
    calc _ ≤ 8.02 * (U * U) * ((1.0021 * m + 2.85 * B + 81 * η) * l) := by gcongr
      _ = 8.02 * 1.0021 * (U * U * (m * l)) + 8.02 * (U * U) * (2.85 * (B * l) + 81 * (η * l)) := by ring
      _ ≤ 8.02 * 1.0021 * (U * U * (m * l)) + 8.02 * 1e-31 * (2.85 * (B * l) + 81 * (η * l)) := by gcongr
      _ ≤ _ := by linarith
  have a₂ : |(p.val - t) * I.val| ≤ (1.42 * B + 40 * η) * (1.000001 * l) := abs_mul_le c Iv
  have a₃ : |t * (I.val - L)| ≤ (1.002 * m + 1.42 * B + 40 * η) * (1.06 * rL * l) := by
    refine abs_mul_le mo (hI.trans ?_)
    have := hr.1; gcongr
  have Brl : B * l * rL ≤ B * l * 0.6 := by gcongr; exact hr.2
  have ηrl : η * l * rL ≤ η * l * 0.6 := by gcongr; exact hr.2
  have cw : |w.val - t * L| ≤ 1.0622 * (m * rL * l) + 2.324 * (B * l) + 8.04 * (U * U * (m * l)) + 80 * J := by
    rw [show w.val - t * L = (w.val - p.val * I.val) + (p.val - t) * I.val + t * (I.val - L) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have wv : |w.val| ≤ 1.003 * (m * l) + 2.9 * (B * l) + 90 * J := by
    have q : |p.val * I.val| ≤ (1.002 * m + 2.84 * B + 80 * η) * (1.000001 * l) := abs_mul_le pv Iv
    have := abs_left_le w.val (p.val * I.val)
    have : U * U * (m * l) ≤ 1e-31 * (m * l) := by gcongr
    linarith
  have wh : |w.hi| ≤ 1.0031 * (m * l) + 2.91 * (B * l) + 91 * J := by
    have := ow.hi_le; rw [hU] at this; linarith
  have tL : |t * L| ≤ 1.1 * (m * l) + 5.3 * (B * l) + 180 * J + 1.0622 * (m * rL * l) := by
    have := abs_right_le w.val (t * L)
    have : U * U * (m * l) ≤ 1e-31 * (m * l) := by gcongr
    linarith
  have mrl : m * rL * l ≤ 0.6 * (m * l) := by
    calc _ = m * l * rL := by ring
      _ ≤ m * l * 0.6 := by gcongr; exact hr.2
      _ = _ := by ring
  have J₀ : 0 ≤ J := by positivity
  have Jb : 2 ^ 60 * J ≤ 2 ^ (-600 : ℤ) := by
    have : (1.00001 : ℝ) ≤ 2 ^ (1 : ℤ) := by norm_num
    calc 2 ^ 60 * J ≤ 2 ^ (60 : ℤ) * (2 ^ (-1075 : ℤ) * (2 ^ (1 : ℤ) * 2 ^ (252 : ℤ))) := by
          rw [hJ]; unfold η; gcongr; norm_cast
      _ = 2 ^ (-762 : ℤ) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- the products by y, in units of ay
  have yB : 0 ≤ ay * (B * l) := by positivity
  have yr : 0 ≤ ay * (m * rL * l) := by positivity
  have yu : 0 ≤ ay * (U * U * (m * l)) := by positivity
  have yJ : ay * J ≤ 1.00001 * 2 ^ 21 * J := by gcongr
  have yJ₀ : 0 ≤ ay * J := by positivity
  have ymr : 0 ≤ ay * (r * (m * l)) := by have := r₀.1; positivity
  have Yv : |Y.val| ≤ 1.000001 * ay := by have := oY.val_le; rw [hU] at this; linarith
  have b₁ : |(w.val - t * L) * Y.val| ≤ (1.0622 * (m * rL * l) + 2.324 * (B * l) + 8.04 * (U * U * (m * l)) + 80 * J)
      * (1.000001 * ay) := abs_mul_le cw Yv
  have b₂ : |t * L * (Y.val - y)| ≤ (1.8 * (m * l) + 5.3 * (B * l) + 180 * J) * (1.01 * r * ay) := by
    refine abs_mul_le (tL.trans (by linarith)) (cY.trans ?_)
    have := r₀.1; gcongr
  have b₂' : (1.8 * (m * l) + 5.3 * (B * l) + 180 * J) * (1.01 * r * ay)
      ≤ 1.82 * (ay * (r * (m * l))) + 1e-9 * (ay * (B * l)) + ay * J := by
    have q₁ : r * (ay * (B * l)) ≤ 1 / 2 ^ 100 * (ay * (B * l)) := by gcongr; exact r₀.2
    have q₂ : r * (ay * J) ≤ 1 / 2 ^ 100 * (ay * J) := by gcongr; exact r₀.2
    norm_num at q₁ q₂
    linarith
  have b₃ : ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ 8.02 → κ * (U * U) * (|w.hi| * |Y.hi|)
      ≤ κ * 1.0031 * (ay * (U * U * (m * l))) + 1e-9 * (ay * (B * l)) + 1e-9 * (ay * J) := by
    intro κ κ₀ κ₁
    have q : |w.hi| * |Y.hi| ≤ (1.0031 * (m * l) + 2.91 * (B * l) + 91 * J) * ay := by gcongr
    calc _ ≤ κ * (U * U) * ((1.0031 * (m * l) + 2.91 * (B * l) + 91 * J) * ay) := by gcongr
      _ = κ * 1.0031 * (ay * (U * U * (m * l))) + κ * (U * U) * (2.91 * (ay * (B * l)) + 91 * (ay * J)) := by ring
      _ ≤ κ * 1.0031 * (ay * (U * U * (m * l))) + 8.02 * 1e-31 * (2.91 * (ay * (B * l)) + 91 * (ay * J)) := by gcongr
      _ ≤ _ := by linarith
  have w₂ := mul_le_mul_of_nonneg_left w₁ y₀
  have nn := mul_le_mul_of_nonneg_left n₁ (mul_nonneg y₀ UU₀.le)
  have UJ : ay * (U * U) * (3 * η) ≤ 1e-9 * (ay * J) := by
    have : U * U * (3 * η) ≤ 1 * (1e-9 * J) := by
      have q : U * U * (3 * η) ≤ 1 * (3 * η) := by gcongr; linarith
      linarith
    calc _ = ay * (U * U * (3 * η)) := by ring
      _ ≤ ay * (1 * (1e-9 * J)) := by gcongr
      _ = _ := by ring
  have yη : ay * η ≤ 1e-9 * (ay * J) := by
    calc _ ≤ ay * (1e-9 * J) := by gcongr; linarith
      _ = _ := by ring
  have tail : ∀ {V : DD ℝ} {D C : ℝ}, V.Ok → 0 ≤ C → |V.val - w.val * Y.val| ≤ D →
      D ≤ 8.05 * (ay * (U * U * (m * l))) + 1e-9 * (ay * (B * l)) + ay * J + 8 * η →
      0.999 * (ay * bw + 8 * (ay * (U * U * (m * l))) + ay * (r * (m * l))) - 4 * (ay * J) - 4 * J ≤ C →
      DdResult V (b.gaPairFinal C) (t * L * y) := by
    intro V D C oV C₀ e e' lo
    refine result_of_fits b oV C₀ ?_
    rw [show V.val - t * L * y = (V.val - w.val * Y.val) + (w.val - t * L) * Y.val + t * L * (Y.val - y) by ring]
    refine (abs_add_three _ _ _).trans ?_
    clear_value J ay bw w n l
    linarith
  -- the two products by y
  cases exact with
  | true =>
    obtain ⟨r0, lo0⟩ := hx rfl
    have Ye : Y.val = Y.hi := by unfold DD.val; rw [lo0, add_zero]
    obtain ⟨v₁, v₂⟩ := b.ddMulOne_err ow oY.hi
    obtain ⟨p₈, q₉⟩ := prod_low b 265 u₀ n₀
    obtain ⟨p₉, t₁⟩ := rnd_low b (add_nonneg bw₀ p₈)
    obtain ⟨C₀, t₂⟩ := rnd_low b (mul_nonneg y₀ p₉)
    have t₃ := mul_le_mul_of_nonneg_left t₁ y₀
    have t₄ := mul_le_mul_of_nonneg_left q₉ y₀
    refine tail v₁ C₀ (by rw [Ye]; exact v₂) ((add_le_add_left (b₃ (by norm_num) (by norm_num)) _).trans ?_) ?_
    · linarith
    · have t₅ : (1 - 1e-9) * (8 * (U * U) * n) - η ≤ b.prod 265 (8 * Machine.uu) n := by rw [← uu_eq]; exact q₉
      have t₆ := mul_le_mul_of_nonneg_left t₅ y₀
      have g₀ := mul_nonneg y₀ bw₀
      change _ ≤ b.rnd (ay * b.rnd (bw + b.prod 265 (8 * Machine.uu) n))
      rw [r0]
      clear_value J ay bw w n l
      linarith only [t₂, t₃, t₆, nn, UJ, yη, Jη, yu, g₀, hη, J₀, yJ₀]
  | false =>
    obtain ⟨v₁, v₂⟩ := b.ddMul_err ow oY
    have ru : 0 ≤ r + 8 * Machine.uu := add_nonneg r₀.1 u₀
    obtain ⟨p₈, q₉⟩ := rnd_low b ru
    obtain ⟨p₉, t₁⟩ := rnd_low b (mul_nonneg p₈ n₀)
    obtain ⟨p₁₀, t₂⟩ := prod_low b 266 p₉ k₅'
    obtain ⟨p₁₁, t₃⟩ := rnd_low b (add_nonneg bw₀ p₁₀)
    obtain ⟨C₀, t₄⟩ := rnd_low b (mul_nonneg y₀ p₁₁)
    have q₉' : 0.99999 * (r + 8 * (U * U)) ≤ b.rnd (r + 8 * Machine.uu) := by
      have e := η_tri
      rw [uu_eq] at q₉ ⊢
      rw [hU] at q₉ ⊢
      norm_num at e q₉ ⊢
      linarith [r₀.1]
    have t₅ := mul_le_mul_of_nonneg_right q₉' n₀
    have t₆ := mul_le_mul_of_nonneg_left k₅.1 p₉
    have t₇ : 0.9999 * (r + 8 * (U * U)) * n - η * 3
      ≤ b.prod 266 (b.rnd (b.rnd (r + 8 * Machine.uu) * n)) Machine.k50 := by
      have rn₀ : 0 ≤ (r + 8 * (U * U)) * n := mul_nonneg (add_nonneg r₀.1 (by positivity)) n₀
      linarith only [t₂, t₆, t₁, t₅, rn₀, hη]
    have t₈ := mul_le_mul_of_nonneg_left t₃ y₀
    have t₉ := mul_le_mul_of_nonneg_left t₇ y₀
    have rn := mul_le_mul_of_nonneg_left n₁ (mul_nonneg y₀ r₀.1)
    have rη : ay * r * (3 * η) ≤ 1e-9 * (ay * J) := by
      have : r * (3 * η) ≤ 1 * (1e-9 * J) := by
        have q : r * (3 * η) ≤ 1 * (3 * η) := by gcongr; exact r₀.2.trans (by norm_num)
        linarith
      calc _ = ay * (r * (3 * η)) := by ring
        _ ≤ ay * (1 * (1e-9 * J)) := by gcongr
        _ = _ := by ring
    refine tail v₁ C₀ v₂ ((add_le_add_left (b₃ (by norm_num) (by norm_num)) _).trans ?_) ?_
    · linarith
    · change _ ≤ b.rnd (ay * b.rnd (bw + b.prod 266 (b.rnd (b.rnd (r + 8 * Machine.uu) * n)) Machine.k50))
      have g₀ := mul_nonneg y₀ bw₀
      clear_value J ay bw w n l
      linarith only [t₄, t₈, t₉, nn, UJ, rn, rη, yη, Jη, yu, ymr, g₀, hη, J₀, yJ₀]

/-! ## One part of y -/

theorem gaPairOne_fits (b : Build) (full : Bool) (es : DdExpSize) (ts : DdTrigSize) (e : DD ℝ × ℝ)
    {i : GaPair ℝ} {y : ℝ}
    (h : i.Reads y) (hs : i.sq = -1 ∨ i.sq = 0 ∨ i.sq = 1) (trig : i.sq < 0 → |i.y.hi| ≤ 2 ^ 20 + 1)
    (hyp : 0 < i.sq → |i.y.hi| ≤ 701) :
    let v := b.gaPairOne (gaSetOf b full es ts) e i
    (v.E = e.1 ∧ v.bE = e.2) ∧ FitsP v.C v.bC v.Cmax (gaCos (-(i.sq : ℝ) * y ^ 2))
      ∧ FitsP v.W v.bW v.Wmax (gaSin (-(i.sq : ℝ) * y ^ 2) * y) := by
  intro v
  have hU := U_val
  have hη := η_pos
  have a₀ := abs_nonneg i.y.hi
  have hv : v = b.gaPairOne (gaSetOf b full es ts) e i := rfl
  unfold Machine.gaPairOne at hv
  dsimp only at hv
  rcases hs with s | s | s
  · -- sin and cos
    rw [ite_eq_left (by omega)] at hv
    obtain ⟨p, q⟩ := prod_low b 253 a₀ h.nonneg
    obtain ⟨f₁, f₂⟩ := gaTrigP_fits b full es ts h.ok (trig (by omega)) p
      (h.close.trans (by linarith) : |i.y.val - y| ≤ _)
    rw [hv, s, show -((-1 : ℤ) : ℝ) * y ^ 2 = y ^ 2 by push_cast; ring, gaCos_sq, gaSin_sq]
    exact ⟨⟨rfl, rfl⟩, f₁, f₂⟩
  · -- y itself
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hv
    rw [hv, s, show -((0 : ℤ) : ℝ) * y ^ 2 = 0 by push_cast; ring, gaCos_zero, gaSin_zero, one_mul]
    have k₅ := k50_ge
    have k₀ : (0 : ℝ) ≤ Machine.k50 := by linarith [k₅.1]
    refine ⟨⟨rfl, rfl⟩, ⟨DD.Ok.of isDouble_one, le_rfl, zero_le_one, ?_, ?_⟩, ?_⟩
    · simp [DD.val]
    · norm_num
    have m₁ : |i.y.hi| ≤ b.rnd (|i.y.hi| * Machine.k50) := by
      have : |i.y.hi| = b.rnd |i.y.hi| := (b.rnd_eq h.ok.hi.abs).symm
      conv_lhs => rw [this]
      exact b.rnd_mono (by nlinarith [k₅.1])
    obtain ⟨p, q⟩ := rnd_low b (mul_nonneg a₀ h.nonneg)
    -- far above the subnormal range, or 0
    have near : |i.y.hi| * i.r ≤ 1.001 * b.rnd (|i.y.hi| * i.r) := by
      rcases h.far with z | z
      · rw [z, abs_zero, zero_mul]; have := b.rnd_nonneg (le_refl (0 : ℝ)); linarith
      · rcases h.rel with z' | z'
        · rw [z', mul_zero]; have := b.rnd_nonneg (le_refl (0 : ℝ)); linarith
        · have t : η ≤ 1e-9 * (|i.y.hi| * i.r) := by
            have : (2 : ℝ) ^ (-200 : ℤ) * 2 ^ (-110 : ℤ) ≤ |i.y.hi| * i.r := by gcongr
            rw [← zpow_add₀ (by norm_num)] at this
            refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
            calc η ≤ 2 ^ (-50 : ℤ) * 2 ^ (-200 + -110 : ℤ) := by
                  unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              _ ≤ _ := by gcongr; norm_num
          linarith
    have c := h.close
    have vl := h.ok.val_le
    rw [hU] at vl
    have t := abs_right_le i.y.val y
    exact ⟨h.ok, p, a₀.trans m₁, by linarith, by linarith⟩
  · -- sinh and cosh, of |y|
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hv
    obtain ⟨p, q⟩ := rnd_low b (mul_nonneg a₀ h.nonneg)
    have top := hyp (by omega)
    have d₁ : b.rnd (|i.y.hi| * i.r) ≤ 1e-6 := by
      have e := (abs_le.1 (b.rnd_err (|i.y.hi| * i.r))).2
      rw [hU, abs_of_nonneg (mul_nonneg a₀ h.nonneg)] at e
      have : |i.y.hi| * i.r ≤ 701 * (1 / 2 ^ 100) := mul_le_mul top h.small h.nonneg (by norm_num)
      have t := η_tri
      norm_num at this t ⊢; linarith
    obtain ⟨x, hx⟩ : ∃ x : DD ℝ, x = ⟨|i.y.hi|, if i.y.hi < 0 then -i.y.lo else i.y.lo⟩ := ⟨_, rfl⟩
    have ox : x.Ok := by
      rw [hx]
      refine ⟨h.ok.hi.abs, ?_, ?_⟩
      · dsimp only; split_ifs
        · exact h.ok.lo.neg
        · exact h.ok.lo
      · dsimp only; rw [abs_abs]; split_ifs
        · rw [abs_neg]; exact h.ok.small
        · exact h.ok.small
    have cx : |x.val - (if i.y.hi < 0 then -y else y)| ≤ 1.06 * b.rnd (|i.y.hi| * i.r) + 2 * η := by
      have : |x.val - (if i.y.hi < 0 then -y else y)| = |i.y.val - y| := by
        rw [hx]; unfold DD.val; dsimp only
        split_ifs with n
        · rw [abs_of_neg n, ← abs_neg]; congr 1; ring
        · rw [abs_of_nonneg (not_lt.1 n)]
      rw [this]
      exact h.close.trans (by linarith)
    have xh : x.hi = |i.y.hi| := by rw [hx]
    obtain ⟨f₁, f₂⟩ := gaHypP_fits b full es ts ox (by rw [xh]; exact a₀) (by rw [xh]; exact top) p d₁ cx
    rw [← hx] at hv
    rw [hv, s, show -((1 : ℤ) : ℝ) * y ^ 2 = -y ^ 2 by push_cast; ring, gaCos_neg_sq, gaSin_neg_sq]
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · have : cosh (if i.y.hi < 0 then -y else y) = cosh y := by split_ifs <;> simp
      rw [this] at f₁; exact f₁
    · dsimp only
      split_ifs at f₂ ⊢
      · rw [sinh_neg] at f₂
        refine ⟨f₂.ok.neg, f₂.bound, f₂.size, ?_, ?_⟩
        · have g := f₂.close
          rw [← abs_neg] at g
          refine le_trans (le_of_eq ?_) g
          congr 1; unfold Machine.ddNeg DD.val; ring
        · have g := f₂.most
          rwa [abs_neg] at g
      · exact f₂

/-! ## Every part -/

/-- The scalar part of the input: absent, or a pair with the number it was read from. -/
def ScalarReadsP (a : Option (DD ℝ × ℝ)) (A : ℝ) : Prop :=
  match a with
  | none => A = 0
  | some (x, r) => x.Ok ∧ |x.hi| ≤ 701 ∧ (0 ≤ r ∧ r ≤ 1 / 2 ^ 100) ∧ |x.val - A| ≤ r * |x.hi|

/-- The inputs that the pair tier takes: `L` pairs each part with its number. `lam_fp` bounds the roots by 2^20 and 700;
a pair is within 2^-100 of its number (`dd_input_rel`). -/
structure PairDomain (exact : Bool) (L : List (GaPair ℝ × ℝ)) : Prop where
  parts : PairParts exact L
  count : L.length ≤ 64
  trig : ∀ p ∈ L, p.1.sq < 0 → |p.1.y.hi| ≤ 2 ^ 20 + 1
  hyp : ∀ p ∈ L, 0 < p.1.sq → |p.1.y.hi| ≤ 701
  null : ∀ p ∈ L, |p.1.y.hi| ≤ 2 ^ 21
  sum : pairSq L ≤ 2 ^ 40 + 2 ^ 20
  above : pairZ L ≤ 2 ^ 40 + 2 ^ 20
  below : -pairZ L ≤ 490001

/-- **exp of a multivector in double-double**: `x = A + Σ yⱼ`, and `z = Σ -sqⱼ yⱼ²`. Each part that `dd_pass` computes
meets what `dd_decide` asks for, in every build and with both sets of kernels: the scalar part `e^A·C(z)`, and
`e^A·S(z)·yⱼ`. -/
theorem gaPartP_proved (b : Build) (full : Bool) (es : DdExpSize) (ts : DdTrigSize) {a : Option (DD ℝ × ℝ)} {A : ℝ}
    (ha : ScalarReadsP a A) {exact : Bool} {L : List (GaPair ℝ × ℝ)} (h : PairDomain exact L) {zx : Option ℝ}
    (hz : ∀ z, zx = some z → IsDouble z ∧ z = pairZ L) {part : Option (GaPair ℝ × ℝ)} (hp : ∀ q ∈ part, q ∈ L)
    {r : DD ℝ × ℝ} (hr : b.gaPartP (gaSetOf b full es ts) a exact (L.map (·.1)) zx (part.map (·.1)) = some r) :
    DdResult r.1 (b.gaPairFinal r.2) (part.elim (exp A * gaCos (pairZ L)) fun q => exp A * gaSin (pairZ L) * q.2) := by
  set K := gaSetOf b full es ts
  -- e^a
  obtain ⟨s₁, s₂, s₃⟩ : ScaleFitsP (b.gaScaleP K a).1 (b.gaScaleP K a).2 (exp A) ∧ (a.isSome = false → exp A = 1)
      ∧ (a.isSome = true → 2 ^ (-500 : ℤ) ≤ (b.gaScaleP K a).2) := by
    match a, ha with
    | none, ha =>
      have : A = 0 := ha
      rw [this, exp_zero]
      refine ⟨⟨DD.Ok.of isDouble_one, le_rfl, ?_⟩, fun _ => rfl, fun h => by simp at h⟩
      change |(⟨1, 0⟩ : DD ℝ).val - 1| ≤ 1.06 * 0
      simp [DD.val]
    | some (x, r), ha =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ha
      have := gaScaleP_err b full es ts h₁ h₂ h₃ h₄
      exact ⟨this.1, fun h => by simp at h, fun _ => this.2⟩
  have times : ∀ {v : GaSharedDD ℝ} {t B m : ℝ} {w : DD ℝ}, v.E = (b.gaScaleP K a).1 ∧ v.bE = (b.gaScaleP K a).2 →
      FitsP w B m t → _ := fun {v t B m w} e f =>
    gaPairTimes_fits b (v := v) (T := exp A) (by rw [e.1, e.2]; exact s₁) f s₂ (fun i => by rw [e.2]; exact s₃ i)
  -- two parts or more, and none
  have many : ∀ v : GaSharedDD ℝ, b.gaPairMany K (b.gaScaleP K a) (b.gaPairZ exact (L.map (·.1)) zx).1
      (b.gaPairZ exact (L.map (·.1)) zx).2 = some v → ∃ W I, ManyFits v (b.gaScaleP K a) (pairZ L) W I := fun v hv => by
    refine gaPairMany_fits b full es ts _ ?_ h.above h.below hv
    rcases Option.eq_none_or_eq_some zx with e | ⟨x, e⟩
    · rw [e]; exact gaPairZ_fits b exact L h.parts h.count h.sum
    · obtain ⟨d, e'⟩ := hz x e
      rw [e, ← e']; exact gaPairZ_exact b exact _ d
  have scalar : ∀ v : GaSharedDD ℝ, b.gaPairMany K (b.gaScaleP K a) (b.gaPairZ exact (L.map (·.1)) zx).1
      (b.gaPairZ exact (L.map (·.1)) zx).2 = some v → b.gaPairTimes a.isSome v v.C v.bC v.Cmax = r →
      DdResult r.1 (b.gaPairFinal r.2) (exp A * gaCos (pairZ L)) := fun v hv e => by
    obtain ⟨W, I, f⟩ := many v hv
    rw [← e]; exact (times f.scale f.c).result b
  match L, h, hp, hr, many, scalar with
  | [], _, hp, hr, _, scalar =>
    cases part with
    | none =>
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 hr
      exact scalar v hv e
    | some q => exact absurd (hp q rfl) (by simp)
  | [p], h, hp, hr, _, _ =>
    obtain ⟨hp', hs, -⟩ := h.parts p (by simp)
    have sz : pairZ [p] = -(p.1.sq : ℝ) * p.2 ^ 2 := by simp [pairZ]
    obtain ⟨e, f₁, f₂⟩ := gaPairOne_fits b full es ts (b.gaScaleP K a) hp' hs (h.trig p (by simp)) (h.hyp p (by simp))
    rw [← sz] at f₁ f₂
    cases part with
    | none => obtain rfl := Option.some.inj hr; exact (times e f₁).result b
    | some q =>
      obtain rfl : q = p := by simpa using hp q rfl
      obtain rfl := Option.some.inj hr
      change DdResult _ _ (exp A * gaSin (pairZ [q]) * q.2)
      rw [mul_assoc]; exact (times e f₂).result b
  | p :: q :: L, h, hp, hr, many, scalar =>
    cases part with
    | none =>
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 hr
      exact scalar v hv e
    | some i =>
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨W, I, f⟩ := many v hv
      have hi := hp i rfl
      obtain ⟨hi', -, hx⟩ := h.parts i hi
      have c : |i.1.y.val - i.2| ≤ 1.01 * i.1.r * |i.1.y.hi| := by
        refine hi'.close.trans ?_
        have := mul_nonneg hi'.nonneg (abs_nonneg i.1.y.hi)
        linarith
      have R := pairBlade_result b (times f.scale f.s) f.i hi'.ok f.r f.close f.top (h.null i hi)
        ⟨hi'.nonneg, hi'.small⟩ c exact hx
      rw [← e]
      change DdResult _ _ (exp A * gaSin (pairZ (p :: q :: L)) * i.2)
      rw [← f.prod, ← mul_assoc]
      exact R

/-- What the pair tier decides is the correctly rounded part: `sign` is the output part's against its blade. -/
theorem gaPairPass_decides (b : Build) {o : Out} {inRange : Bool} {lo hi margin : ℝ} (hd : DdConsts o lo hi margin)
    (full : Bool) (es : DdExpSize) (ts : DdTrigSize) {a : Option (DD ℝ × ℝ)} {A : ℝ}
    (ha : ScalarReadsP a A) {exact : Bool} {L : List (GaPair ℝ × ℝ)} (h : PairDomain exact L) {zx : Option ℝ}
    (hz : ∀ z, zx = some z → IsDouble z ∧ z = pairZ L) {part : Option (GaPair ℝ × ℝ)} (hp : ∀ q ∈ part, q ∈ L)
    {r : DD ℝ × ℝ} (hr : b.gaPartP (gaSetOf b full es ts) a exact (L.map (·.1)) zx (part.map (·.1)) = some r)
    (neg : Bool) {y : ℝ}
    (hy : y = (if neg then -1 else 1) * part.elim (exp A * gaCos (pairZ L)) fun q => exp A * gaSin (pairZ L) * q.2)
    (range : inRange = true → o.Holds y) {j : ℤ}
    (hj : b.ddTry o inRange lo hi margin (if neg then Machine.ddNeg r.1 else r.1) (b.gaPairFinal r.2) = some j) :
    j = round o.mode (o.index y) := by
  obtain ⟨f, B, c⟩ := gaPartP_proved b full es ts ha h hz hp hr
  set t := part.elim (exp A * gaCos (pairZ L)) fun q => exp A * gaSin (pairZ L) * q.2
  refine ddTry_sound b hd ?_ B ?_ range hj (by rw [sub_self, abs_zero]; exact div_nonneg U_pos.le (by norm_num))
  · cases neg
    · exact f
    · change (Machine.ddNeg r.1).Fair
      rcases f with o | ⟨d₁, d₂, l₁, l₂⟩
      · exact .inl o.neg
      · exact .inr ⟨d₁.neg, d₂.neg, (abs_neg _).trans_le l₁, (abs_neg _).trans_le l₂⟩
  · rw [hy]
    cases neg
    · simpa using c
    · have : (Machine.ddNeg r.1).val - -1 * t = -(r.1.val - t) := by unfold Machine.ddNeg DD.val; ring
      simp only [ite_true]
      rw [this, abs_neg]; exact c

end Libq

end
