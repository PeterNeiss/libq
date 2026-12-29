module

public import Libq.GaExpDoubleMany

/-!
# exp of a multivector in double: each part within its bound

From the kernels to the parts, up to `KernelResult`, what `fp_decide` asks for, and what the tier decides.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## One part of y: sin and cos -/

theorem gaOne_trig (b : Build) {k : GaSizes ℝ} (g : k.Good) (e : ℝ × ℝ) {i : GaInput ℝ} {y : ℝ} (h : i.Reads y)
    (hs : i.sq < 0) (hy : 1 / 2 < |i.y|) (hy' : |i.y| ≤ 2 ^ 20 + 1) :
    let v := b.gaSharedOne k e i
    IsDouble v.C ∧ Fits v.C v.bC v.Cmax (cos y) ∧ IsDouble v.SY ∧ Fits v.SY v.bSY v.Smax (sin y) := by
  intro v
  have hU := U_val
  have r₀ := h.r_nonneg; have r₁ := h.r_le
  obtain ⟨T₁, T₂⟩ := g.relT; obtain ⟨A₁, A₂⟩ := g.absX; have T₃ := g.lowT
  obtain ⟨dc, c⟩ := trig_err b g.S g.C 1 h.double hy' T₁ A₁
  obtain ⟨ds, s⟩ := trig_err b g.S g.C 0 h.double hy' T₁ A₁
  rw [show i.y + ((1 : ℤ) : ℝ) * (π / 2) = i.y + π / 2 by push_cast; ring, sin_add_pi_div_two] at c
  rw [show i.y + ((0 : ℤ) : ℝ) * (π / 2) = i.y by push_cast; ring] at s
  have mc : |cos i.y - cos y| ≤ i.r * |i.y| := (abs_cos_sub_cos_le _ _).trans h.close
  have ms : |sin i.y - sin y| ≤ i.r * |i.y| := (abs_sin_sub_sin_le _ _).trans h.close
  have M : Calc 0 0 (max 1 |i.y|) (max 1 |i.y|) := .of_ge (by simp)
  have cA : Calc 0 109 k.absX k.absX := .of_mul A₁
  have cT : Calc 0 500 (Machine.tinyC : ℝ) (2 ^ (-500 : ℤ)) := by
    rw [Machine.tinyC, tiny_eq]; exact .of_ge le_rfl
  have cR : Calc 0 53 k.relT k.relT := .of_mul T₃
  have B := (((cR.add (((((cA.prod b 214 M).1.add cT).rnd b (by norm_num) (by norm_num)).add
    (h.calc_y.prod b 215 h.calc_r).1).rnd b (by norm_num) (by norm_num))).rnd b (by norm_num) (by norm_num)).up b 216
    (by norm_num) (by norm_num)).rnd b (by norm_num) (by norm_num)
  have B' := B.mono (j := 100) (n := 500) (by norm_num) (by norm_num)
  have ne : ¬(i.sq = 0 ∨ |i.y| ≤ 1 / 2) := by rintro (h | h) <;> [omega; linarith]
  have ve : v = ⟨e.1, e.2, b.trig k.S k.C 1 i.y, b.rnd (b.up 216 (b.rnd (k.relT + b.rnd (b.rnd (b.prod 214 k.absX
    (max 1 |i.y|)
      + Machine.tinyC) + b.prod 215 |i.y| i.r)))), 1, 0, b.trig k.S k.C 0 i.y, b.rnd (b.up 216 (b.rnd (k.relT
      + b.rnd (b.rnd (b.prod 214 k.absX (max 1 |i.y|) + Machine.tinyC) + b.prod 215 |i.y| i.r)))), 1, 1⟩ := by
    change b.gaSharedOne k e i = _
    unfold Machine.gaSharedOne
    dsimp only
    rw [ite_eq_right ne, ite_eq_left hs]
  rw [ve]
  dsimp only
  set X := b.rnd (b.up 216 (b.rnd (k.relT + b.rnd (b.rnd (b.prod 214 k.absX (max 1 |i.y|) + Machine.tinyC)
    + b.prod 215 |i.y| i.r))))
  have m₀ : 0 ≤ k.absX * max 1 |i.y| := by
    have : 0 ≤ k.absX := cA.nonneg
    positivity
  have m₁ : k.absX * max 1 |i.y| ≤ 1 / 2 ^ 70 := by
    calc _ ≤ 1 / 2 ^ 100 * (2 ^ 21 : ℝ) := by
          gcongr; exact max_le (by norm_num) (hy'.trans (by norm_num))
      _ ≤ _ := by norm_num
  have r₂ : i.r * |i.y| ≤ 1 / 2 ^ 28 := by
    calc _ ≤ 1 / 2 ^ 50 * (2 ^ 21 : ℝ) := by gcongr; exact hy'.trans (by norm_num)
      _ ≤ _ := by norm_num
  have r₃ : 0 ≤ i.r * |i.y| := by positivity
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have t₁ : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 70 := by
    calc (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-70 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have g₁ := B'.ge; have g₂ := B'.le
  rw [mul_comm |i.y| i.r] at g₁ g₂
  have fit : ∀ {w t t' : ℝ}, |w - t| ≤ 1.02 * (k.relT * |w| + k.absX * max 1 |i.y| + 2 ^ (-500 : ℤ)) →
      |t| ≤ 1 → |t'| ≤ 1 →
      |t - t'| ≤ i.r * |i.y| → Fits w X 1 t' := by
    intro w t t' c t1 t1' mv
    have w₀ := abs_nonneg w
    have R₀ : 0 ≤ k.relT := cR.nonneg
    have w₁ : k.relT * |w| ≤ 1 / 1000 * |w| := by gcongr
    have w₂ : |w| ≤ 1.0021 := by have := abs_left_le w t; linarith
    have w₃ : k.relT * |w| ≤ k.relT * 1.0021 := by gcongr
    have := abs_sub_le w t t'
    refine ⟨B'.pos, by norm_num, by linarith, by linarith, by linarith [B'.pos], ?_⟩
    rw [hU] at *; linarith
  exact ⟨dc, fit c (abs_cos_le_one _) (abs_cos_le_one _) mc, ds, fit s (abs_sin_le_one _) (abs_sin_le_one _) ms⟩

/-! ## One part of y: the series -/

theorem gaOne_series (b : Build) {k : GaSizes ℝ} (g : k.Good) (e : ℝ × ℝ) {i : GaInput ℝ} {y : ℝ} (h : i.Reads y)
    (hs : i.sq = -1 ∨ i.sq = 0 ∨ i.sq = 1) (hy : i.sq = 0 ∨ |i.y| ≤ 1 / 2) (hy' : |i.y| ≤ 2 ^ 21) :
    let v := b.gaSharedOne k e i
    let z := -(i.sq : ℝ) * y ^ 2
    IsDouble v.C ∧ Fits v.C v.bC v.Cmax (gaCos z) ∧ IsDouble v.SY ∧ Fits v.SY v.bSY v.Smax (gaSin z * y) := by
  intro v z
  have hU := U_val
  have u₀ := U_pos
  have r₀ := h.r_nonneg; have r₁ := h.r_le
  have ay := abs_nonneg i.y
  have two : Calc 0 0 (2 : ℝ) 2 := .of_ge (by norm_num)
  have br := (h.calc_y.prod b 0 h.calc_r).2.1
  have bz := ((((((calc_u.prod b 0 h.calc_y).2.1.prod b 208 h.calc_y).1.add ((two.prod b 0 br).2.1.prod b 209
    h.calc_y).1).rnd b
    (by norm_num) (by norm_num)).up b 207 (by norm_num) (by norm_num)).add calc_tiny).rnd b (by norm_num) (by norm_num)
  have bz' := bz.mono (j := 200) (n := 500) (by norm_num) (by norm_num)
  have ve : v = (let bz := b.rnd (b.up 207 (b.rnd (b.prod 208 (b.rnd (Machine.uC * |i.y|)) |i.y|
        + b.prod 209 (b.rnd (2 * b.rnd (|i.y| * i.r))) |i.y|)) + Machine.tinyC)
      let v := b.gaSmallD k (b.rnd (b.rnd ((-i.sq : ℤ) * i.y) * i.y)) bz
      let m := b.rnd (b.rnd (113 / 100) * |i.y|)
      ⟨e.1, e.2, v.1.1, v.1.2, v.2.1, v.2.2, b.rnd (v.2.1 * i.y),
        b.rnd (b.up 210 (b.rnd (b.rnd (b.prod 211 v.2.2 |i.y| + b.prod 212 (b.rnd (105 / 100)) (b.rnd (|i.y| * i.r)))
          + b.prod 213 Machine.uC m))), b.rnd (113 / 100), m⟩) := by
    change b.gaSharedOne k e i = _
    unfold Machine.gaSharedOne
    dsimp only
    rw [ite_eq_left hy]
  generalize b.rnd (b.up 207 (b.rnd (b.prod 208 (b.rnd (Machine.uC * |i.y|)) |i.y|
        + b.prod 209 (b.rnd (2 * b.rnd (|i.y| * i.r))) |i.y|)) + Machine.tinyC) = bzv at *
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have t₁ := tiny_le
  have a₂ : |i.y| ^ 2 ≤ 2 ^ 42 := by
    calc _ ≤ (2 ^ 21 : ℝ) ^ 2 := by gcongr
      _ = _ := by norm_num
  have a₀ : 0 ≤ |i.y| ^ 2 := by positivity
  have ra₀ : 0 ≤ i.r * |i.y| ^ 2 := by positivity
  have ra : i.r * |i.y| ^ 2 ≤ 1 / 2 ^ 50 * |i.y| ^ 2 := by gcongr
  have te : U * |i.y| * |i.y| + 2 * (|i.y| * i.r) * |i.y| + 2 ^ (-500 : ℤ)
      = U * |i.y| ^ 2 + 2 * (i.r * |i.y| ^ 2) + 2 ^ (-500 : ℤ) := by ring
  rw [te] at bz'
  set T := U * |i.y| ^ 2 + 2 * (i.r * |i.y| ^ 2) + 2 ^ (-500 : ℤ)
  have T₀ : 0 ≤ T := by positivity
  have T₁ : T ≤ 1 / 60 := by
    have : U * |i.y| ^ 2 ≤ U * 2 ^ 42 := by gcongr
    rw [hU] at this
    change U * |i.y| ^ 2 + 2 * (i.r * |i.y| ^ 2) + 2 ^ (-500 : ℤ) ≤ _
    rw [hU]
    linarith
  -- z as computed
  have ex : b.rnd ((-i.sq : ℤ) * i.y) = -(i.sq : ℝ) * i.y := by
    rcases hs with e | e | e <;> rw [e]
    · simp [b.rnd_eq h.double]
    · simp [b.rnd_eq isDouble_zero]
    · simp [b.rnd_neg, b.rnd_eq h.double]
  rw [ex] at ve
  have near : |b.rnd (-(i.sq : ℝ) * i.y * i.y) - z| ≤ 1.01 * T ∧ |b.rnd (-(i.sq : ℝ) * i.y * i.y)| ≤ 1 / 4 := by
    by_cases s₀ : i.sq = 0
    · have : z = 0 := by change -(i.sq : ℝ) * y ^ 2 = 0; rw [s₀]; simp
      rw [this, s₀]
      simp [b.rnd_eq isDouble_zero]; linarith
    · have hy₂ := hy.resolve_left s₀
      have sa : |(-(i.sq : ℝ))| = 1 := by
        rcases hs with e | e | e <;> [skip; exact absurd e s₀; skip] <;> rw [e] <;> simp
      have m : |-(i.sq : ℝ) * i.y * i.y| = |i.y| ^ 2 := by rw [abs_mul, abs_mul, sa]; ring
      have q : IsDouble (1 / 4 : ℝ) := by
        have := isDouble_zpow (e := -2) (by norm_num); norm_num at this ⊢; exact this
      have m₂ : |i.y| ^ 2 ≤ 1 / 4 := by nlinarith
      constructor
      · have r := b.rnd_err (-(i.sq : ℝ) * i.y * i.y)
        rw [m] at r
        have d : |-(i.sq : ℝ) * i.y * i.y - z| ≤ 2.0001 * (i.r * |i.y| ^ 2) := by
          have e : -(i.sq : ℝ) * i.y * i.y - z = -(i.sq : ℝ) * ((i.y - y) * (2 * i.y - (i.y - y))) := by
            change _ - -(i.sq : ℝ) * y ^ 2 = _; ring
          have c := h.close
          have c₂ : |2 * i.y - (i.y - y)| ≤ 2.0001 * |i.y| := by
            have := abs_sub (2 * i.y) (i.y - y)
            rw [abs_mul, abs_two] at this
            have : i.r * |i.y| ≤ 1 / 2 ^ 50 * |i.y| := by gcongr
            linarith
          rw [e, abs_mul, sa, one_mul]
          calc _ ≤ i.r * |i.y| * (2.0001 * |i.y|) := abs_mul_le c c₂
            _ = _ := by ring
        have := abs_sub_le (b.rnd (-(i.sq : ℝ) * i.y * i.y)) (-(i.sq : ℝ) * i.y * i.y) z
        have h5 := Build.η_le_500
        change _ ≤ 1.01 * (U * |i.y| ^ 2 + 2 * (i.r * |i.y| ^ 2) + 2 ^ (-500 : ℤ))
        have : 0 ≤ U * |i.y| ^ 2 := by positivity
        have := η_pos
        linarith
      · have := abs_le.1 (m.trans_le m₂)
        refine abs_le.2 ⟨?_, ?_⟩
        · rw [← b.rnd_eq q, ← b.rnd_neg]; exact b.rnd_mono (by linarith)
        · rw [← b.rnd_eq q]; exact b.rnd_mono (by linarith)
  obtain ⟨d₁, f₁, d₂, cS, eS, mS, mS'⟩ := gaSeries_fits b g near.2 T₀ near.1 T₁ bz'
  rw [ve]
  dsimp only
  set w := b.gaSmallD k (b.rnd (-(i.sq : ℝ) * i.y * i.y)) bzv
  have c₁₁₃ : Calc 1 0 (b.rnd (113 / 100)) (113 / 100) := by
    simpa using (Calc.of_ge (m := 0) (x := (113 / 100 : ℝ)) (by norm_num)).rnd b
  have c₁₀₅ : Calc 1 0 (b.rnd (105 / 100)) (105 / 100) := by
    simpa using (Calc.of_ge (m := 0) (x := (105 / 100 : ℝ)) (by norm_num)).rnd b
  have M := (c₁₁₃.prod b 0 h.calc_y).2.1
  have S₃ := g.lowS; have S₂ := g.errS.2
  have cS' : Calc 300 60 w.2.2 (k.errS + 0.17 * T) := cS
  have B := (((((cS'.prod b 211 h.calc_y).1.add (c₁₀₅.prod b 212 br).1).rnd b (by norm_num) (by norm_num)).add
    (calc_u.prod b 213 M).1).rnd b (by norm_num) (by norm_num)).up b 210 (by norm_num) (by norm_num) |>.rnd b
    (by norm_num) (by norm_num)
  have B' := B.mono (j := 400) (n := 500) (by norm_num) (by norm_num)
  have g₁ := B'.ge; have g₂ := B'.le; have m₁ := M.ge; have m₂ := M.le
  have T' : 0 ≤ T * |i.y| := by positivity
  have T'' : T * |i.y| ≤ 1 / 60 * |i.y| := by gcongr
  have eA : 0 ≤ k.errS * |i.y| := by have : 0 ≤ k.errS := by linarith
                                     positivity
  have eA' : k.errS * |i.y| ≤ 1 / 1000 * |i.y| := by gcongr
  have uA : 1.05 * U * |i.y| ≤ k.errS * |i.y| := by gcongr
  have uA₀ : 0 ≤ U * |i.y| := by positivity
  have uA₁ : U * |i.y| ≤ 1e-9 * |i.y| := by gcongr; rw [hU]; norm_num
  have rA₀ : 0 ≤ i.r * |i.y| := by positivity
  have rA₁ : i.r * |i.y| ≤ 1e-9 * |i.y| := by gcongr; exact r₁.trans (by norm_num)
  have te₂ : (k.errS + 0.17 * T) * |i.y| + 105 / 100 * (|i.y| * i.r) + U * (113 / 100 * |i.y|)
      = k.errS * |i.y| + 0.17 * (T * |i.y|) + 1.05 * (i.r * |i.y|) + 1.13 * (U * |i.y|) := by ring
  rw [te₂] at g₁ g₂
  refine ⟨d₁, f₁, b.rnd_double _, ?_⟩
  -- the rounding of S·y, 0 for y = 0
  have rd : |b.rnd (w.2.1 * i.y) - w.2.1 * i.y| ≤ 1.045 * (U * |i.y|) := by
    rcases h.far with e | e
    · rw [e]; simp [b.rnd_eq isDouble_zero]
    · have r := b.rnd_err (w.2.1 * i.y)
      rw [abs_mul] at r
      have : U * (|w.2.1| * |i.y|) ≤ 1.0434 * (U * |i.y|) := by
        calc _ ≤ U * (1.0434 * |i.y|) := by gcongr
          _ = _ := by ring
      have : η ≤ 0.001 * (U * |i.y|) := by
        have q : (2 : ℝ) ^ (-300 : ℤ) ≤ U * |i.y| := by
          calc (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-253 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = U * 2 ^ (-200 : ℤ) := by unfold U; rw [← zpow_add₀ (by norm_num)]; norm_num
            _ ≤ _ := by gcongr
        have q' : (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have := Build.η_le_500
        have := η_pos
        generalize (2 : ℝ) ^ (-500 : ℤ) = P at *
        linarith
      linarith
  have move : |w.2.1 * i.y - gaSin z * y| ≤ 1.06 * (k.errS * |i.y| + 0.17 * (T * |i.y|)) + 1.0458 * (i.r * |i.y|) := by
    rw [show w.2.1 * i.y - gaSin z * y = (w.2.1 - gaSin z) * i.y + gaSin z * (i.y - y) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_mul_le eS (le_refl |i.y|)
    have c := abs_mul_le mS h.close
    linarith
  have close := abs_sub_le (b.rnd (w.2.1 * i.y)) (w.2.1 * i.y) (gaSin z * y)
  have big : |b.rnd (w.2.1 * i.y)| ≤ 1.04341 * |i.y| := by
    have := abs_left_le (b.rnd (w.2.1 * i.y)) (w.2.1 * i.y)
    have m : |w.2.1 * i.y| ≤ 1.0434 * |i.y| := abs_mul_le mS' le_rfl
    linarith
  refine ⟨B'.pos, M.pos, by linarith, by linarith, ?_, ?_⟩
  · have := abs_right_le (b.rnd (w.2.1 * i.y)) (gaSin z * y); linarith
  · have := mul_le_mul_of_nonneg_left big u₀.le; linarith

/-! ## One part of y: sinh and cosh -/

theorem gaOne_hyp (b : Build) {k : GaSizes ℝ} (g : k.Good) (e : ℝ × ℝ) {i : GaInput ℝ} {y : ℝ} (h : i.Reads y)
    (hs : 0 < i.sq) (hy : 1 / 2 < |i.y|) (hy' : |i.y| ≤ 701) :
    let v := b.gaSharedOne k e i
    IsDouble v.C ∧ Fits v.C v.bC v.Cmax (cosh y) ∧ IsDouble v.SY ∧ Fits v.SY v.bSY v.Smax (sinh y) := by
  intro v
  have hU := U_val
  have u₀ := U_pos
  have r₀ := h.r_nonneg; have r₁ := h.r_le
  have ay := abs_nonneg i.y
  obtain ⟨R₁, R₂⟩ := g.relE; have R₃ := g.lowE
  obtain ⟨c₁, s₁, up, cc, ss⟩ := hyp_values b g h.double.abs (by rwa [abs_abs])
  have ne : ¬(i.sq = 0 ∨ |i.y| ≤ 1 / 2) := by rintro (h | h) <;> [omega; linarith]
  have ve : v = (let rel := b.rnd (k.relE + Machine.uC)
      let c := b.coshValue k.E |i.y|
      let s := b.sinhPlain k.E |i.y|
      let m := b.rnd (c * (1 + 4 * Machine.uC))
      ⟨e.1, e.2, c, b.rnd (b.up 217 (b.rnd (c * b.rnd (b.rnd (rel + 2 * Machine.uC) + b.prod 218 |i.y| i.r)))), 1, 0,
        if i.y < 0 then -s else s,
        b.rnd (b.up 219 (b.rnd (c * b.rnd (b.rnd (rel + b.prod 220 |i.y| i.r) + Machine.uC)))), m, m⟩) := by
    change b.gaSharedOne k e i = _
    unfold Machine.gaSharedOne
    dsimp only
    rw [ite_eq_right ne, ite_eq_right (by omega)]
  have dc : IsDouble (b.coshValue k.E |i.y|) := b.rnd_double _
  have ds : IsDouble (b.sinhPlain k.E |i.y|) := b.rnd_double _
  set c := b.coshValue k.E |i.y|
  set s := b.sinhPlain k.E |i.y|
  have cC : Calc 0 1 c c := .of_ge (by norm_num; linarith)
  have cR : Calc 0 53 k.relE k.relE := .of_mul R₃
  have R := (cR.add calc_u).rnd b (by norm_num) (by norm_num)
  have Y := (h.calc_y.prod b 218 h.calc_r).1
  have Y' := (h.calc_y.prod b 220 h.calc_r).1
  have four : Calc 1 0 (1 + 4 * Machine.uC : ℝ) 1 := by
    rw [uC_eq]
    refine ⟨by norm_num, ?_, .inr (by norm_num; linarith)⟩
    rw [abs_le, hU]; constructor <;> norm_num
  have M := (cC.prod b 0 four).2.1
  have B₁ := (((cC.prod b 0 ((((R.add calc_2u).rnd b (by norm_num) (by norm_num)).add Y).rnd b
    (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)).2.1.up b 217 (by norm_num) (by norm_num)).rnd b
    (by norm_num) (by norm_num)).mono
    (j := 100) (n := 500) (by norm_num) (by norm_num)
  have B₂ := (((cC.prod b 0 ((((R.add Y').rnd b (by norm_num) (by norm_num)).add calc_u).rnd b
    (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)).2.1.up b 219 (by norm_num) (by norm_num)).rnd b
    (by norm_num) (by norm_num)).mono
    (j := 100) (n := 500) (by norm_num) (by norm_num)
  have rA₀ : 0 ≤ i.r * |i.y| := by positivity
  have rA₁ : i.r * |i.y| ≤ 1 / 1e6 := by
    calc _ ≤ 1 / 2 ^ 50 * (701 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  -- the input
  have near : |(|i.y| - |y|)| ≤ i.r * |i.y| := (abs_abs_sub_abs_le_abs_sub _ _).trans h.close
  obtain ⟨mc, ms⟩ := gaHyp_move (near.trans (by linarith))
  rw [cosh_abs y] at mc
  have cp := cosh_pos |i.y|
  have c₀ : 0 ≤ c := by linarith
  have mv : 1.02 * |(|i.y| - |y|)| * cosh |i.y| ≤ 1.0216 * (c * (i.r * |i.y|)) := by
    have q : 0 ≤ c * (i.r * |i.y|) := by positivity
    calc _ ≤ 1.02 * (i.r * |i.y|) * (1.0015 * c) := by gcongr
      _ ≤ _ := by linarith
  have relE₀ : 0 ≤ k.relE := by linarith
  have e₀ : 0 ≤ c * k.relE := by positivity
  have e₁ : c * k.relE ≤ c * (1 / 1000) := by gcongr
  have e₂ : 0 ≤ c * U := by positivity
  have e₃ : c * U ≤ c * 1e-9 := by gcongr; rw [hU]; norm_num
  have e₄ : 0 ≤ c * (i.r * |i.y|) := by positivity
  have e₅ : c * (i.r * |i.y|) ≤ c * (1 / 1e6) := by gcongr
  have e₆ : c * (1.4 * U) ≤ c * k.relE := by gcongr
  have g₁ := B₁.ge; have g₂ := B₁.le; have g₃ := B₂.ge; have g₄ := B₂.le; have m₁ := M.ge; have m₂ := M.le
  rw [show c * (k.relE + U + 2 * U + |i.y| * i.r) = c * k.relE + 3 * (c * U) + c * (i.r * |i.y|) by ring] at g₁ g₂
  rw [show c * (k.relE + U + |i.y| * i.r + U) = c * k.relE + 2 * (c * U) + c * (i.r * |i.y|) by ring] at g₃ g₄
  rw [mul_one] at m₁ m₂
  have sg : |(if i.y < 0 then -s else s) - sinh y| ≤ |s - sinh (|y|)|
      ∧ |(if i.y < 0 then -s else s)| = |s| := by
    -- the sign of y is that of its double
    have y₂ : i.r * |i.y| < |i.y| := by
      have : i.r * |i.y| ≤ 1 / 2 ^ 50 * |i.y| := by gcongr
      linarith
    have cl := abs_lt.1 (h.close.trans_lt y₂)
    split_ifs with n
    · have : y < 0 := by rw [abs_of_neg n] at cl; linarith [cl.1]
      rw [abs_of_neg this, sinh_neg, abs_neg]
      exact ⟨by rw [show -s - sinh y = -(s - -sinh y) by ring, abs_neg], rfl⟩
    · have : 0 ≤ y := by rw [abs_of_nonneg (not_lt.1 n)] at cl; linarith [cl.2]
      rw [abs_of_nonneg this]; exact ⟨le_rfl, rfl⟩
  have t₁ := abs_sub_le c (cosh |i.y|) (cosh y)
  have t₂ := abs_sub_le s (sinh |i.y|) (sinh (|y|))
  rw [show (1.176 * k.relE + 2.01 * U) * c = 1.176 * (c * k.relE) + 2.01 * (c * U) by ring] at cc ss
  have us : U * |s| ≤ c * U := by rw [mul_comm c]; gcongr
  rw [ve]
  dsimp only
  refine ⟨dc, ⟨B₁.pos, M.pos, by linarith, by linarith, ?_, ?_⟩, ?_, ⟨B₂.pos, M.pos, by linarith, by linarith, ?_, ?_⟩⟩
  · have := abs_right_le c (cosh y); rw [abs_of_nonneg c₀] at this; linarith
  · rw [abs_of_nonneg c₀]; linarith
  · split_ifs
    · exact ds.neg
    · exact ds
  · have := abs_right_le (if i.y < 0 then -s else s) (sinh y); linarith
  · rw [sg.2]; linarith

/-! ## The parts -/

theorem gaSharedOne_scale (b : Build) (k : GaSizes ℝ) (e : ℝ × ℝ) (i : GaInput ℝ) :
    (b.gaSharedOne k e i).E = e.1 ∧ (b.gaSharedOne k e i).bE = e.2 := by
  unfold Machine.gaSharedOne; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
theorem gaSharedMany_scale (b : Build) (k : GaSizes ℝ) (e : ℝ × ℝ) (z bz : ℝ) :
    (b.gaSharedMany k e z bz).E = e.1 ∧ (b.gaSharedMany k e z bz).bE = e.2 := by
  unfold Machine.gaSharedMany; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

/-- **A blade's part**, for two parts or more. -/
theorem gaBladeD_kernel (b : Build) {v : GaShared ℝ} {T t y : ℝ} {i : GaInput ℝ} (e : ScaleFits v.E v.bE T)
    (h : Fits v.S v.bS v.Smax t) {scaled : Bool} (hs : scaled = false → T = 1)
    (hs' : scaled = true → 2 ^ (-500 : ℤ) ≤ v.bE) (hi : i.Reads y) (hy : |i.y| ≤ 2 ^ 21) :
    KernelResult (b.gaBladeD scaled v i).1 (b.gaFinal (b.gaBladeD scaled v i).2) (T * t * y) := by
  have hη := η_pos
  cases scaled with
  | false =>
    rw [hs rfl, one_mul]
    exact blade_kernel b h.done hy ⟨hi.r_nonneg, hi.r_le⟩ hi.close h.bound
      (by change 0.99999 * v.bS - 2 * η ≤ v.bS; linarith [h.bound])
  | true =>
    have E₀ := e.pos; have b₀ := h.bound; have m₀ := h.size; have bE₀ := e.bound
    have x₁ := mul_nonneg E₀ b₀
    have x₂ := mul_nonneg m₀ bE₀
    have x₃ := mul_nonneg bE₀ b₀
    have x₄ := mul_nonneg E₀ m₀
    have ou := one_u b
    have ou₀ : 0 ≤ b.rnd (1 + Machine.uC) := by linarith [ou.1]
    have aE : |v.E| = v.E := abs_of_nonneg E₀
    obtain ⟨p₁, q₁⟩ := prod_low b 243 E₀ b₀
    obtain ⟨p₂, q₂⟩ := prod_low b 244 m₀ bE₀
    obtain ⟨p₃, q₃⟩ := prod_low b 245 bE₀ b₀
    obtain ⟨p₄, q₄⟩ := rnd_low b x₄
    obtain ⟨p₅, q₅⟩ := rnd_low b (mul_nonneg p₄ ou₀)
    obtain ⟨p₆, q₆⟩ := prod_low b 246 (by rw [uC_eq]; exact U_pos.le : (0 : ℝ) ≤ Machine.uC) p₅
    obtain ⟨p₇, q₇⟩ := rnd_low b (add_nonneg p₁ p₂)
    obtain ⟨p₈, q₈⟩ := rnd_low b (add_nonneg p₇ p₃)
    obtain ⟨p₉, q₉⟩ := rnd_low b (add_nonneg p₈ p₆)
    obtain ⟨p₀, q₀⟩ := prod_low b 242 p₉ (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 30)
    have m₁ := mul_le_mul_of_nonneg_left ou.1 p₄
    set m := b.rnd (b.rnd (v.E * v.Smax) * b.rnd (1 + Machine.uC))
    have lm : 0.999999 * (v.E * v.Smax) - 3 * η ≤ m := by linarith
    have lu := mul_le_mul_of_nonneg_left lm U_pos.le
    have ue : U * η ≤ 0.001 * η := by rw [U_val]; linarith
    rw [uC_eq] at q₆ q₉ p₉ q₀ p₀
    have ux := mul_nonneg U_pos.le x₄
    have f := scaled_fits e h (v := b.rnd (v.E * v.S)) (B' := b.up 242 (b.rnd (b.rnd (b.rnd (b.prod 243 v.E v.bS
      + b.prod 244 v.Smax v.bE) + b.prod 245 v.bE v.bS) + b.prod 246 Machine.uC m))) (M := m) (b.rnd_err _)
      (by rw [uC_eq]; unfold Machine.up; exact p₀) p₅ (by rw [uC_eq]; unfold Machine.up; linarith) lm
    have r := blade_kernel b f hy ⟨hi.r_nonneg, hi.r_le⟩ hi.close f.bound (by linarith [f.bound])
    unfold Machine.gaBladeD
    simp only [ite_true, aE]
    exact r

/-- The scalar part of the input: absent, or a double with the number it was read from. -/
def ScalarReads (a : Option (ℝ × ℝ)) (A : ℝ) : Prop :=
  match a with
  | none => A = 0
  | some (a', r) => IsDouble a' ∧ |a'| ≤ 701 ∧ (0 ≤ r ∧ r ≤ 1 / 2 ^ 50) ∧ |a' - A| ≤ r * |a'|

/-- The inputs that the double tier takes: `L` pairs each part's double with its number. `lam_fp` bounds the roots by
2^20 and 700; a double is within 2^-50 of its number. -/
structure GaDomain (L : List (GaInput ℝ × ℝ)) : Prop where
  parts : GaParts L
  count : L.length ≤ 64
  trig : ∀ p ∈ L, p.1.sq < 0 → |p.1.y| ≤ 2 ^ 20 + 1
  hyp : ∀ p ∈ L, 0 < p.1.sq → |p.1.y| ≤ 701
  null : ∀ p ∈ L, |p.1.y| ≤ 2 ^ 21
  sum : sumSq L ≤ 2 ^ 40 + 2 ^ 20
  above : sumZ L ≤ 2 ^ 40 + 2 ^ 20
  below : -sumZ L ≤ 490001

/-- **exp of a multivector in double**: `x = A + Σ yⱼ`, and `z = Σ -sqⱼ yⱼ²`. Each part that `fp_pass` computes
meets what `fp_decide` asks for, in every build: the scalar part `e^A·C(z)`, and `e^A·S(z)·yⱼ`. With `C` and `S` of
`GaExpCore.lean` these are the parts of `exp x`. -/
theorem gaPartD_proved (b : Build) {k : GaSizes ℚ} (hk : k.Ok = true) {a : Option (ℝ × ℝ)} {A : ℝ}
    (ha : ScalarReads a A)
    {L : List (GaInput ℝ × ℝ)} (h : GaDomain L) {zx : Option ℝ} (hz : ∀ z, zx = some z → IsDouble z ∧ z = sumZ L) :
    (let r := b.gaPartD k.real a (L.map (·.1)) zx none;
      KernelResult r.1 (b.gaFinal r.2) (exp A * gaCos (sumZ L)))
    ∧ ∀ p ∈ L, let r := b.gaPartD k.real a (L.map (·.1)) zx (some p.1)
      KernelResult r.1 (b.gaFinal r.2) (exp A * gaSin (sumZ L) * p.2) := by
  have g := GaSizes.good hk
  set K := k.real
  -- e^a
  have sc : ScaleFits (b.gaScaleD K a).1 (b.gaScaleD K a).2 (exp A) ∧ (a.isSome = false → exp A = 1)
      ∧ (a.isSome = true → 2 ^ (-500 : ℤ) ≤ (b.gaScaleD K a).2) := by
    match a, ha with
    | none, ha =>
      have : A = 0 := ha
      rw [this, exp_zero]; exact ⟨scale_one, fun _ => rfl, fun h => by simp at h⟩
    | some (a', r), ha =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := ha
      have := gaScaleD_err b g.E g.relE.1 (by have := g.lowE; have := U_pos; linarith) h₁ h₂ h₃ h₄
      exact ⟨this.1, fun h => by simp at h, fun _ => this.2⟩
  obtain ⟨s₁, s₂, s₃⟩ := sc
  -- two parts or more, and none
  have many : let z := b.gaZ (L.map (·.1)) zx
      let v := b.gaSharedMany K (b.gaScaleD K a) z.1 z.2
      IsDouble v.C ∧ Fits v.C v.bC v.Cmax (gaCos (sumZ L)) ∧ IsDouble v.S ∧ Fits v.S v.bS v.Smax (gaSin (sumZ L)) := by
    intro z v
    obtain ⟨T, zf⟩ : ∃ T, ZFits z.1 z.2 (sumZ L) T := by
      change ∃ T, ZFits (b.gaZ (L.map (·.1)) zx).1 (b.gaZ (L.map (·.1)) zx).2 (sumZ L) T
      rcases Option.eq_none_or_eq_some zx with e | ⟨x, e⟩
      · rw [e]; exact gaZ_fits b L h.parts h.count h.sum
      · obtain ⟨d, e'⟩ := hz x e
        rw [e, ← e']; exact ⟨_, gaZ_exact b _ d⟩
    rcases le_or_gt |z.1| (1 / 4) with c | c
    · exact gaMany_series b g _ zf c
    · rcases le_or_gt 0 z.1 with n | n
      · rw [abs_of_nonneg n] at c; exact gaMany_trig b g _ zf c h.above
      · rw [abs_of_neg n] at c; exact gaMany_hyp b g _ zf (by linarith) h.below
  match L, h, many with
  | [], h, many =>
    obtain ⟨d₁, f₁, -, -⟩ := many
    refine ⟨?_, by simp⟩
    obtain ⟨e₁, e₂⟩ := gaSharedMany_scale b K (b.gaScaleD K a) (b.gaZ (([] : List (GaInput ℝ × ℝ)).map (·.1)) zx).1
      (b.gaZ (([] : List (GaInput ℝ × ℝ)).map (·.1)) zx).2
    exact gaTimesE_kernel b (by rw [e₁, e₂]; exact s₁) d₁ f₁ s₂ (by rw [e₂]; exact s₃)
  | [p], h, _ =>
    obtain ⟨e₁, e₂⟩ := gaSharedOne_scale b K (b.gaScaleD K a) p.1
    obtain ⟨hp, hs⟩ := h.parts p (by simp)
    have sz : sumZ [p] = -(p.1.sq : ℝ) * p.2 ^ 2 := by simp [sumZ]
    have one : let v := b.gaSharedOne K (b.gaScaleD K a) p.1
        IsDouble v.C ∧ Fits v.C v.bC v.Cmax (gaCos (sumZ [p])) ∧ IsDouble v.SY
          ∧ Fits v.SY v.bSY v.Smax (gaSin (sumZ [p]) * p.2) := by
      intro v
      rw [sz]
      by_cases c : p.1.sq = 0 ∨ |p.1.y| ≤ 1 / 2
      · exact gaOne_series b g _ hp hs c (h.null p (by simp))
      · push Not at c
        rcases hs with e | e | e
        · have := gaOne_trig b g (b.gaScaleD K a) hp (by omega) c.2 (h.trig p (by simp) (by omega))
          rw [e, show -((-1 : ℤ) : ℝ) * p.2 ^ 2 = p.2 ^ 2 by push_cast; ring, gaCos_sq, gaSin_sq]
          exact this
        · exact absurd e c.1
        · have := gaOne_hyp b g (b.gaScaleD K a) hp (by omega) c.2 (h.hyp p (by simp) (by omega))
          rw [e, show -((1 : ℤ) : ℝ) * p.2 ^ 2 = -p.2 ^ 2 by push_cast; ring, gaCos_neg_sq, gaSin_neg_sq]
          exact this
    obtain ⟨d₁, f₁, d₂, f₂⟩ := one
    refine ⟨gaTimesE_kernel b (by rw [e₁, e₂]; exact s₁) d₁ f₁ s₂ (by rw [e₂]; exact s₃), ?_⟩
    intro q hq
    obtain rfl : q = p := by simpa using hq
    rw [mul_assoc]
    exact gaTimesE_kernel b (by rw [e₁, e₂]; exact s₁) d₂ f₂ s₂ (by rw [e₂]; exact s₃)
  | p :: q :: L, h, many =>
    obtain ⟨d₁, f₁, -, f₂⟩ := many
    obtain ⟨e₁, e₂⟩ := gaSharedMany_scale b K (b.gaScaleD K a) (b.gaZ ((p :: q :: L).map (·.1)) zx).1
      (b.gaZ ((p :: q :: L).map (·.1)) zx).2
    refine ⟨gaTimesE_kernel b (by rw [e₁, e₂]; exact s₁) d₁ f₁ s₂ (by rw [e₂]; exact s₃), ?_⟩
    intro i hi
    exact gaBladeD_kernel b (by rw [e₁, e₂]; exact s₁) f₂ s₂ (by rw [e₂]; exact s₃) (h.parts i hi).1 (h.null i hi)

/-- What the double tier decides is the correctly rounded part: `sign` is the output part's against its blade. -/
theorem gaPass_decides (b : Build) {o : Out} (ho : o.Small) {k : GaSizes ℚ} (hk : k.Ok = true) {a : Option (ℝ × ℝ)}
    {A : ℝ}
    (ha : ScalarReads a A) {L : List (GaInput ℝ × ℝ)} (h : GaDomain L) {zx : Option ℝ}
    (hz : ∀ z, zx = some z → IsDouble z ∧ z = sumZ L) {sign : ℝ} (hs : sign = 1 ∨ sign = -1)
    {p : Option (GaInput ℝ × ℝ)}
    (hp : ∀ q ∈ p, q ∈ L) {j : ℤ}
    (hj : (let r := b.gaPartD k.real a (L.map (·.1)) zx (p.map (·.1));
      b.fpDecide o (sign * r.1) (b.gaFinal r.2)) = some j) :
    j = round o.mode (o.index (sign * p.elim (exp A * gaCos (sumZ L)) fun q => exp A * gaSin (sumZ L) * q.2)) := by
  obtain ⟨c, s⟩ := gaPartD_proved b hk ha h hz
  have K : let r := b.gaPartD k.real a (L.map (·.1)) zx (p.map (·.1))
      KernelResult r.1 (b.gaFinal r.2) (p.elim (exp A * gaCos (sumZ L)) fun q => exp A * gaSin (sumZ L) * q.2) := by
    cases p with
    | none => exact c
    | some q => exact s q (hp q rfl)
  dsimp only at hj K
  set r := b.gaPartD k.real a (L.map (·.1)) zx (p.map (·.1))
  set y := p.elim (exp A * gaCos (sumZ L)) fun q => exp A * gaSin (sumZ L) * q.2
  obtain ⟨d, B, rl, cl⟩ := K
  have B₀ : 0 ≤ b.gaFinal r.2 := le_trans (by positivity) B
  refine b.fpDecide_sound ho ?_ B ?_ ?_ hj
  · rcases hs with e | e <;> rw [e]
    · rwa [one_mul]
    · rw [neg_one_mul]; exact d.neg
  · rcases hs with e | e <;> rw [e]
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  · rcases hs with e | e <;> rw [e]
    · rw [one_mul, one_mul]; linarith
    · rw [neg_one_mul, neg_one_mul, show -r.1 - -y = -(r.1 - y) by ring, abs_neg]; linarith

end Libq

end
