module

public import Libq.GaExpDoubleKernel

/-!
# exp of a multivector in double: two parts or more

The sum of the squares, its root `λ` and `1/λ`, and with them `C` and `S`.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## z, from the squares -/

/-- `Σ yⱼ²` over the parts whose square is not 0, `Σ -sqⱼ yⱼ²` of the doubles and of the inputs, and `Σ rⱼ yⱼ²`. -/
def sumSq (L : List (GaInput ℝ × ℝ)) : ℝ := (L.map fun p => if p.1.sq = 0 then 0 else |p.1.y| ^ 2).sum
def sumZ' (L : List (GaInput ℝ × ℝ)) : ℝ := (L.map fun p => -(p.1.sq : ℝ) * p.1.y ^ 2).sum
def sumZ (L : List (GaInput ℝ × ℝ)) : ℝ := (L.map fun p => -(p.1.sq : ℝ) * p.2 ^ 2).sum
def sumR (L : List (GaInput ℝ × ℝ)) : ℝ := (L.map fun p => if p.1.sq = 0 then 0 else p.1.r * |p.1.y| ^ 2).sum

/-- What the parts of `y` have to be. -/
def GaParts (L : List (GaInput ℝ × ℝ)) : Prop := ∀ p ∈ L, p.1.Reads p.2 ∧ (p.1.sq = -1 ∨ p.1.sq = 0 ∨ p.1.sq = 1)

theorem gaSquares_err (b : Build) (L : List (GaInput ℝ × ℝ)) (h : GaParts L) (n : L.length ≤ 64) :
    let t := b.gaSquares (L.map (·.1))
    Calc (L.length + 4) 450 t.1 (sumSq L) ∧ Calc (L.length + 4) 450 t.2.2 (sumR L) ∧ IsDouble t.2.1
      ∧ |t.2.1 - sumZ' L| ≤ L.length * (1.0001 * (U * sumSq L) + 2 * η) ∧ |sumZ' L| ≤ sumSq L
      ∧ |sumZ' L - sumZ L| ≤ 2.0001 * sumR L := by
  have hU := U_val
  have u₀ := U_pos
  have hη := η_pos
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨(Calc.zero 450).mono (by norm_num) le_rfl, (Calc.zero 450).mono (by norm_num) le_rfl,
      isDouble_zero, ?_, ?_, ?_⟩ <;>
      simp [Machine.gaSquares, sumSq, sumZ', sumZ, sumR]
  | append_singleton L p ih =>
    have n' : L.length ≤ 63 := by rw [List.length_append, List.length_singleton] at n; omega
    obtain ⟨c₁, c₂, d, e₁, e₂, e₃⟩ := ih (fun q hq => h q (by simp [hq])) (by omega)
    obtain ⟨hp, hs⟩ := h p (by simp)
    have sS : sumSq (L ++ [p]) = sumSq L + if p.1.sq = 0 then 0 else |p.1.y| ^ 2 := by simp [sumSq]
    have sZ' : sumZ' (L ++ [p]) = sumZ' L + -(p.1.sq : ℝ) * p.1.y ^ 2 := by simp [sumZ']
    have sZ : sumZ (L ++ [p]) = sumZ L + -(p.1.sq : ℝ) * p.2 ^ 2 := by simp [sumZ]
    have sR : sumR (L ++ [p]) = sumR L + if p.1.sq = 0 then 0 else p.1.r * |p.1.y| ^ 2 := by simp [sumR]
    have step : b.gaSquares ((L ++ [p]).map (·.1)) = (let t := b.gaSquares (L.map (·.1)); if p.1.sq = 0 then t else
        (b.rnd (p.1.y * p.1.y + t.1), b.rnd (-(p.1.sq : ℝ) * (p.1.y * p.1.y) + t.2.1),
          b.rnd (b.rnd (p.1.r * p.1.y) * p.1.y + t.2.2))) := by
      simp [Machine.gaSquares, List.foldl_append]
    have len : ((L ++ [p]).length : ℝ) = L.length + 1 := by simp
    have N₀ : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
    have N₁ : (L.length : ℝ) ≤ 63 := by exact_mod_cast n'
    have S₀ := c₁.nonneg; have R₀ := c₂.nonneg
    rw [step, len, sS, sZ', sZ, sR]
    set t := b.gaSquares (L.map (·.1))
    dsimp only
    by_cases z : p.1.sq = 0
    · rw [ite_eq_left z, ite_eq_left z, ite_eq_left z, z]
      simp only [Int.cast_zero, neg_zero, zero_mul, add_zero]
      refine ⟨c₁.mono (by linarith) le_rfl, c₂.mono (by linarith) le_rfl, d, e₁.trans ?_, e₂, e₃⟩
      have : 0 ≤ U * sumSq L := by positivity
      nlinarith
    rw [ite_eq_right z, ite_eq_right z, ite_eq_right z]
    dsimp only
    have sa : |(-(p.1.sq : ℝ))| = 1 := by
      rcases hs with e | e | e <;> [skip; exact absurd e z; skip] <;> rw [e] <;> simp
    set A := |p.1.y| ^ 2
    have A₀ : 0 ≤ A := by positivity
    have yy : p.1.y * p.1.y = A := by change _ = |p.1.y| ^ 2; rw [sq_abs]; ring
    have cA : Calc 1 400 A A := by
      have := (hp.calc_y.prod b 0 hp.calc_y).2.2
      rw [show |p.1.y| * |p.1.y| = A by change _ = |p.1.y| ^ 2; ring] at this
      exact this.mono (by norm_num) (by norm_num)
    have cR : Calc 3 450 (b.rnd (p.1.r * p.1.y) * p.1.y) (p.1.r * A) := by
      have := ((hp.calc_r.prod b 0 hp.calc_y).2.1.prod b 0 hp.calc_y).2.2
      have e : b.rnd (p.1.r * |p.1.y|) * |p.1.y| = b.rnd (p.1.r * p.1.y) * p.1.y := by
        rcases abs_cases p.1.y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        rw [mul_neg p.1.r, b.rnd_neg]; ring
      rw [e, show p.1.r * |p.1.y| * |p.1.y| = p.1.r * A by change _ = p.1.r * |p.1.y| ^ 2; ring] at this
      exact this.mono (by norm_num) (by norm_num)
    have m₁ : |(-(p.1.sq : ℝ)) * A| = A := by rw [abs_mul, sa, one_mul, abs_of_nonneg A₀]
    have m₁' : -(p.1.sq : ℝ) * p.1.y ^ 2 = -(p.1.sq : ℝ) * A := by rw [← yy]; ring
    rw [yy, m₁']
    refine ⟨?_, ?_, b.rnd_double _, ?_, ?_, ?_⟩
    · have := ((cA.mono (j := L.length + 4) (n := 450) (by linarith) (by norm_num)).add c₁).rnd b
        ⟨by simp; linarith, by simp; linarith⟩ (by norm_num)
      rw [max_self, max_self, add_comm A (sumSq L)] at this
      exact this.mono (by linarith) le_rfl
    · have := ((cR.mono (j := L.length + 4) (n := 450) (by linarith) (by norm_num)).add c₂).rnd b
        ⟨by simp; linarith, by simp; linarith⟩ (by norm_num)
      rw [max_self, max_self, add_comm _ (sumR L)] at this
      exact this.mono (by linarith) le_rfl
    · have r := b.rnd_err (-(p.1.sq : ℝ) * A + t.2.1)
      have v : |-(p.1.sq : ℝ) * A + t.2.1| ≤ A + sumSq L + |t.2.1 - sumZ' L| := by
        have := abs_left_le t.2.1 (sumZ' L)
        have := abs_add_le (-(p.1.sq : ℝ) * A) t.2.1
        linarith
      have bnd : (L.length : ℝ) * (1.0001 * (U * sumSq L) + 2 * η) ≤ 0.00001 * (sumSq L) + 126 * η := by
        have q : 0 ≤ 1.0001 * (U * sumSq L) + 2 * η := by positivity
        calc _ ≤ 63 * (1.0001 * (U * sumSq L) + 2 * η) := by gcongr
          _ ≤ _ := by rw [hU]; linarith
      have w := mul_le_mul_of_nonneg_left v u₀.le
      have w₂ : U * |t.2.1 - sumZ' L| ≤ U * (0.00001 * sumSq L + 126 * η) := by gcongr; exact e₁.trans bnd
      have w₃ : U * η ≤ 0.0001 * η := by gcongr; rw [hU]; norm_num
      have uA : 0 ≤ U * A := by positivity
      have uS : 0 ≤ U * sumSq L := by positivity
      have NA : 0 ≤ (L.length : ℝ) * (U * A) := by positivity
      rw [show b.rnd (-(p.1.sq : ℝ) * A + t.2.1) - (sumZ' L + -(p.1.sq : ℝ) * A)
        = (b.rnd (-(p.1.sq : ℝ) * A + t.2.1) - (-(p.1.sq : ℝ) * A + t.2.1)) + (t.2.1 - sumZ' L) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith
    · have := abs_add_le (sumZ' L) (-(p.1.sq : ℝ) * A); linarith
    · have q : |-(p.1.sq : ℝ) * A - -(p.1.sq : ℝ) * p.2 ^ 2| ≤ 2.0001 * (p.1.r * A) := by
        have r₁ := hp.r_le; have r₀ := hp.r_nonneg
        have e : -(p.1.sq : ℝ) * A - -(p.1.sq : ℝ) * p.2 ^ 2
            = -(p.1.sq : ℝ) * ((p.1.y - p.2) * (2 * p.1.y - (p.1.y - p.2))) := by rw [← yy]; ring
        have c₂ : |2 * p.1.y - (p.1.y - p.2)| ≤ 2.0001 * |p.1.y| := by
          have := abs_sub (2 * p.1.y) (p.1.y - p.2)
          rw [abs_mul, abs_two] at this
          have : p.1.r * |p.1.y| ≤ 1 / 2 ^ 50 * |p.1.y| := by gcongr
          have := hp.close
          have := abs_nonneg p.1.y
          linarith
        rw [e, abs_mul, sa, one_mul]
        calc _ ≤ p.1.r * |p.1.y| * (2.0001 * |p.1.y|) := abs_mul_le hp.close c₂
          _ = 2.0001 * (p.1.r * |p.1.y| ^ 2) := by ring
      rw [show sumZ' L + -(p.1.sq : ℝ) * A - (sumZ L + -(p.1.sq : ℝ) * p.2 ^ 2)
        = (sumZ' L - sumZ L) + (-(p.1.sq : ℝ) * A - -(p.1.sq : ℝ) * p.2 ^ 2) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith

/-- `z` with its bound: within `1.01·T`, and `T` is what the code computes. -/
structure ZFits (z' bz z T : ℝ) : Prop where
  double : IsDouble z'
  calc_T : Calc 200 500 bz T
  close : |z' - z| ≤ 1.01 * T
  small : T ≤ 1 / 60

theorem gaZ_fits (b : Build) (L : List (GaInput ℝ × ℝ)) (h : GaParts L) (n : L.length ≤ 64)
    (hS : sumSq L ≤ 2 ^ 40 + 2 ^ 20) :
    ∃ T, ZFits (b.gaZ (L.map (·.1)) none).1 (b.gaZ (L.map (·.1)) none).2 (sumZ L) T := by
  obtain ⟨c₁, c₂, d, e₁, -, e₃⟩ := gaSquares_err b L h n
  have hU := U_val
  have u₀ := U_pos
  have hη := η_pos
  have N₀ : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have N₁ : (L.length : ℝ) ≤ 64 := by exact_mod_cast n
  have S₀ := c₁.nonneg; have R₀ := c₂.nonneg
  have t₁ := tiny_le
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  refine ⟨(L.length + 2) * U * sumSq L + 2 * sumR L + 2 ^ (-500 : ℤ), d, ?_, ?_, ?_⟩
  · have cN : Calc 1 53 (b.rnd ((((L.map (·.1)).length + 2 : ℕ) : ℝ) * Machine.uC)) ((L.length + 2) * U) := by
      rw [uC_eq, List.length_map]
      have : Calc 0 53 ((L.length + 2 : ℝ) * U) ((L.length + 2) * U) := .of_mul le_rfl (by linarith)
      simpa using this.rnd b
    have two : Calc 0 0 (2 : ℝ) 2 := .of_ge (by norm_num)
    have k₁ : (0 : ℝ) ≤ L.length + 4 ∧ (L.length + 4 : ℝ) ≤ 400 := ⟨by linarith, by linarith⟩
    have a := (cN.prod b 222 c₁ (by norm_num) k₁).1.mono (j := 80) (n := 503) (by linarith) (by norm_num)
    have c := (two.prod b 223 c₂ (by norm_num) k₁).1.mono (j := 80) (n := 503) (by linarith) (by norm_num)
    have B := (((a.add c).rnd b (by norm_num) (by norm_num)).up b 221 (by norm_num) (by norm_num))
    -- `+ tiny` lifts the sum above 2^-500
    have B' := (B.add calc_tiny).rnd b (by norm_num) (by norm_num)
    refine ⟨B'.nonneg, B'.near.trans ?_, .inr ?_⟩
    · have := B'.nonneg; gcongr; norm_num
    · refine b.zpow_le_rnd ?_
      have := B.pos
      rw [Machine.tinyC, tiny_eq]
      linarith
  · have := abs_sub_le (b.gaSquares (L.map (·.1))).2.1 (sumZ' L) (sumZ L)
    have h5 := Build.η_le_500
    have : (L.length : ℝ) * (1.0001 * (U * sumSq L) + 2 * η) ≤ 1.0001 * (L.length * (U * sumSq L)) + 128 * η := by
      nlinarith
    have : 0 ≤ (L.length : ℝ) * (U * sumSq L) := by positivity
    have : 0 ≤ U * sumSq L := by positivity
    change |(b.gaSquares (L.map (·.1))).2.1 - sumZ L| ≤ _
    linarith
  · have r : sumR L ≤ 1 / 2 ^ 50 * sumSq L := by
      unfold sumR sumSq
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun p hp => ?_
      split_ifs
      · simp
      · have := (h p hp).1.r_le; gcongr
    have : (L.length + 2 : ℝ) * U * sumSq L ≤ 66 * U * (2 ^ 40 + 2 ^ 20) := by gcongr; linarith
    rw [hU] at this ⊢
    generalize (2 : ℝ) ^ (-500 : ℤ) = P at t₁ ⊢
    norm_num at this r t₁ ⊢
    linarith

/-- `z` from the value indices, exactly. -/
theorem gaZ_exact (b : Build) (ys : List (GaInput ℝ)) {z : ℝ} (hz : IsDouble z) :
    ZFits (b.gaZ ys (some z)).1 (b.gaZ ys (some z)).2 z (2 ^ (-500 : ℤ)) := by
  refine ⟨hz, calc_tiny.mono, ?_, tiny_le.trans (by norm_num)⟩
  change |z - z| ≤ _
  rw [sub_self, abs_zero]; positivity

/-! ## λ = √|z| and 1/λ -/

/-- The root `l` of the computed `w' = |z'|` for `√w`, its reciprocal and the bound `bl`, for `w' > 1/4`. `R` is the
largest root. -/
theorem lam_fits (b : Build) {w w' bz T R : ℝ} (hw : 1 / 4 < w') (c : |w' - w| ≤ 1.01 * T) (hT : Calc 200 500 bz T)
    (hT' : T ≤ 1 / 60) (hR : IsDouble R) (hR' : R ≤ 2 ^ 21) (hw' : w' ≤ R ^ 2) (R₀ : 0 ≤ R) :
    let l := b.root w'
    let i := b.rnd (1 / l)
    let bl := b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50) + b.prod 225 Machine.uC l)
    let B := 1 / 2 * T * (1 / l) + U * l
    IsDouble l ∧ 1 / 2 ≤ l ∧ l ≤ R ∧ Calc 1 21 i (1 / l) ∧ Calc 220 600 bl B ∧ B ≤ 0.0168 ∧ |l - √w| ≤ 1.03 * B
      ∧ 0 < √w ∧ |1 / l - 1 / √w| ≤ 1.07 * B * (1 / l) * (1 / l) := by
  intro l i bl B
  have hU := U_val
  have u₀ := U_pos
  have T₀ := hT.nonneg
  have lr : l = b.rnd √w' := b.root_eq w'
  have half : IsDouble (1 / 2 : ℝ) := by
    have := isDouble_zpow (e := -1) (by norm_num); norm_num at this ⊢; exact this
  have q₁ : 1 / 2 ≤ √w' := le_sqrt_of_sq_le (by norm_num; linarith)
  have q₂ : √w' ≤ R := (sqrt_le_sqrt hw').trans_eq (sqrt_sq R₀)
  have l₁ : 1 / 2 ≤ l := by rw [lr, ← b.rnd_eq half]; exact b.rnd_mono q₁
  have l₂ : l ≤ R := by rw [lr, ← b.rnd_eq hR]; exact b.rnd_mono q₂
  have l₀ : 0 < l := by linarith
  have rt := b.rnd_err_normal (x := √w') (by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    refine le_trans ?_ q₁
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num)
  rw [← lr, abs_of_nonneg (sqrt_nonneg _)] at rt
  have cl : Calc 0 1 l l := .of_ge (by norm_num; linarith)
  have ci : Calc 1 21 i (1 / l) := by
    have : Calc 0 21 (1 / l) (1 / l) := .of_ge (by
      rw [zpow_neg, ← one_div]
      exact one_div_le_one_div_of_le l₀ (by exact_mod_cast l₂.trans hR'))
    have := this.rnd b
    rwa [zero_add] at this
  have hf : Calc 0 1 (1 / 2 : ℝ) (1 / 2) := .of_ge (by norm_num)
  have c₅₀ : Calc 1 0 (1 + 1 / 2 ^ 50 : ℝ) 1 := ⟨by norm_num, by norm_num [abs_le], .inr (by norm_num)⟩
  have cB : Calc 220 600 bl B := by
    have := (((((hf.prod b 0 hT).2.1.prod b 0 ci).2.1.prod b 224 c₅₀).1.add (calc_u.prod b 225 cl).1).rnd b
      (by norm_num) (by norm_num)).mono (j := 220) (n := 600) (by norm_num) (by norm_num)
    rwa [mul_one] at this
  -- the root's move, through (√w' − √w)(√w' + √w) = w' − w
  have cw := abs_le.1 c
  have w₁ : 0.9326 * w' ≤ w := by linarith
  have w₀ : 0 ≤ w := by linarith
  have s₁ : 0.965 * √w' ≤ √w := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt (by linarith)]; linarith
  have s₀ : 0 < √w := by linarith
  have move : |√w' - √w| ≤ 0.5141 * T * (1 / √w') := by
    have e : (√w' - √w) * (√w' + √w) = w' - w := by nlinarith [sq_sqrt w₀, sq_sqrt (by linarith : 0 ≤ w')]
    have m : |√w' - √w| * (1.965 * √w') ≤ 1.01 * T := by
      calc _ ≤ |√w' - √w| * (√w' + √w) := by gcongr; linarith
        _ = |w' - w| := by rw [← e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √w' + √w)]
        _ ≤ _ := c
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    linarith
  have inv : 1 / √w' ≤ 1.0001 * (1 / l) := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) l₀]
    have := (abs_le.1 rt).2
    rw [hU] at this; linarith
  have I₀ : 0 < 1 / l := by positivity
  have I₂ : 1 / l ≤ 2 := by rw [div_le_iff₀ l₀]; linarith
  have TI : 0 ≤ T * (1 / l) := by positivity
  have ul : 0 ≤ U * l := by positivity
  have mv : |l - √w| ≤ 1.03 * B := by
    have t := abs_sub_le l √w' √w
    have : 0.5141 * T * (1 / √w') ≤ 0.5141 * T * (1.0001 * (1 / l)) := by gcongr
    have : U * √w' ≤ 1.0001 * (U * l) := by
      have := (abs_le.1 rt).1
      have : √w' ≤ 1.0001 * l := by rw [hU] at this; linarith
      calc _ ≤ U * (1.0001 * l) := by gcongr
        _ = _ := by ring
    change _ ≤ 1.03 * (1 / 2 * T * (1 / l) + U * l)
    linarith
  have B₁ : B ≤ 0.0168 := by
    have a : T * (1 / l) ≤ 1 / 60 * 2 := by gcongr
    have c : U * l ≤ U * 2 ^ 21 := by gcongr; exact l₂.trans hR'
    rw [hU] at c
    change 1 / 2 * T * (1 / l) + U * l ≤ _
    rw [hU]; linarith
  have B₀ : 0 ≤ B := cB.nonneg
  refine ⟨by rw [lr]; exact b.rnd_double _, l₁, l₂, ci, cB, B₁, mv, s₀, ?_⟩
  have s₂ : 0.9653 * l ≤ √w := by linarith [(abs_le.1 mv).2]
  have e : 1 / l - 1 / √w = (√w - l) * (1 / l) * (1 / √w) := by field_simp
  have j : 1 / √w ≤ 1.036 * (1 / l) := by
    rw [mul_one_div, div_le_div_iff₀ s₀ l₀]; linarith
  have j₀ : 0 < 1 / √w := by positivity
  rw [e, abs_mul, abs_mul, abs_of_pos I₀, abs_of_pos j₀, abs_sub_comm]
  calc _ ≤ 1.03 * B * (1 / l) * (1.036 * (1 / l)) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ B * (1 / l) * (1 / l) := by positivity
      linarith

/-! ## Two parts of y or more -/

theorem gaMany_series (b : Build) {k : GaSizes ℝ} (g : k.Good) (e : ℝ × ℝ) {z' bz z T : ℝ} (h : ZFits z' bz z T)
    (hz : |z'| ≤ 1 / 4) :
    let v := b.gaSharedMany k e z' bz
    IsDouble v.C ∧ Fits v.C v.bC v.Cmax (gaCos z) ∧ IsDouble v.S ∧ Fits v.S v.bS v.Smax (gaSin z) := by
  intro v
  obtain ⟨d₁, f₁, d₂, cS, eS, mS, mS'⟩ := gaSeries_fits b g hz h.calc_T.nonneg h.close h.small h.calc_T
  have ve : v = ⟨e.1, e.2, (b.gaSmallD k z' bz).1.1, (b.gaSmallD k z' bz).1.2, (b.gaSmallD k z' bz).2.1,
      (b.gaSmallD k z' bz).2.2, 0, 0, b.rnd (113 / 100), b.rnd (113 / 100)⟩ := by
    change b.gaSharedMany k e z' bz = _
    unfold Machine.gaSharedMany
    rw [ite_eq_left hz]
  rw [ve]
  have c₁₁₃ : Calc 1 0 (b.rnd (113 / 100)) (113 / 100) := by
    simpa using (Calc.of_ge (m := 0) (x := (113 / 100 : ℝ)) (by norm_num)).rnd b
  have m₁ := c₁₁₃.ge; have g₁ := cS.ge; have g₂ := cS.le
  have S₃ := g.lowS; have S₂ := g.errS.2
  have T₀ := h.calc_T.nonneg; have T₁ := h.small
  have u₀ := U_pos
  refine ⟨d₁, f₁, d₂, ⟨cS.pos, c₁₁₃.pos, by linarith, by linarith, by linarith [cS.pos], ?_⟩⟩
  have := mul_le_mul_of_nonneg_left mS' u₀.le
  linarith

set_option maxHeartbeats 1000000 in
theorem gaMany_trig (b : Build) {k : GaSizes ℝ} (g : k.Good) (e : ℝ × ℝ) {z' bz z T : ℝ} (h : ZFits z' bz z T)
    (hz : 1 / 4 < z') (hz' : z ≤ 2 ^ 40 + 2 ^ 20) :
    let v := b.gaSharedMany k e z' bz
    IsDouble v.C ∧ Fits v.C v.bC v.Cmax (gaCos z) ∧ IsDouble v.S ∧ Fits v.S v.bS v.Smax (gaSin z) := by
  intro v
  have hU := U_val
  have u₀ := U_pos
  have az : |z'| = z' := abs_of_pos (by linarith)
  have R : IsDouble (2 ^ 20 + 1 : ℝ) := by
    have := isDouble_int (n := 2 ^ 20 + 1) (by norm_num); norm_num at this ⊢; exact this
  have cl := abs_le.1 h.close; have T₁ := h.small
  obtain ⟨dl, l₁, l₂, ci, cB, B₁, mv, s₀, inv⟩ := lam_fits b (w' := z') (w := z) hz h.close h.calc_T h.small R
    (by norm_num) (by norm_num at *; linarith) (by norm_num)
  have ve : v = (let l := b.root z'
      let i := b.rnd (1 / l)
      let bl := b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50) + b.prod 225 Machine.uC l)
      let x := b.rnd (b.rnd (b.prod 226 k.absX (max 1 l) + Machine.tinyC) + bl)
      let m := b.rnd (i * (1 + 2 * Machine.uC))
      ⟨e.1, e.2, b.trig k.S k.C 1 l, b.rnd (b.up 227 (b.rnd (k.relT + x))), b.rnd (b.trig k.S k.C 0 l * i),
        b.rnd (b.up 228 (b.rnd (b.prod 229 (b.rnd (b.rnd (b.rnd (k.relT + x) + b.prod 230 bl i) * i))
          (b.rnd (1 + Machine.uC))
          + b.prod 231 (2 * Machine.uC) m))), 0, 0, 1, m⟩) := by
    change b.gaSharedMany k e z' bz = _
    unfold Machine.gaSharedMany
    dsimp only
    rw [az, ite_eq_right (by linarith), ite_eq_left (by linarith)]
  set l := b.root z'
  set i := b.rnd (1 / l)
  set bl := b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50) + b.prod 225 Machine.uC l)
  set B := 1 / 2 * T * (1 / l) + U * l
  have l₀ : 0 < l := by linarith
  have al : |l| = l := abs_of_pos l₀
  obtain ⟨T₁, T₂⟩ := g.relT; obtain ⟨A₁, A₂⟩ := g.absX; have T₃ := g.lowT
  obtain ⟨dc, c⟩ := trig_err b g.S g.C 1 dl (by rw [al]; exact l₂) T₁ A₁
  obtain ⟨ds, s⟩ := trig_err b g.S g.C 0 dl (by rw [al]; exact l₂) T₁ A₁
  rw [show l + ((1 : ℤ) : ℝ) * (π / 2) = l + π / 2 by push_cast; ring, sin_add_pi_div_two, al] at c
  rw [show l + ((0 : ℤ) : ℝ) * (π / 2) = l by push_cast; ring, al] at s
  have mc : |cos l - cos √z| ≤ 1.03 * B := (abs_cos_sub_cos_le _ _).trans mv
  have ms : |sin l - sin √z| ≤ 1.03 * B := (abs_sin_sub_sin_le _ _).trans mv
  have z₀ : 0 < z := sqrt_pos.1 s₀
  have gc : gaCos z = cos √z := by unfold gaCos; rw [ite_eq_left z₀.le]
  have gs : gaSin z = sin √z * (1 / √z) := by
    unfold gaSin; rw [ite_eq_right z₀.ne', ite_eq_left z₀, mul_one_div]
  have M : Calc 0 0 (max 1 l) (max 1 l) := .of_ge (by simp)
  have cA : Calc 0 109 k.absX k.absX := .of_mul A₁
  have cR : Calc 0 53 k.relT k.relT := .of_mul T₃
  have X := ((((cA.prod b 226 M).1.add calc_tiny).rnd b (by norm_num) (by norm_num)).add
    cB).rnd b (by norm_num) (by norm_num)
  have RX := (cR.add X).rnd b (by norm_num) (by norm_num)
  have bC := ((RX.up b 227 (by norm_num) (by norm_num)).rnd b (by norm_num) (by norm_num)).mono (j := 300) (n := 600)
    (by norm_num) (by norm_num)
  have two : Calc 1 0 (1 + 2 * Machine.uC : ℝ) 1 := by
    rw [uC_eq]
    refine ⟨by norm_num, ?_, .inr (by norm_num; linarith)⟩
    rw [abs_le, hU]; constructor <;> norm_num
  have cm := (ci.prod b 0 two).2.1
  have RX' : Calc 230 600 (b.rnd (k.relT + b.rnd (b.rnd (b.prod 226 k.absX (max 1 l) + Machine.tinyC) + bl)))
      (k.relT + (k.absX * max 1 l + 2 ^ (-500 : ℤ) + B)) := RX.mono (by norm_num) (by norm_num)
  have inner := ((RX'.add (cB.prod b 230 ci).1).rnd b (by norm_num) (by norm_num)).mono (j := 240) (n := 621)
    (by norm_num) (by norm_num)
  have bS := ((((((inner.prod b 0 ci).2.1.prod b 229 (calc_one_u b)).1.add (calc_2u.prod b 231 cm).1).rnd b
    (by norm_num) (by norm_num)).up b 228 (by norm_num) (by norm_num)).rnd b (by norm_num) (by norm_num)).mono
    (j := 400) (n := 700) (by norm_num) (by norm_num)
  set A := k.absX * max 1 l + 2 ^ (-500 : ℤ)
  have t₁ := tiny_le
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have A₀ : 0 ≤ A := by have := (cA.prod b 0 M).2.2.nonneg; change 0 ≤ k.absX * max 1 l + _; linarith
  have A₃ : A ≤ 1e-6 := by
    have : k.absX * max 1 l ≤ 1 / 2 ^ 100 * (2 ^ 21 : ℝ) := by
      have := cA.nonneg
      gcongr; exact max_le (by norm_num) (l₂.trans (by norm_num))
    change k.absX * max 1 l + _ ≤ _
    have t₂ : (1 : ℝ) / 2 ^ 100 ≤ 1e-7 := by norm_num
    have t₃ : (1 : ℝ) / 2 ^ 100 * 2 ^ 21 ≤ 1e-7 := by norm_num
    linarith only [this, t₁, t₂, t₃]
  have B₀ : 0 ≤ B := cB.nonneg
  have R₀ : 0 ≤ k.relT := cR.nonneg
  -- a computed sine or cosine against its value at √z
  have fit : ∀ {w t t' : ℝ}, |w - t| ≤ 1.02 * (k.relT * |w| + k.absX * max 1 l + 2 ^ (-500 : ℤ)) → |t| ≤ 1 →
      |t - t'| ≤ 1.03 * B → |w - t'| ≤ 1.0222 * (k.relT + A) + 1.03 * B ∧ |w| ≤ 1.0021 := by
    intro w t t' c t1 mv
    have w₀ := abs_nonneg w
    have w₁ : k.relT * |w| ≤ 1 / 1000 * |w| := by gcongr
    have eA : k.absX * max 1 l + 2 ^ (-500 : ℤ) = A := rfl
    have w₂ : |w| ≤ 1.0021 := by have := abs_left_le w t; linarith
    have w₃ : k.relT * |w| ≤ k.relT * 1.0021 := by gcongr
    have := abs_sub_le w t t'
    exact ⟨by linarith, w₂⟩
  obtain ⟨fc, vc⟩ := fit c (abs_cos_le_one _) mc
  obtain ⟨fs, vs⟩ := fit s (abs_sin_le_one _) ms
  have I₀ : 0 < 1 / l := by positivity
  have I₂ : 1 / l ≤ 2 := by rw [div_le_iff₀ l₀]; linarith
  rw [ve, gc, gs]
  dsimp only
  rw [show b.rnd (1 / l) = i from rfl, show b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50)
    + b.prod 225 Machine.uC l) = bl from rfl]
  have g₁ := bC.ge; have g₂ := bC.le; have g₃ := bS.ge; have g₄ := bS.le
  have i₁ := ci.le; have i₂ := ci.ge; have i₀ := ci.pos; have m₁ := cm.ge; have m₂ := cm.le
  set I := 1 / l
  refine ⟨dc, ⟨bC.pos, by norm_num, by linarith, by linarith, ?_, ?_⟩, b.rnd_double _, ?_⟩
  · have := abs_cos_le_one √z; linarith [bC.pos]
  · rw [hU] at *; linarith
  -- the quotient
  have rI : 0 ≤ k.relT * I := by positivity
  have rI' : k.relT * I ≤ 1 / 1000 * I := by gcongr
  have rU : 1.4 * U * I ≤ k.relT * I := by gcongr
  have aI : 0 ≤ A * I := by positivity
  have aI' : A * I ≤ 1e-6 * I := by gcongr
  have bI : 0 ≤ B * I := by positivity
  have bI' : B * I ≤ 0.0168 * I := by gcongr
  have bII : 0 ≤ B * I * I := by positivity
  have bII' : B * I * I ≤ 0.0168 * I * 2 := by gcongr
  have uI : 0 ≤ U * I := by positivity
  have uI' : U * I ≤ 1e-9 * I := by gcongr; rw [hU]; norm_num
  rw [show (k.relT + (A + B) + B * I) * I * 1 + 2 * U * (I * 1)
    = k.relT * I + A * I + B * I + B * I * I + 2 * (U * I) by ring] at g₃ g₄
  rw [mul_one] at m₁ m₂
  have sn := abs_sin_le_one √z
  set S := b.trig k.S k.C 0 l
  have p₁ : |S * i - sin √z * (1 / √z)| ≤ (1.0222 * (k.relT + A) + 1.03 * B) * (I * (1 + 1 * 1e-9)) + U * I
      + 1.07 * B * I * I := by
    rw [show S * i - sin √z * (1 / √z) = (S - sin √z) * i + sin √z * (i - I) + sin √z * (I - 1 / √z) by ring]
    refine (abs_add_three _ _ _).trans ?_
    have a₁ : |(S - sin √z) * i| ≤ (1.0222 * (k.relT + A) + 1.03 * B) * (I * (1 + 1 * 1e-9)) :=
      abs_mul_le fs (by rw [abs_of_nonneg i₀]; exact i₁)
    have a₂ : |i - I| ≤ U * I := by
      have := b.rnd_err_normal (x := I) (by
        rw [abs_of_pos I₀]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-21 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ 1 / l := by
            rw [zpow_neg, ← one_div]
            exact one_div_le_one_div_of_le l₀ (by exact_mod_cast l₂.trans (by norm_num)))
      rwa [abs_of_pos I₀] at this
    have a₃ := abs_mul_le sn a₂
    have a₄ := abs_mul_le sn inv
    linarith
  have p₂ : |S * i| ≤ 1.00211 * I := by
    have := abs_mul_le vs (show |i| ≤ I * (1 + 1 * 1e-9) by rw [abs_of_nonneg i₀]; exact i₁)
    linarith
  have p₃ := b.rnd_err (S * i)
  have p₄ : U * |S * i| ≤ 1.00211 * (U * I) := by
    calc _ ≤ U * (1.00211 * I) := by gcongr
      _ = _ := by ring
  have p₅ : η ≤ 0.001 * (U * I) := by
    have q : (2 : ℝ) ^ (-300 : ℤ) ≤ U * I := by
      calc (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-74 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = U * 2 ^ (-21 : ℤ) := by unfold U; rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := by
          gcongr
          rw [zpow_neg, ← one_div]
          exact one_div_le_one_div_of_le l₀ (by exact_mod_cast l₂.trans (by norm_num))
    have q' : (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := Build.η_le_500
    have := η_pos
    generalize (2 : ℝ) ^ (-500 : ℤ) = P at *
    linarith
  have p₆ := abs_sub_le (b.rnd (S * i)) (S * i) (sin √z * (1 / √z))
  have p₇ := abs_left_le (b.rnd (S * i)) (S * i)
  refine ⟨bS.pos, cm.pos, by linarith, by linarith, ?_, ?_⟩
  · have := abs_mul_le sn (show |1 / √z| ≤ I + 1.07 * B * I * I by
      have := abs_right_le I (1 / √z); rw [abs_of_pos I₀] at this; linarith)
    linarith
  · have := mul_le_mul_of_nonneg_left (show |b.rnd (S * i)| ≤ 1.0022 * I by linarith) u₀.le
    linarith

set_option maxHeartbeats 1000000 in
theorem gaMany_hyp (b : Build) {k : GaSizes ℝ} (g : k.Good) (e : ℝ × ℝ) {z' bz z T : ℝ} (h : ZFits z' bz z T)
    (hz : z' < -(1 / 4)) (hz' : -z ≤ 490001) :
    let v := b.gaSharedMany k e z' bz
    IsDouble v.C ∧ Fits v.C v.bC v.Cmax (gaCos z) ∧ IsDouble v.S ∧ Fits v.S v.bS v.Smax (gaSin z) := by
  intro v
  have hU := U_val
  have u₀ := U_pos
  have az : |z'| = -z' := abs_of_neg (by linarith)
  have R : IsDouble (701 : ℝ) := by
    have := isDouble_int (n := 701) (by norm_num); norm_num at this ⊢; exact this
  have cl := abs_le.1 h.close; have T₁ := h.small
  obtain ⟨dl, l₁, l₂, ci, cB, B₁, mv, s₀, inv⟩ := lam_fits b (w' := -z') (w := -z) (by linarith)
    (by rw [show -z' - -z = -(z' - z) by ring, abs_neg]; exact h.close) h.calc_T h.small R
    (by norm_num) (by norm_num; linarith) (by norm_num)
  have ve : v = (let l := b.root (-z')
      let i := b.rnd (1 / l)
      let bl := b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50) + b.prod 225 Machine.uC l)
      let rel := b.rnd (b.rnd (k.relE + bl) + Machine.uC)
      let c := b.coshValue k.E l
      let m := b.rnd (c * (1 + 4 * Machine.uC))
      let m' := b.rnd (b.rnd (m * i) * (1 + 2 * Machine.uC))
      ⟨e.1, e.2, c, b.rnd (b.up 232 (b.rnd (c * b.rnd (rel + 2 * Machine.uC)))), b.rnd (b.sinhPlain k.E l * i),
        b.rnd (b.up 233 (b.rnd (b.prod 234 (b.rnd (b.rnd (b.prod 235 m (b.rnd (rel + Machine.uC))
          + b.prod 236 (b.rnd (m * bl)) i) * i)) (b.rnd (1 + Machine.uC)) + b.prod 237 (2 * Machine.uC)
          m'))), 0, 0, m, m'⟩) := by
    change b.gaSharedMany k e z' bz = _
    unfold Machine.gaSharedMany
    dsimp only
    rw [az, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  set l := b.root (-z')
  set i := b.rnd (1 / l)
  set bl := b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50) + b.prod 225 Machine.uC l)
  set B := 1 / 2 * T * (1 / l) + U * l
  have l₀ : 0 < l := by linarith
  have al : |l| = l := abs_of_pos l₀
  obtain ⟨R₁, R₂⟩ := g.relE; have R₃ := g.lowE
  obtain ⟨c₁, s₁, up, cc, ss⟩ := hyp_values b g dl (by rw [al]; exact l₂)
  have dc : IsDouble (b.coshValue k.E l) := b.rnd_double _
  have B₀ : 0 ≤ B := cB.nonneg
  obtain ⟨mc, ms⟩ := gaHyp_move (mv.trans (by linarith))
  have z₀ : 0 < -z := sqrt_pos.1 s₀
  have gc : gaCos z = cosh √(-z) := by unfold gaCos; rw [ite_eq_right (by linarith)]
  have gs : gaSin z = sinh √(-z) * (1 / √(-z)) := by
    unfold gaSin; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), mul_one_div]
  rw [ve, gc, gs]
  dsimp only
  rw [show b.rnd (1 / l) = i from rfl, show b.rnd (b.prod 224 (b.rnd (b.rnd (1 / 2 * bz) * i)) (1 + 1 / 2 ^ 50)
    + b.prod 225 Machine.uC l) = bl from rfl]
  set c := b.coshValue k.E l
  set s := b.sinhPlain k.E l
  have c₀ : 0 ≤ c := by linarith
  have mv' : 1.02 * |l - √(-z)| * cosh l ≤ 1.0523 * (c * B) := by
    have q : 0 ≤ c * B := by positivity
    calc _ ≤ 1.02 * (1.03 * B) * (1.0015 * c) := by gcongr
      _ ≤ _ := by linarith
  have cC : Calc 0 1 c c := .of_ge (by norm_num; linarith)
  have cR : Calc 0 53 k.relE k.relE := .of_mul R₃
  have four : Calc 1 0 (1 + 4 * Machine.uC : ℝ) 1 := by
    rw [uC_eq]
    refine ⟨by norm_num, ?_, .inr (by norm_num; linarith)⟩
    rw [abs_le, hU]; constructor <;> norm_num
  have two : Calc 1 0 (1 + 2 * Machine.uC : ℝ) 1 := by
    rw [uC_eq]
    refine ⟨by norm_num, ?_, .inr (by norm_num; linarith)⟩
    rw [abs_le, hU]; constructor <;> norm_num
  have M := (cC.prod b 0 four).2.1.mono (j := 10) (n := 1) (by norm_num) (by norm_num)
  rw [mul_one] at M
  have M' := ((M.prod b 0 ci).2.1.prod b 0 two).2.1.mono (j := 20) (n := 22) (by norm_num) (by norm_num)
  rw [mul_one] at M'
  have rel : Calc 230 600 (b.rnd (b.rnd (k.relE + bl) + Machine.uC)) (k.relE + B + U) :=
    ((((cR.add cB).rnd b (by norm_num) (by norm_num)).add calc_u).rnd b (by norm_num) (by norm_num)).mono
      (by norm_num) (by norm_num)
  have rel₂ := ((rel.add calc_2u).rnd b (by norm_num) (by norm_num)).mono (j := 232) (n := 600)
    (by norm_num) (by norm_num)
  have rel₁ := ((rel.add calc_u).rnd b (by norm_num) (by norm_num)).mono (j := 232) (n := 600)
    (by norm_num) (by norm_num)
  have bC := (((cC.prod b 0 rel₂).2.1.up b 232 (by norm_num) (by norm_num)).rnd b (by norm_num) (by norm_num)).mono
    (j := 300) (n := 601) (by norm_num) (by norm_num)
  have in₁ := (((M.prod b 235 rel₁).1.add ((M.prod b 0 cB).2.1.prod b 236 ci).1).rnd b (by norm_num) (by norm_num)).mono
    (j := 260) (n := 630) (by norm_num) (by norm_num)
  have bS := ((((((in₁.prod b 0 ci).2.1.prod b 234 (calc_one_u b)).1.add (calc_2u.prod b 237 M').1).rnd b
    (by norm_num) (by norm_num)).up b 233 (by norm_num) (by norm_num)).rnd b (by norm_num) (by norm_num)).mono
    (j := 400) (n := 700) (by norm_num) (by norm_num)
  have g₁ := bC.ge; have g₂ := bC.le; have g₃ := bS.ge; have g₄ := bS.le
  have m₁ := M.ge; have m₂ := M.le; have m₃ := M'.ge; have m₄ := M'.le
  have i₁ := ci.le; have i₀ := ci.pos
  have relE₀ : 0 ≤ k.relE := cR.nonneg
  have e₀ : 0 ≤ c * k.relE := by positivity
  have e₁ : c * k.relE ≤ c * (1 / 1000) := by gcongr
  have e₂ : 0 ≤ c * U := by positivity
  have e₃ : c * U ≤ c * 1e-9 := by gcongr; rw [hU]; norm_num
  have e₄ : 0 ≤ c * B := by positivity
  have e₅ : c * B ≤ c * 0.0168 := by gcongr
  have e₆ : c * (1.4 * U) ≤ c * k.relE := by gcongr
  rw [show (1.176 * k.relE + 2.01 * U) * c = 1.176 * (c * k.relE) + 2.01 * (c * U) by ring] at cc ss
  have t₁ := abs_sub_le c (cosh l) (cosh √(-z))
  have t₂ := abs_sub_le s (sinh l) (sinh √(-z))
  rw [show c * (k.relE + B + U + 2 * U) = c * k.relE + c * B + 3 * (c * U) by ring] at g₁ g₂
  refine ⟨dc, ⟨bC.pos, M.pos, by linarith, by linarith, ?_, ?_⟩, b.rnd_double _, ?_⟩
  · have := abs_right_le c (cosh √(-z)); rw [abs_of_nonneg c₀] at this; linarith
  · rw [abs_of_nonneg c₀]; linarith
  -- the quotient
  have I₀ : 0 < 1 / l := by positivity
  have I₂ : 1 / l ≤ 2 := by rw [div_le_iff₀ l₀]; linarith
  have I₃ : (2 : ℝ) ^ (-21 : ℤ) ≤ 1 / l := by
    rw [zpow_neg, ← one_div]
    exact one_div_le_one_div_of_le l₀ (by exact_mod_cast l₂.trans (by norm_num))
  set I := 1 / l
  have cI : 0 ≤ c * I := by positivity
  have f₀ : 0 ≤ c * k.relE * I := by positivity
  have f₁ : c * k.relE * I ≤ c * (1 / 1000) * I := by gcongr
  have f₂ : 0 ≤ c * U * I := by positivity
  have f₃ : c * U * I ≤ c * 1e-9 * I := by gcongr
  have f₄ : 0 ≤ c * B * I := by positivity
  have f₅ : c * B * I ≤ c * 0.0168 * I := by gcongr
  have f₆ : c * (1.4 * U) * I ≤ c * k.relE * I := by gcongr
  have f₇ : 0 ≤ c * B * I * I := by positivity
  have f₈ : c * B * I * I ≤ c * 0.0168 * I * 2 := by gcongr
  rw [show (c * (k.relE + B + U + U) + c * B * I) * I * 1 + 2 * U * (c * I)
    = c * k.relE * I + c * B * I + 4 * (c * U * I) + c * B * I * I by ring] at g₃ g₄
  have sb : |sinh √(-z)| ≤ 1.02 * c := by have := abs_right_le s (sinh √(-z)); linarith
  have sd : |s - sinh √(-z)| ≤ 1.176 * (c * k.relE) + 2.01 * (c * U) + 1.0523 * (c * B) := by linarith
  have ab : |i| ≤ I * (1 + 1 * 1e-9) := by rw [abs_of_nonneg i₀]; exact i₁
  have p₁ : |s * i - sinh √(-z) * (1 / √(-z))|
      ≤ (1.176 * (c * k.relE) + 2.01 * (c * U) + 1.0523 * (c * B)) * (I * (1 + 1 * 1e-9)) + 1.02 * c * (U * I)
        + 1.02 * c * (1.07 * B * I * I) := by
    rw [show s * i - sinh √(-z) * (1 / √(-z))
      = (s - sinh √(-z)) * i + sinh √(-z) * (i - I) + sinh √(-z) * (I - 1 / √(-z)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    have a₁ := abs_mul_le sd ab
    have a₂ : |i - I| ≤ U * I := by
      have := b.rnd_err_normal (x := I) (by
        rw [abs_of_pos I₀]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans I₃)
      rwa [abs_of_pos I₀] at this
    have a₃ := abs_mul_le sb a₂
    have a₄ := abs_mul_le sb inv
    linarith
  have p₂ : |s * i| ≤ 1.00001 * (c * I) := by
    have := abs_mul_le s₁ ab
    linarith
  have p₃ := b.rnd_err (s * i)
  have p₄ : U * |s * i| ≤ 1.00001 * (c * U * I) := by
    calc _ ≤ U * (1.00001 * (c * I)) := by gcongr
      _ = _ := by ring
  have p₅ : η ≤ 0.002 * (c * U * I) := by
    have q : (2 : ℝ) ^ (-300 : ℤ) ≤ U * I := by
      calc (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-74 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = U * 2 ^ (-21 : ℤ) := by unfold U; rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := by gcongr
    have q' : (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have q'' : 0.99 * (U * I) ≤ c * U * I := by rw [mul_assoc]; gcongr
    have := Build.η_le_500
    have := η_pos
    generalize (2 : ℝ) ^ (-500 : ℤ) = P at *
    linarith
  have p₆ := abs_sub_le (b.rnd (s * i)) (s * i) (sinh √(-z) * (1 / √(-z)))
  have p₇ := abs_left_le (b.rnd (s * i)) (s * i)
  have p₈ := abs_right_le (b.rnd (s * i)) (sinh √(-z) * (1 / √(-z)))
  refine ⟨bS.pos, M'.pos, by linarith, by linarith, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left (show |b.rnd (s * i)| ≤ 1.0001 * (c * I) by linarith) u₀.le
  linarith

end Libq

end
