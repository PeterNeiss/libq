module

public import Libq.AsinDDK

/-!
# The tail of the lean double-double kernel of asin

asin d − d.hi from its series of six terms and d's low part, as `lean::arc_value` forms them.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The series of asin d -/

/-- `lean_asin_c` exactly: the series of (asin d − d)/d³ in d². -/
def leanP : List ℚ := [1 / 6, 3 / 40, 5 / 112, 35 / 1152, 63 / 2816]

theorem asinTaylor_six : asinTaylor 6 = 1 :: leanP := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem binFacts_six : binFacts 6 = true := by decide +kernel

/-- asin x = x + x³·P(x²) within 1.155·|x|^13/13 for |x| ≤ 1/2. -/
theorem asin_series6 {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |arcsin x - (x + x ^ 3 * evalP leanP (x ^ 2))| ≤ 1.155 * |x| ^ 13 / 13 := by
  have e : ∀ y : ℝ, asinSum 6 y = y + y ^ 3 * evalP leanP (y ^ 2) := fun y => by
    rw [asinSum_eval, asinTaylor_six, evalP]; push_cast; ring
  have pos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |arcsin y - (y + y ^ 3 * evalP leanP (y ^ 2))| ≤ 1.155 * y ^ 13 / 13 :=
    fun y y₀ y₁ => by
      obtain ⟨l, r⟩ := arcsin_sub_asinSum binFacts_six y₀ y₁
      rw [← e, abs_of_nonneg l]; norm_num at r ⊢; linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢; exact pos x h hx
  · rw [abs_of_nonpos h] at hx ⊢
    have := pos (-x) (by linarith) hx
    rw [arcsin_neg, neg_sq] at this
    tri

/-- 1/√(1 − y) = 1 + y/2 within 0.3755·y² for 0 ≤ y ≤ 4·10^-4. -/
theorem invSqrt_near {y : ℝ} (y₀ : 0 ≤ y) (y₁ : y ≤ 4e-4) : |1 / √(1 - y) - (1 + y / 2)| ≤ 0.3755 * y ^ 2 := by
  set s := √(1 - y)
  have ss : s ^ 2 = 1 - y := sq_sqrt (by linarith)
  have s₀ : 0.9997 ≤ s := le_sqrt_of_sq_le (by linarith)
  set q := s * (1 + y / 2)
  have qq : q ^ 2 = 1 - 3 / 4 * y ^ 2 - y ^ 3 / 4 := by simp only [q]; rw [mul_pow, ss]; ring
  have q₀ : 0.999 ≤ q := by simp only [q]; nlinarith
  have q₁ : q ≤ 1 := by nlinarith
  have e : 1 / s - (1 + y / 2) = (1 - q) / s := by simp only [q]; field_simp
  rw [e, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

/-- asin(x + e) = asin x + e/√(1 − x²) within 0.04·e² for small x and e. -/
theorem asin_shift {x e : ℝ} (hx : |x| ≤ 0.0174) (he : |e| ≤ 1e-12) :
    |arcsin (x + e) - arcsin x - e / √(1 - x ^ 2)| ≤ 0.04 * e ^ 2 := by
  obtain ⟨x₁, x₂⟩ := abs_le.1 hx
  obtain ⟨e₁, e₂⟩ := abs_le.1 he
  have g : ∀ ξ : ℝ, |ξ - x| ≤ |e| → |1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)| ≤ 0.04 * |e| := fun ξ hξ => by
    obtain ⟨k₁, k₂⟩ := abs_le.1 hξ
    have A : 0.9998 ≤ √(1 - ξ ^ 2) := le_sqrt_of_sq_le (by nlinarith [abs_nonneg e])
    have B : 0.9998 ≤ √(1 - x ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    have m := sqrt_move (s := 1 - ξ ^ 2) (q := 1 - x ^ 2) (by nlinarith [abs_nonneg e]) (by nlinarith)
    have r : 1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2) = (√(1 - x ^ 2) - √(1 - ξ ^ 2)) / (√(1 - ξ ^ 2) * √(1 - x ^ 2)) := by
      field_simp
    have P₀ : 0 < √(1 - ξ ^ 2) * √(1 - x ^ 2) := by positivity
    rw [r, abs_div, abs_of_pos P₀, abs_sub_comm, div_le_iff₀ P₀]
    have t : |(1 - ξ ^ 2) - (1 - x ^ 2)| ≤ |e| * 0.035 := by
      rw [show (1 - ξ ^ 2) - (1 - x ^ 2) = (x - ξ) * (x + ξ) by ring, abs_mul]
      have : |x + ξ| ≤ 0.035 := by rw [abs_le]; constructor <;> nlinarith [abs_nonneg e]
      rw [abs_sub_comm]; exact mul_le_mul hξ this (abs_nonneg _) (abs_nonneg _)
    have m' : |√(1 - ξ ^ 2) - √(1 - x ^ 2)| ≤ |e| * 0.035 / 0.9998 :=
      m.trans (div_le_div₀ (by positivity) t (by norm_num) B)
    have : 0.04 * |e| * (0.9998 * 0.9998) ≤ 0.04 * |e| * (√(1 - ξ ^ 2) * √(1 - x ^ 2)) := by
      gcongr
    have : |e| * 0.035 / 0.9998 ≤ 0.04 * |e| * (0.9998 * 0.9998) := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg e]
    linarith
  rcases lt_trichotomy e 0 with h | rfl | h
  · obtain ⟨ξ, ⟨c₁, c₂⟩, hc⟩ := exists_hasDerivAt_eq_slope arcsin (fun y => 1 / √(1 - y ^ 2)) (by linarith : x + e < x)
      continuous_arcsin.continuousOn fun y hy => hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])
    have k : arcsin (x + e) - arcsin x = e * (1 / √(1 - ξ ^ 2)) := by
      have : e ≠ 0 := by linarith
      rw [hc, show x - (x + e) = -e by ring]; field_simp; ring
    have gξ := g ξ (by rw [abs_le, abs_of_neg h]; constructor <;> linarith)
    rw [k, show e * (1 / √(1 - ξ ^ 2)) - e / √(1 - x ^ 2) = e * (1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)) by ring,
      abs_mul]
    calc |e| * |1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)| ≤ |e| * (0.04 * |e|) := by gcongr
      _ = 0.04 * e ^ 2 := by rw [← sq_abs e]; ring
  · simp
  · obtain ⟨ξ, ⟨c₁, c₂⟩, hc⟩ := exists_hasDerivAt_eq_slope arcsin (fun y => 1 / √(1 - y ^ 2)) (by linarith : x < x + e)
      continuous_arcsin.continuousOn fun y hy => hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])
    have k : arcsin (x + e) - arcsin x = e * (1 / √(1 - ξ ^ 2)) := by
      rw [hc, show x + e - x = e by ring]; field_simp
    have gξ := g ξ (by rw [abs_le, abs_of_pos h]; constructor <;> linarith)
    rw [k, show e * (1 / √(1 - ξ ^ 2)) - e / √(1 - x ^ 2) = e * (1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)) by ring,
      abs_mul]
    calc |e| * |1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)| ≤ |e| * (0.04 * |e|) := by gcongr
      _ = 0.04 * e ^ 2 := by rw [← sq_abs e]; ring

/-! ## The tail as the code computes it -/

def asinA (k : ℕ) : ℚ := leanP.getD k 0

theorem leanAsinCoef_err (b : Build) {k : ℕ} (hk : k < 5) :
    |b.leanAsinCoef k - (asinA k : ℝ)| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * |((asinA k : ℚ) : ℝ)| := by
  have e : ((leanAsinNum k : ℚ) : ℝ) / ((leanAsinDen k : ℚ) : ℝ) = ((asinA k : ℚ) : ℝ) := by
    rw [← Rat.cast_div]; congr 1; interval_cases k <;> rfl
  have big : (1 / 50 : ℝ) ≤ |((asinA k : ℚ) : ℝ)| := by
    have : (1 / 50 : ℚ) ≤ |asinA k| := by interval_cases k <;> decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this
    rwa [Rat.cast_abs, show ((1 / 50 : ℚ) : ℝ) = 1 / 50 by norm_num] at this
  unfold Machine.leanAsinCoef
  rw [e]
  have r := b.rnd_err ((asinA k : ℚ) : ℝ); have ηs := η_le_UU
  rw [Rat.cast_mul, u_cast]
  tri

/-- dl's share dl·(1 + t/2), rounded, and the series' d·t·P(t), which the code's last fma takes unrounded. -/
noncomputable def arcE (b : Build) (dh dl : ℝ) : ℝ := b.rnd (dl * (1 / 2 * b.rnd (dh * dh)) + dl)
noncomputable def arcC (b : Build) (dh : ℝ) : ℝ :=
  let t := b.rnd (dh * dh)
  b.rnd (dh * t) * b.horner b.leanAsinCoef t 5 0

/-- `leanAsinCoef`'s polynomial with N of its terms, at the rounded square t of d: 4 for the quick kernel, 5 for the lean one. -/
theorem leanAsin_horner (b : Build) {N : ℕ} (hN : N = 4 ∨ N = 5) {t z : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 2.9929e-4)
    (tz' : |t - z| ≤ 2.9931e-4 * U) :
    |b.horner b.leanAsinCoef t N 0 - polyFrom (fun k => ((asinA k : ℚ) : ℝ)) z N 0| ≤ 0.334 * U
      ∧ |b.horner b.leanAsinCoef t N 0| ≤ 0.16671 := by
  have tz : |t - z| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_mul, u_cast]; push_cast; have := U_pos; norm_num at tz' ⊢; linarith
  have zz : |z| ≤ (((173 / 10000) ^ 2 : ℚ) : ℝ) := by rw [abs_of_nonneg z₀]; push_cast; norm_num at z₁ ⊢; linarith
  obtain ⟨hm, he⟩ := horner_le (a' := 0.1667) (e' := 0.334)
    (horner_err b (c := b.leanAsinCoef) (a := asinA) (e := fun _ => 10001 / 10000 * u) (by norm_num) (by norm_num [u])
      (fun _ => by norm_num [u]) zz tz N 0 (fun i hi => by simpa using leanAsinCoef_err b (k := 0 + i) (by omega)))
    (1667 / 10000) (334 / 1000) (by rcases hN with rfl | rfl <;> decide +kernel)
  exact ⟨he, by tri⟩

set_option maxHeartbeats 1000000 in
/-- **asin's tail**, for both kernels that use it, with 5 or with 4 coefficients: dh, the low part's share F and
d³·P(d²) as computed, against asin D. The last term is what the shorter polynomial leaves out. -/
theorem arcTail_parts (b : Build) {N : ℕ} (hN : N = 4 ∨ N = 5) {dh dl D : ℝ} (dh₁ : |dh| ≤ 0.0173) (dl₁ : |dl| ≤ 1e-12)
    (hD : |dh + dl - D| ≤ 2.3e-22) :
    |dh + b.rnd (dl * (1 / 2 * b.rnd (dh * dh)) + dl) + b.rnd (dh * b.rnd (dh * dh)) * b.horner b.leanAsinCoef (b.rnd (dh * dh)) N 0
          - arcsin D|
        ≤ 3.46e-6 * U + 1.3e-24 + 0.3755 * (|dl| * dh ^ 4) + 1.0003 * |dh + dl - D|
          + |dh ^ 3 * (evalP leanP (dh * dh) - polyFrom (fun k => ((asinA k : ℚ) : ℝ)) (dh * dh) N 0)|
      ∧ |b.horner b.leanAsinCoef (b.rnd (dh * dh)) N 0| ≤ 0.16671
      ∧ |b.rnd (dh * b.rnd (dh * dh)) * b.horner b.leanAsinCoef (b.rnd (dh * dh)) N 0| ≤ 0.16672 * |dh| ^ 3 + η
      ∧ |b.rnd (dl * (1 / 2 * b.rnd (dh * dh)) + dl)| ≤ 1.00021 * |dl| + η := by
  have hη := η_pos
  set z := dh * dh with hz
  have zsq : z = dh ^ 2 := by rw [hz]; ring
  have z₀ : 0 ≤ z := mul_self_nonneg dh
  have za : |z| = z := abs_of_nonneg z₀
  have z₁ : z ≤ 2.9929e-4 := by rw [← za]; exact (abs_mul_le dh₁ dh₁).trans (by norm_num)
  have te := b.rnd_err z
  set t := b.rnd z
  have tz : |t - z| ≤ U * z + η := by rwa [za] at te
  have tz' : |t - z| ≤ 2.9931e-4 * U := by tri
  obtain ⟨he, hP⟩ := leanAsin_horner b hN z₀ z₁ tz'
  set h := b.horner b.leanAsinCoef t N 0
  set P := polyFrom (fun k => ((asinA k : ℚ) : ℝ)) z N 0
  have t₁ : |t| ≤ 2.99291e-4 := by tri
  have dz := abs_mul_le dh₁ t₁
  have d3 := abs_mul_le dh₁ (za.trans_le z₁)
  have p₁ := b.rnd_err (dh * t)
  set p5 := b.rnd (dh * t)
  have p5r : |p5| ≤ 1.00001 * |dh| ^ 3 + 1.1 * η := by
    have a : |dh * t| ≤ |dh| ^ 3 * (1 + U) + 0.0173 * η := by
      have : |t| ≤ z * (1 + U) + η := by tri
      calc _ ≤ |dh| * (z * (1 + U) + η) := by rw [abs_mul]; gcongr
        _ = |dh| ^ 3 * (1 + U) + |dh| * η := by rw [hz, ← abs_mul_abs_self dh]; ring
        _ ≤ _ := by gcongr
    have := pow_nonneg (abs_nonneg dh) 3
    tri
  -- the low part's share
  have x₁ : |dl * (1 / 2 * t) + dl| ≤ 1.0002 * |dl| := by
    rw [show dl * (1 / 2 * t) + dl = (1 + t / 2) * dl by ring, abs_mul]
    gcongr
    have := abs_le.1 t₁; rw [abs_le]; constructor <;> linarith
  have f₁ := b.rnd_err (dl * (1 / 2 * t) + dl)
  set F := b.rnd (dl * (1 / 2 * t) + dl)
  refine ⟨?_, hP, ?_, by tri⟩
  swap
  · rw [abs_mul]
    calc |p5| * |h| ≤ (1.00001 * |dh| ^ 3 + 1.1 * η) * 0.16671 := by gcongr
      _ ≤ _ := by linarith [pow_nonneg (abs_nonneg dh) 3]
  -- the mathematics
  have D₁ : |dh + dl| ≤ 0.01731 := by tri
  have sh₁ := asin_shift (x := dh + dl) (e := D - (dh + dl)) (by linarith) (by rw [abs_sub_comm]; norm_num at *; linarith)
  rw [show dh + dl + (D - (dh + dl)) = D by ring] at sh₁
  have g₁ : 0.9998 ≤ √(1 - (dh + dl) ^ 2) := le_sqrt_of_sq_le (by nlinarith [abs_nonneg (dh + dl), sq_abs (dh + dl)])
  have sh₁' : |arcsin D - arcsin (dh + dl)| ≤ 1.0003 * |dh + dl - D| := by
    have k : |(D - (dh + dl)) / √(1 - (dh + dl) ^ 2)| ≤ 1.00021 * |dh + dl - D| := by
      rw [abs_div, abs_of_pos (show 0 < √(1 - (dh + dl) ^ 2) by linarith), abs_sub_comm, div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (dh + dl - D)]
    have k₂ : 0.04 * (D - (dh + dl)) ^ 2 ≤ 0.00001 * |dh + dl - D| := by
      rw [← sq_abs, abs_sub_comm]; nlinarith [abs_nonneg (dh + dl - D)]
    have := abs_sub_abs_le_abs_sub (arcsin D - arcsin (dh + dl)) ((D - (dh + dl)) / √(1 - (dh + dl) ^ 2))
    linarith only [this, sh₁, k, k₂, abs_nonneg (dh + dl - D)]
  have sh₂ := asin_shift (x := dh) (e := dl) (by linarith) dl₁
  have sh₂' : 0.04 * dl ^ 2 ≤ 0.04 * (1e-12) ^ 2 := by rw [← sq_abs]; gcongr
  have iv := invSqrt_near (y := dh ^ 2) (sq_nonneg _) (by linarith)
  have iv' : |dl / √(1 - dh ^ 2) - dl * (1 + dh ^ 2 / 2)| ≤ 0.3755 * (|dl| * dh ^ 4) := by
    rw [div_eq_mul_one_div, ← mul_sub, abs_mul]
    calc |dl| * |1 / √(1 - dh ^ 2) - (1 + dh ^ 2 / 2)| ≤ |dl| * (0.3755 * (dh ^ 2) ^ 2) := by gcongr
      _ = _ := by ring
  have se := asin_series6 (x := dh) (by linarith)
  have se' : 1.155 * |dh| ^ 13 / 13 ≤ 1.2e-24 := by
    calc _ ≤ 1.155 * (0.0173 : ℝ) ^ 13 / 13 := by gcongr
      _ ≤ _ := by norm_num
  -- the code's sums
  have i₁ : |F - dl * (1 + dh ^ 2 / 2)| ≤ 1e-27 := by
    have a := abs_mul_le dl₁ (tz'.trans' (le_refl |t - z|))
    rw [show F - dl * (1 + dh ^ 2 / 2) = (F - (dl * (1 / 2 * t) + dl)) + dl * (t - z) / 2 by rw [zsq]; ring]
    have a' : |dl * (t - z) / 2| ≤ 1e-12 * (2.9931e-4 * U) / 2 := by rw [abs_div, abs_two]; gcongr
    tri
  have i₂ : |p5 * h - dh ^ 3 * P| ≤ 3.46e-6 * U := by
    rw [show p5 * h - dh ^ 3 * P = (p5 - dh * t) * h + dh * (t - z) * h + dh * z * (h - P) by rw [zsq]; ring]
    have a₁ : |p5 - dh * t| ≤ 5.1786e-6 * U := by tri
    have a₂ := abs_mul_le a₁ hP
    have a₃ := abs_mul_le (abs_mul_le dh₁ tz') hP
    have a₄ := abs_mul_le d3 he
    tri
  rw [show dh + F + p5 * h - arcsin D = (F - dl * (1 + dh ^ 2 / 2)) + (p5 * h - dh ^ 3 * P) - (arcsin D - arcsin (dh + dl))
      - (arcsin (dh + dl) - arcsin dh - dl / √(1 - dh ^ 2)) - (dl / √(1 - dh ^ 2) - dl * (1 + dh ^ 2 / 2))
      - (arcsin dh - (dh + dh ^ 3 * evalP leanP (dh ^ 2))) - dh ^ 3 * (evalP leanP z - P) by rw [← zsq]; ring]
  have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ, |x₁ + x₂ - x₃ - x₄ - x₅ - x₆ - x₇|
      ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by clear * -; intros; tri
  refine (tri _ _ _ _ _ _ _).trans ?_
  linarith only [i₁, i₂, sh₁', sh₂, sh₂', iv', se, se']

/-- **The tail**: d.hi + e + c against asin D, for d.hi + dl within 10^-22 of D. -/
theorem arcTail_err (b : Build) {dh dl D : ℝ} (dh₁ : |dh| ≤ 0.0173) (dl₁ : |dl| ≤ 7 * U)
    (hD : |dh + dl - D| ≤ 1e-22) :
    |dh + arcE b dh dl + arcC b dh - arcsin D| ≤ 4.12e-22 + 1.0003 * |dh + dl - D|
      ∧ |arcC b dh| ≤ 8.6336e-7 ∧ |arcE b dh dl| ≤ 7.0016 * U := by
  obtain ⟨h₁, -, h₂, h₃⟩ := arcTail_parts b (.inr rfl) dh₁ (dl₁.trans (by norm_num [U_val])) (hD.trans (by norm_num))
  have eP := polyFrom_getD leanP (dh * dh) 0
  rw [show leanP.length = 5 by rfl, Nat.sub_zero, List.drop_zero] at eP
  change polyFrom (fun k => ((asinA k : ℚ) : ℝ)) (dh * dh) 5 0 = _ at eP
  rw [eP, sub_self, mul_zero, abs_zero] at h₁
  have U₀ := U_pos
  have d3 : |dh| ^ 3 ≤ 0.0173 ^ 3 := by gcongr
  have d4 : |dl| * dh ^ 4 ≤ 7 * U * 0.0173 ^ 4 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ dh ^ 4), abs_pow]; gcongr
  have := η_le_UU
  refine ⟨h₁.trans ?_, h₂.trans (by tri), h₃.trans (by tri)⟩
  rw [U_val] at *; linarith

end Libq
