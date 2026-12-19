module

public import Libq.AsinDDK

/-!
# The tail of the lean double-double kernel of asin

asin d − d.hi from its series of six terms and d's low part, as `lean::arc_value` adds them.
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
    calc _ = |-arcsin x - (-x + (-x) ^ 3 * evalP leanP (x ^ 2))| := by rw [← abs_neg]; congr 1; ring
      _ ≤ _ := this

/-- 1/√(1 − y) = 1 + y/2 within 0.3755·y² for 0 ≤ y ≤ 4·10^-4. -/
theorem invSqrt_near {y : ℝ} (y₀ : 0 ≤ y) (y₁ : y ≤ 4e-4) : |1 / √(1 - y) - (1 + y / 2)| ≤ 0.3755 * y ^ 2 := by
  set s := √(1 - y)
  have ss : s ^ 2 = 1 - y := sq_sqrt (by linarith)
  have s₀ : 0.9997 ≤ s := le_sqrt_of_sq_le (by linarith)
  have s₁ : s ≤ 1 := sqrt_le_one.2 (by linarith)
  set q := s * (1 + y / 2)
  have qq : q ^ 2 = 1 - 3 / 4 * y ^ 2 - y ^ 3 / 4 := by simp only [q]; rw [mul_pow, ss]; ring
  have q₀ : 0.999 ≤ q := by simp only [q]; nlinarith
  have q₁ : q ≤ 1 := by nlinarith
  have d : 1 - q ≤ 0.3753 * y ^ 2 := by
    have k : (1 - q) * (1 + q) = 3 / 4 * y ^ 2 + y ^ 3 / 4 := by nlinarith
    have h1 : 0 ≤ 1 - q := by linarith
    have : (1 - q) * 1.999 ≤ (1 - q) * (1 + q) := mul_le_mul_of_nonneg_left (by linarith) h1
    have : y ^ 3 / 4 ≤ 0.0001 * y ^ 2 := by nlinarith
    linarith
  have e : 1 / s - (1 + y / 2) = (1 - q) / s := by simp only [q]; field_simp
  rw [e, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

/-- asin(x + e) = asin x + e/√(1 − x²) within 0.04·e² for small x and e. -/
theorem asin_shift {x e : ℝ} (hx : |x| ≤ 0.0174) (he : |e| ≤ 1e-14) :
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
      have : e ≠ 0 := by linarith
      rw [hc, show x + e - x = e by ring]; field_simp
    have gξ := g ξ (by rw [abs_le, abs_of_pos h]; constructor <;> linarith)
    rw [k, show e * (1 / √(1 - ξ ^ 2)) - e / √(1 - x ^ 2) = e * (1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)) by ring,
      abs_mul]
    calc |e| * |1 / √(1 - ξ ^ 2) - 1 / √(1 - x ^ 2)| ≤ |e| * (0.04 * |e|) := by gcongr
      _ = 0.04 * e ^ 2 := by rw [← sq_abs e]; ring

/-! ## The tail as the code computes it -/

def asinA (k : ℕ) : ℚ := leanP.getD k 0
def tailHB : ℚ × ℚ := hornerBound asinA (fun _ => 10001 / 10000 * u) ((173 / 10000) ^ 2) (10001 / 10000 * u) 5 0

theorem tailHB_facts : tailHB.1 ≤ 16670 / 100000 ∧ tailHB.2 ≤ 334 / 1000 * u := by decide +kernel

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
  have r := b.rnd_err ((asinA k : ℚ) : ℝ)
  have hη := η_pos; have ηs := η_le_UU; have := UU_le
  rw [Rat.cast_mul, u_cast]
  have : η ≤ 0.0001 * U * |((asinA k : ℚ) : ℝ)| := by
    have : 0.0001 * U * (1 / 50) ≤ 0.0001 * U * |((asinA k : ℚ) : ℝ)| :=
      mul_le_mul_of_nonneg_left big (mul_nonneg (by norm_num) U_pos.le)
    have : U * U ≤ 1e-15 * U := by rw [U_val]; norm_num
    nlinarith [U_pos]
  push_cast; linarith

/-- The tail's value lo, as the code adds dl·(1 + t/2) and d·t·P(t). -/
noncomputable def arcLo (b : Build) (dh dl : ℝ) : ℝ :=
  let t := b.rnd (dh * dh)
  b.rnd (b.rnd (dl * (1 / 2 * t) + dl) + b.prod 95 (b.rnd (dh * t)) (b.horner b.leanAsinCoef t 5 0))

set_option maxHeartbeats 2000000 in
/-- **The tail**: d.hi + lo against asin D, for d.hi + dl within 10^-22 of D. -/
theorem arcTail_err (b : Build) {dh dl D : ℝ} (dh₁ : |dh| ≤ 0.0173) (dl₁ : |dl| ≤ 7 * U)
    (hD : |dh + dl - D| ≤ 1e-22) :
    |dh + arcLo b dh dl - arcsin D| ≤ 6.5e-22 + 1.0003 * |dh + dl - D| ∧ |arcLo b dh dl| ≤ 8.7e-7 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  have ηU : η ≤ 1e-20 * U := by
    have : U * U ≤ 1e-15 * U := by rw [hU]; norm_num
    nlinarith
  obtain ⟨H₁, H₂⟩ := tailHB_facts
  have H₁' : ((tailHB.1 : ℚ) : ℝ) ≤ 0.1667 := by
    have := (Rat.cast_le (K := ℝ)).2 H₁; norm_num at this ⊢; linarith
  have H₂' : ((tailHB.2 : ℚ) : ℝ) ≤ 0.334 * U := by
    have := (Rat.cast_le (K := ℝ)).2 H₂; rw [Rat.cast_mul, u_cast] at this; norm_num at this ⊢; linarith
  set z := dh * dh with hz
  have z₀ : 0 ≤ z := mul_self_nonneg dh
  have z₁ : z ≤ 2.9929e-4 := by
    have : z ≤ 0.0173 ^ 2 := by rw [hz, ← sq, ← sq_abs]; gcongr
    norm_num at this ⊢; linarith
  have te := b.rnd_err z
  rw [abs_of_nonneg z₀] at te
  set t := b.rnd z with ht
  have tz' : |t - z| ≤ 2.9931e-4 * U := by
    have : U * z ≤ U * 2.9929e-4 := by gcongr
    have : η ≤ 0.00002e-4 * U := by rw [hU] at *; norm_num at *; linarith
    linarith
  have tz : |t - z| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) := by
    have e : ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) = 1.0001 * U * 0.0173 ^ 2 := by
      rw [← u_cast]; push_cast; norm_num
    rw [e]; refine tz'.trans ?_; have := U_pos; nlinarith
  have zz : |z| ≤ (((173 / 10000) ^ 2 : ℚ) : ℝ) := by rw [abs_of_nonneg z₀]; push_cast; norm_num; linarith
  obtain ⟨hm, he⟩ := horner_err b (c := b.leanAsinCoef) (a := asinA) (e := fun _ => 10001 / 10000 * u)
    (by norm_num) (by norm_num [u]) (fun _ => by norm_num [u]) zz tz 5 0 (fun i hi => by
      simpa using leanAsinCoef_err b (k := 0 + i) (by omega))
  have eP := polyFrom_getD leanP z 0
  rw [show leanP.length = 5 by rfl, Nat.sub_zero, List.drop_zero] at eP
  change polyFrom (fun k => ((asinA k : ℚ) : ℝ)) z 5 0 = _ at eP
  rw [eP] at hm he
  change _ ≤ ((tailHB.1 : ℚ) : ℝ) at hm
  change _ ≤ ((tailHB.2 : ℚ) : ℝ) at he
  set h := b.horner b.leanAsinCoef t 5 0
  set P := evalP leanP z with hPdef
  have hP : |h| ≤ 0.16671 := by
    have := abs_sub_abs_le_abs_sub h P; rw [hU] at H₂'; linarith
  -- the parts' sizes
  have dz : |dh * t| ≤ 5.1785e-6 := by
    rw [abs_mul]
    have t₁ : |t| ≤ 2.993e-4 := by
      have := abs_sub_abs_le_abs_sub t z; rw [abs_of_nonneg z₀] at this
      have : 2.9931e-4 * U ≤ 0.00001e-4 := by rw [hU]; norm_num
      linarith
    calc |dh| * |t| ≤ 0.0173 * 2.993e-4 := mul_le_mul dh₁ t₁ (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have d3 : |dh * z| ≤ 5.1778e-6 := by
    rw [abs_mul, abs_of_nonneg z₀]
    calc |dh| * z ≤ 0.0173 * 2.9929e-4 := mul_le_mul dh₁ z₁ z₀ (by norm_num)
      _ ≤ _ := by norm_num
  -- the roundings
  have f₁ := b.rnd_err (dl * (1 / 2 * t) + dl)
  set F := b.rnd (dl * (1 / 2 * t) + dl)
  have Fm : |dl * (1 / 2 * t) + dl| ≤ 7.0015 * U := by
    rw [show dl * (1 / 2 * t) + dl = dl * (1 + t / 2) by ring, abs_mul]
    have : |1 + t / 2| ≤ 1.0002 := by
      have := (abs_le.1 tz'); have : 2.9931e-4 * U ≤ 0.0001 := by rw [hU]; norm_num
      rw [abs_le]; constructor <;> nlinarith
    have := mul_le_mul dl₁ this (abs_nonneg _) (by positivity)
    linarith
  have p₁ := b.rnd_err (dh * t)
  set p5 := b.rnd (dh * t)
  have p5m : |p5| ≤ 5.1786e-6 := by
    have := abs_sub_abs_le_abs_sub p5 (dh * t); have : U * |dh * t| ≤ U * 5.1785e-6 := by gcongr
    rw [hU] at *; linarith
  have q₁ := b.prod_err 95 p5 h
  set q5 := b.prod 95 p5 h
  have pq : |p5 * h| ≤ 8.6336e-7 := by rw [abs_mul]; nlinarith [abs_nonneg p5, abs_nonneg h]
  have q5m : |q5| ≤ 8.634e-7 := by
    have := abs_sub_abs_le_abs_sub q5 (p5 * h); have : U * |p5 * h| ≤ U * 8.6336e-7 := by gcongr
    rw [hU] at *; linarith
  have F₂ : |F| ≤ 7.0016 * U := by
    have := abs_sub_abs_le_abs_sub F (dl * (1 / 2 * t) + dl); have : U * |dl * (1 / 2 * t) + dl| ≤ U * (7.0015 * U) := by gcongr
    have : U * (7.0015 * U) ≤ 1e-15 * U := by rw [hU]; norm_num
    linarith
  have l₁ := b.rnd_err (F + q5)
  have lo_eq : arcLo b dh dl = b.rnd (F + q5) := rfl
  have Fq : |F + q5| ≤ 8.6341e-7 := by have := abs_add_le F q5; rw [hU] at F₂; linarith
  refine ⟨?_, ?_⟩
  swap
  · rw [lo_eq]; have := abs_sub_abs_le_abs_sub (b.rnd (F + q5)) (F + q5)
    have : U * |F + q5| ≤ U * 8.6341e-7 := by gcongr
    rw [hU] at *; linarith
  -- the mathematics
  have D₁ : |dh + dl| ≤ 0.01731 := by have := abs_add_le dh dl; rw [hU] at dl₁; linarith
  have sh₁ := asin_shift (x := dh + dl) (e := D - (dh + dl)) (by linarith) (by rw [abs_sub_comm]; linarith)
  rw [show dh + dl + (D - (dh + dl)) = D by ring] at sh₁
  have g₁ : 0.9998 ≤ √(1 - (dh + dl) ^ 2) := le_sqrt_of_sq_le (by nlinarith [abs_nonneg (dh + dl), sq_abs (dh + dl)])
  have sh₁' : |arcsin D - arcsin (dh + dl)| ≤ 1.0003 * |dh + dl - D| := by
    have k : |(D - (dh + dl)) / √(1 - (dh + dl) ^ 2)| ≤ |D - (dh + dl)| / 0.9998 := by
      rw [abs_div, abs_of_pos (show 0 < √(1 - (dh + dl) ^ 2) by linarith)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) g₁
    have k₂ : 0.04 * (D - (dh + dl)) ^ 2 ≤ 0.00001 * |dh + dl - D| := by
      rw [← sq_abs, abs_sub_comm]; nlinarith [abs_nonneg (dh + dl - D)]
    rw [abs_sub_comm D] at k
    have k' : |dh + dl - D| / 0.9998 ≤ 1.00021 * |dh + dl - D| := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg (dh + dl - D)]
    have := abs_sub_abs_le_abs_sub (arcsin D - arcsin (dh + dl)) ((D - (dh + dl)) / √(1 - (dh + dl) ^ 2))
    linarith only [this, sh₁, k.trans k', k₂, abs_nonneg (dh + dl - D)]
  have sh₂ := asin_shift (x := dh) (e := dl) (by linarith) (by rw [hU] at dl₁; linarith)
  have sh₂' : 0.04 * dl ^ 2 ≤ 1.97 * (U * U) := by rw [← sq_abs]; nlinarith [abs_nonneg dl]
  have iv := invSqrt_near (y := dh ^ 2) (sq_nonneg _) (by nlinarith [sq_abs dh, abs_nonneg dh])
  rw [show (1 : ℝ) - dh ^ 2 = 1 - dh ^ 2 from rfl] at iv
  have iv' : |dl / √(1 - dh ^ 2) - dl * (1 + dh ^ 2 / 2)| ≤ 2.36e-7 * U := by
    rw [div_eq_mul_one_div, ← mul_sub, abs_mul]
    have d2 : dh ^ 2 ≤ 2.9929e-4 := by nlinarith [sq_abs dh, abs_nonneg dh]
    have q : 0.3755 * (dh ^ 2) ^ 2 ≤ 0.3755 * (2.9929e-4) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg dh) d2 2
      linarith
    calc |dl| * |1 / √(1 - dh ^ 2) - (1 + dh ^ 2 / 2)| ≤ (7 * U) * (0.3755 * (2.9929e-4) ^ 2) :=
          mul_le_mul dl₁ (iv.trans q) (abs_nonneg _) (by positivity)
      _ ≤ _ := by norm_num; nlinarith [U_pos]
  have se := asin_series6 (x := dh) (by linarith)
  have se' : 1.155 * |dh| ^ 13 / 13 ≤ 1.2e-24 := by
    have : |dh| ^ 13 ≤ 0.0173 ^ 13 := by gcongr
    norm_num at this ⊢; linarith
  -- the code's lo against dl·(1 + d²/2) + d³·P(d²)
  have zsq : z = dh ^ 2 := by rw [hz]; ring
  have i₁ : |F - dl * (1 + dh ^ 2 / 2)| ≤ 7.003 * (U * U) := by
    have e : F - dl * (1 + dh ^ 2 / 2) = (F - (dl * (1 / 2 * t) + dl)) + dl * (t - z) / 2 := by rw [zsq]; ring
    rw [e]
    have a₁ : |F - (dl * (1 / 2 * t) + dl)| ≤ U * (7.0015 * U) + η := f₁.trans (by gcongr)
    have a₂ : |dl * (t - z) / 2| ≤ 7 * U * (2.9931e-4 * U) / 2 := by
      rw [abs_div, abs_mul, abs_two]
      gcongr
    have : 7 * U * (2.9931e-4 * U) / 2 ≤ 0.0011 * (U * U) := by nlinarith
    have t₁ := abs_add_le (F - (dl * (1 / 2 * t) + dl)) (dl * (t - z) / 2)
    linarith only [a₁, a₂, this, t₁, ηs]
  have i₂ : |q5 - dh ^ 3 * P| ≤ 4.67e-6 * U := by
    have e : q5 - dh ^ 3 * P = (q5 - p5 * h) + (p5 - dh * t) * h + dh * (t - z) * h + (dh * z) * (h - P) := by
      rw [zsq]; ring
    rw [e]
    have a₁ : |q5 - p5 * h| ≤ U * 8.6336e-7 + η := q₁.trans (by gcongr)
    have a₂ : |(p5 - dh * t) * h| ≤ (U * 5.1785e-6 + η) * 0.16671 := by
      rw [abs_mul]; exact mul_le_mul (p₁.trans (by gcongr)) hP (abs_nonneg _) (by positivity)
    have a₃ : |dh * (t - z) * h| ≤ 0.0173 * (2.9931e-4 * U) * 0.16671 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul dh₁ tz' (abs_nonneg _) (by norm_num)) hP (abs_nonneg _) (by positivity)
    have a₄ : |(dh * z) * (h - P)| ≤ 5.1778e-6 * (0.334 * U) := by
      rw [abs_mul]; exact mul_le_mul d3 (he.trans H₂') (abs_nonneg _) (by norm_num)
    have t₁ := abs_add_le (q5 - p5 * h + (p5 - dh * t) * h + dh * (t - z) * h) ((dh * z) * (h - P))
    have t₂ := abs_add_le (q5 - p5 * h + (p5 - dh * t) * h) (dh * (t - z) * h)
    have t₃ := abs_add_le (q5 - p5 * h) ((p5 - dh * t) * h)
    linarith only [a₁, a₂, a₃, a₄, t₁, t₂, t₃, ηU, U₀]
  have i₃ : |b.rnd (F + q5) - (F + q5)| ≤ 8.6342e-7 * U := by
    have : U * |F + q5| ≤ U * 8.6341e-7 := by gcongr
    linarith
  rw [lo_eq]
  have e : dh + b.rnd (F + q5) - arcsin D = (b.rnd (F + q5) - (F + q5)) + (F - dl * (1 + dh ^ 2 / 2))
      + (q5 - dh ^ 3 * P) - (arcsin D - arcsin (dh + dl))
      - (arcsin (dh + dl) - arcsin dh - dl / √(1 - dh ^ 2)) - (dl / √(1 - dh ^ 2) - dl * (1 + dh ^ 2 / 2))
      - (arcsin dh - (dh + dh ^ 3 * evalP leanP (dh ^ 2))) := by rw [hPdef, zsq]; ring
  rw [e]
  have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ, |x₁ + x₂ + x₃ - x₄ - x₅ - x₆ - x₇| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| :=
    fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ => by
      have := abs_add_le x₁ x₂; have := abs_add_le (x₁ + x₂) x₃; have := abs_sub (x₁ + x₂ + x₃) x₄
      have := abs_sub (x₁ + x₂ + x₃ - x₄) x₅; have := abs_sub (x₁ + x₂ + x₃ - x₄ - x₅) x₆
      have := abs_sub (x₁ + x₂ + x₃ - x₄ - x₅ - x₆) x₇; linarith
  refine (tri _ _ _ _ _ _ _).trans ?_
  have : (8.6342e-7 + 4.67e-6 + 2.36e-7) * U + (7.003 + 1.97) * (U * U) + 1.2e-24 ≤ 6.5e-22 := by
    rw [UU, hU]; norm_num
  linarith

end Libq
