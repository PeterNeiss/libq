module

public import Libq.AtanDD

/-!
# The kernels of the double-double tier for atan and atan2

`lean::angle` and `full::angle` (include/q/math/detail/dd.hpp): the base from the table plus or minus atan t, within each
kernel's bound.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The lean kernel -/

def leanA (k : ℕ) : ℚ := (-1) ^ (k + 1) / ((2 * k + 1 : ℕ) : ℚ)
def fullA (k : ℕ) : ℚ := (-1) ^ k / ((2 * k + 1 : ℕ) : ℚ)
/-- What |t.hi| is bounded by: `atan_t` and its rounding. -/
def tAtan : ℚ := 15628 / 1000000

theorem leanAtanCoef_err (b : Build) {k : ℕ} (hk : k < 20) :
    |b.leanAtanCoef k - (leanA k : ℚ)| ≤ (coefErr (2 * k + 1) : ℚ) * |((leanA k : ℚ) : ℝ)| := by
  have h := coef_err b (k + 1) (den := 2 * k + 1) (by omega) (by omega)
  unfold leanA Machine.leanAtanCoef; push_cast at h ⊢; exact h

theorem fullAtanCoef_err (b : Build) {k : ℕ} (hk : k < 20) :
    |b.fullAtanCoef k - (fullA k : ℚ)| ≤ (coefErr (2 * k + 1) : ℚ) * |((fullA k : ℚ) : ℝ)| := by
  have h := coef_err b k (den := 2 * k + 1) (by omega) (by omega)
  unfold fullA Machine.fullAtanCoef; push_cast at h ⊢; exact h

theorem tAtan_val : ((tAtan ^ 2 : ℚ) : ℝ) = (15628 / 1000000) ^ 2 := by norm_num [tAtan]

/-- What |t.hi| is bounded by on the lean kernel: `atan_t` at steps of 1/64, and its rounding. -/
def tLean : ℚ := 7813 / 1000000

theorem tLean_val : ((tLean ^ 2 : ℚ) : ℝ) = (7813 / 1000000) ^ 2 := by norm_num [tLean]

set_option maxHeartbeats 1000000 in
/-- **The lean kernel's tail**: th·zh·P(zh) against th − atan th, for |th| ≤ 0.007813. -/
theorem atanTail_err (b : Build) {th : ℝ} (h : |th| ≤ 0.007813) :
    |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 5 1 - (th - arctan th)| ≤ 7.07e-23
      ∧ |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 5 1| ≤ 1.59e-7
      ∧ |b.rnd (th * b.rnd (th * th)) * b.horner b.leanAtanCoef (b.rnd (th * th)) 5 1| ≤ 0.3336 * |th| ^ 3 + η := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  have tt : |th * th| ≤ ((tLean ^ 2 : ℚ) : ℝ) := by
    rw [tLean_val, abs_mul, ← sq]; gcongr; norm_num; linarith
  have z₂ : |b.rnd (th * th) - th * th| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * ((tLean ^ 2 : ℚ) : ℝ) := by
    have r := b.rnd_err (th * th)
    have tt' := tt
    rw [tLean_val] at tt' ⊢
    rw [show ((10001 / 10000 * u : ℚ) : ℝ) = 10001 / 10000 * U by rw [Rat.cast_mul, u_cast]; norm_num]
    have : U * |th * th| ≤ U * (7813 / 1000000) ^ 2 := by gcongr
    rw [hU] at *; linarith
  have hR : (0 : ℚ) ≤ tLean ^ 2 := by positivity
  obtain ⟨g₁, g₂⟩ := horner_err b (c := b.leanAtanCoef) (a := leanA) (e := fun k => coefErr (2 * k + 1)) hR
    (by unfold u; norm_num) (fun k => coefErr_nonneg _) tt z₂ 5 1 (fun i hi => leanAtanCoef_err b (by omega))
  have v : (hornerBound leanA (fun k => coefErr (2 * k + 1)) (tLean ^ 2) (10001 / 10000 * u) 5 1).1 ≤ 333347 / 1000000
      ∧ (hornerBound leanA (fun k => coefErr (2 * k + 1)) (tLean ^ 2) (10001 / 10000 * u) 5 1).2 ≤ 666720 / 1000000 * u := by
    decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1
  have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  push_cast at w₁ w₂
  set g := b.horner b.leanAtanCoef (b.rnd (th * th)) 5 1
  set G := polyFrom (fun k => ((leanA k : ℚ) : ℝ)) (th * th) 5 1 with hG
  have G₁ : |G| ≤ 0.333347 := (g₁.trans w₁).trans (by norm_num)
  have gG : |g - G| ≤ 0.66672 * U := (g₂.trans w₂).trans (by norm_num)
  have g₃ : |g| ≤ 0.333348 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at gG; linarith
  -- th³ and its computed form
  set zh := b.rnd (th * th)
  have t₀ := abs_nonneg th
  have th2 : |th * th| ≤ 0.000061044 := by rw [abs_mul]; nlinarith
  have z₃ : |zh - th * th| ≤ U * |th * th| + η := b.rnd_err (th * th)
  have r₁ := b.rnd_err (th * zh)
  set rp := b.rnd (th * zh)
  have c₁ : |th * zh - th * (th * th)| ≤ |th| * (U * |th * th| + η) := by
    rw [← mul_sub, abs_mul]; gcongr
  have T₃ : |th * (th * th)| ≤ 4.7694e-7 := by
    rw [abs_mul]
    calc |th| * |th * th| ≤ 0.007813 * 0.000061044 := mul_le_mul h th2 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have rp₁ : |rp - th * (th * th)| ≤ 2.0001 * U * |th * (th * th)| + 2 * η := by
    have h₁ : |th * zh| ≤ |th * (th * th)| + |th| * (U * |th * th| + η) := by
      have := abs_sub_abs_le_abs_sub (th * zh) (th * (th * th)); linarith
    have h₂ : |th| * (U * |th * th|) = U * |th * (th * th)| := by rw [abs_mul th (th * th)]; ring
    have h₃ : |th| * η ≤ η := by nlinarith
    have h₄ : U * |th * zh| ≤ U * (|th * (th * th)| + |th| * (U * |th * th| + η)) := by gcongr
    have h₅ : U * (U * |th * (th * th)|) ≤ 0.0001 * (U * |th * (th * th)|) := by
      have := U_le (show 0 ≤ U * |th * (th * th)| by positivity)
      have : 0 ≤ U * |th * (th * th)| := by positivity
      linarith
    have h₆ : U * (|th| * η) ≤ η := by nlinarith
    calc _ ≤ |rp - th * zh| + |th * zh - th * (th * th)| := by
          have := abs_sub_le rp (th * zh) (th * (th * th)); linarith
      _ ≤ _ := by nlinarith
  -- the series: th − atan th = th³·P(th²) and the terms left out
  have S : th * (th * th) * G = th - atanSum 6 th := by
    rw [hG, polyFrom_eq]
    norm_num [atanSum, Finset.sum_range_succ, leanA]; ring
  have tail := abs_arctan_sub_atanSum 6 th
  have tail' : |th| ^ (2 * 6 + 1) / (2 * 6 + 1) ≤ 3.2e-29 := by
    calc |th| ^ (2 * 6 + 1) / (2 * 6 + 1) ≤ (0.007813 : ℝ) ^ (2 * 6 + 1) / (2 * 6 + 1) := by gcongr
      _ ≤ _ := by norm_num
  push_cast at tail
  have rg : |rp * g| ≤ 1.59e-7 := by
    have h₁ : |rp| ≤ 4.7695e-7 := by
      have := abs_sub_abs_le_abs_sub rp (th * (th * th)); rw [hU] at rp₁; nlinarith
    rw [abs_mul]; nlinarith [abs_nonneg rp, abs_nonneg g]
  have rel : |rp * g| ≤ 0.3336 * |th| ^ 3 + η := by
    have h₁ : |rp| ≤ 1.0001 * |th| ^ 3 + 2 * η := by
      have := abs_sub_abs_le_abs_sub rp (th * (th * th))
      have e : |th * (th * th)| = |th| ^ 3 := by rw [abs_mul, abs_mul]; ring
      rw [e] at this rp₁
      have p₃ := pow_nonneg (abs_nonneg th) 3
      have := U_le p₃
      linarith
    rw [abs_mul]
    calc |rp| * |g| ≤ (1.0001 * |th| ^ 3 + 2 * η) * 0.333348 :=
          mul_le_mul h₁ g₃ (abs_nonneg _) (by linarith [pow_nonneg (abs_nonneg th) 3])
      _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg th) 3]
  refine ⟨?_, rg, rel⟩
  have split : rp * g - (th - arctan th) = (rp - th * (th * th)) * g + th * (th * th) * (g - G) + (arctan th - atanSum 6 th) := by
    linear_combination S
  rw [split]
  have m₁ : |(rp - th * (th * th)) * g| ≤ (2.0001 * U * 4.7694e-7 + 2 * η) * 0.333348 := by
    have k : 2.0001 * U * |th * (th * th)| ≤ 2.0001 * U * 4.7694e-7 := by gcongr
    rw [abs_mul]; exact mul_le_mul (rp₁.trans (by linarith)) g₃ (abs_nonneg _) (by linarith)
  have m₂ : |th * (th * th) * (g - G)| ≤ 4.7694e-7 * (0.66672 * U) := by
    rw [abs_mul]; exact mul_le_mul T₃ gG (abs_nonneg _) (by norm_num)
  have m₃ : |arctan th - atanSum 6 th| ≤ 3.2e-29 := tail.trans tail'
  calc _ ≤ |(rp - th * (th * th)) * g| + |th * (th * th) * (g - G)| + |arctan th - atanSum 6 th| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hU] at m₁ m₂; linarith

/-- arctan of a nearby argument: a small step e moves it by e, and less than e·(|a| + |e|)². -/
theorem arctan_shift {a e : ℝ} (ha : |a| ≤ 0.016) (he : |e| ≤ 1e-17) :
    |arctan (a + e) - arctan a - e| ≤ 1.0004 * (|e| * (|a| + |e|) ^ 2) + 1e-51 := by
  have ae : |a * (a + e)| ≤ 0.00026 := by
    rw [abs_mul]; have := abs_add_le a e
    calc |a| * |a + e| ≤ 0.016 * 0.0161 := mul_le_mul ha (by linarith) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have d₀ : 0 < 1 + a * (a + e) := by linarith [neg_abs_le (a * (a + e))]
  have step : arctan (a + e) - arctan a = arctan (e / (1 + a * (a + e))) := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add (by nlinarith [abs_le.1 ae])]
    congr 1; rw [show a + e + -a = e by ring, show 1 - (a + e) * -a = 1 + a * (a + e) by ring]
  rw [step]
  set w := e / (1 + a * (a + e))
  have w₁ : |w - e| ≤ 1.0004 * (|e| * (|a| + |e|) ^ 2) := by
    have : w - e = -(e * (a * (a + e))) / (1 + a * (a + e)) := by
      rw [show w = e / (1 + a * (a + e)) from rfl]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos d₀, div_le_iff₀ d₀, abs_mul]
    have k : |a * (a + e)| ≤ (|a| + |e|) ^ 2 := by
      rw [abs_mul]; have := abs_add_le a e
      have := abs_nonneg a
      nlinarith [abs_nonneg (a + e), abs_nonneg e]
    have k₂ : 0.9997 ≤ 1 + a * (a + e) := by linarith [neg_abs_le (a * (a + e))]
    calc |e| * |a * (a + e)| ≤ |e| * (|a| + |e|) ^ 2 := by gcongr
      _ ≤ 1.0004 * (|e| * (|a| + |e|) ^ 2) * 0.9997 := by
        have : 0 ≤ |e| * (|a| + |e|) ^ 2 := by positivity
        nlinarith
      _ ≤ _ := by gcongr
  have wb : |w| ≤ 1.0004 * 1e-17 := by
    rw [abs_div, abs_of_pos d₀, div_le_iff₀ d₀]
    have : 0.9997 ≤ 1 + a * (a + e) := by linarith [neg_abs_le (a * (a + e))]
    nlinarith
  have c := abs_arctan_sub_atanSum 1 w
  have hs : atanSum 1 w = w := by simp [atanSum]
  rw [hs] at c
  have c' : |w| ^ (2 * 1 + 1) / (2 * 1 + 1) ≤ 1e-51 := by
    calc |w| ^ (2 * 1 + 1) / (2 * 1 + 1) ≤ (1.0004 * 1e-17 : ℝ) ^ (2 * 1 + 1) / (2 * 1 + 1) := by gcongr
      _ ≤ _ := by norm_num
  push_cast at c c'
  calc |arctan w - e| = |(arctan w - w) + (w - e)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem side_cases {side : ℝ} (hs : side = 1 ∨ side = -1) : |side| = 1 ∧ side * side = 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem side_double {side x : ℝ} (hs : side = 1 ∨ side = -1) (hx : IsDouble x) : IsDouble (side * x) := by
  rcases hs with rfl | rfl
  · rwa [one_mul]
  · rw [neg_one_mul]; exact hx.neg

set_option maxHeartbeats 1000000 in
/-- **The lean kernel**: base ± (t + T), for |t.hi| ≤ 0.007813 and a base past atan(1/64), or of 0 with t a
double-double. -/
theorem leanAngle_err (b : Build) {t base : DD ℝ} {B side : ℝ} (hs : side = 1 ∨ side = -1)
    (bOk : base.Ok) (hb : |base.val - B| ≤ 3.2 / 2 ^ 105) (hB : 0 ≤ B) (hB' : B ≤ 3.1416)
    (hB0 : (base = ⟨0, 0⟩ ∧ |t.lo| ≤ U * |t.hi|) ∨ 0.0156 ≤ B)
    (thd : IsDouble t.hi) (th₁ : |t.hi| ≤ 0.007813) (tl₁ : |t.lo| ≤ 8.7e-19)
    (tl₂ : |t.lo| * (|t.hi| + |t.lo|) ^ 2 ≤ 5.3e-23) :
    (b.leanAngle t base side).Ok ∧ |(b.leanAngle t base side).val - (B + side * arctan t.val)| ≤ 1.77e-22 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have ηs : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  obtain ⟨sa, ss⟩ := side_cases hs
  set th := t.hi
  set tl := t.lo
  obtain ⟨T₁, T₂, T₃⟩ := atanTail_err b th₁
  set rp := b.rnd (th * b.rnd (th * th))
  set h := b.horner b.leanAtanCoef (b.rnd (th * th)) 5 1
  have q := b.prod_err 64 rp h
  set Pr := b.prod 64 rp h
  have Pr₁ : |Pr| ≤ 1.5901e-7 := by
    have := abs_sub_abs_le_abs_sub Pr (rp * h); have := U_le (abs_nonneg (rp * h)); linarith
  have x₁ := b.rnd_err (tl - Pr)
  set X := b.rnd (tl - Pr)
  have tP : |tl - Pr| ≤ 1.5902e-7 := by have := abs_sub tl Pr; linarith
  have X₁ : |X| ≤ 1.5903e-7 := by
    have := abs_sub_abs_le_abs_sub X (tl - Pr); have := U_le (abs_nonneg (tl - Pr)); linarith
  -- what the result adds up to
  have shift := arctan_shift (a := th) (e := tl) (by linarith) (by linarith)
  have shift' : |arctan t.val - arctan th - tl| ≤ 5.31e-23 := by
    have e : t.val = th + tl := rfl
    rw [e]
    have : 1.0004 * (|tl| * (|th| + |tl|) ^ 2) ≤ 1.0004 * 5.3e-23 := by gcongr
    linarith
  have inner : |side * (th + X - arctan t.val)| ≤ 7.07e-23 + 5.31e-23 + 2 * (U * 1.5902e-7) + 3 * η := by
    rw [abs_mul, sa, one_mul]
    have e : th + X - arctan t.val = (X - (tl - Pr)) - (Pr - rp * h) - (rp * h - (th - arctan th))
        - (arctan t.val - arctan th - tl) := by ring
    rw [e]
    have k₁ : |X - (tl - Pr)| ≤ U * 1.5902e-7 + η := by
      have : U * |tl - Pr| ≤ U * 1.5902e-7 := by gcongr
      linarith
    have k₂ : |Pr - rp * h| ≤ U * 1.5902e-7 + η := by
      have : U * |rp * h| ≤ U * 1.5902e-7 := by gcongr; linarith
      linarith
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add k₁ k₂)) T₁)) shift').trans ?_
    linarith
  have hb' := abs_le.1 hb
  have e105 : (3.2 : ℝ) / 2 ^ 105 ≤ 1e-31 := by norm_num
  unfold Machine.leanAngle
  dsimp only
  have Pr₂ : |Pr - rp * h| ≤ U * 1.5901e-7 + η := by
    have : U * |rp * h| ≤ U * 1.5901e-7 := by gcongr; linarith
    linarith
  have X₂ : |X - (tl - Pr)| ≤ U * 1.5902e-7 + η := by
    have : U * |tl - Pr| ≤ U * 1.5902e-7 := by gcongr
    linarith
  rcases hB0 with ⟨hz, tlU⟩ | hbig
  · -- a base of 0: s is ±th exactly
    have bh : base.hi = 0 := by rw [hz]
    have bl : base.lo = 0 := by rw [hz]
    have bv : base.val = 0 := by rw [hz]; simp [DD.val]
    rw [bv] at hb'
    have sd := side_double hs thd
    have s_eq : b.fastTwoSum base.hi (side * th) = ⟨side * th, 0⟩ := by
      rw [bh]; simp [Machine.fastTwoSum, b.rnd_eq sd, b.rnd_zero]
    rw [s_eq]; dsimp only
    rw [bl, add_zero, b.rnd_zero, zero_add]
    have Xd : IsDouble (side * X) := side_double hs (b.rnd_double _)
    rw [b.rnd_eq Xd]
    -- X against th
    have Xr : |X| ≤ 0.0001 * |th| + 4 * η := by
      have k : |th| ^ 3 ≤ 0.000245 * |th| := by
        have : |th| ^ 2 ≤ 0.007813 ^ 2 := by gcongr
        nlinarith [abs_nonneg th]
      have a₁ := abs_sub_abs_le_abs_sub X (tl - Pr)
      have a₂ := abs_sub_abs_le_abs_sub Pr (rp * h)
      have a₃ := abs_sub tl Pr
      have u₁ := U_le (abs_nonneg (tl - Pr))
      have u₂ := U_le (abs_nonneg (rp * h))
      have u₃ := U_le (abs_nonneg th)
      linarith [abs_nonneg th]
    have lead : Leads (side * th) (side * X) := by
      unfold Leads
      rw [abs_mul, abs_mul, sa, one_mul, one_mul]
      by_cases ht : (2 : ℝ) ^ (-1060 : ℤ) ≤ |th|
      · left
        have : 4 * η ≤ 0.9 * |th| := by
          have e : (2 : ℝ) ^ (-1060 : ℤ) = 2 ^ 15 * η := by
            unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
          rw [e] at ht; linarith
        linarith [abs_nonneg th]
      · push Not at ht
        right; right; left
        have up : (2 : ℝ) ^ (-1060 : ℤ) ≤ 2 ^ (-1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have e : (4 : ℝ) * η ≤ 0.5 * 2 ^ (-1024 : ℤ) := by
          have e : (2 : ℝ) ^ (-1024 : ℤ) = 2 ^ 51 * η := by
            unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
          rw [e]; linarith
        exact ⟨by linarith, by linarith [abs_nonneg th]⟩
    obtain ⟨f₁, f₂, -⟩ := b.fastTwoSum_spec sd Xd lead
    refine ⟨f₁, ?_⟩
    rw [f₂]
    have e : side * th + side * X - (B + side * arctan t.val) = side * (th + X - arctan t.val) - B := by ring
    rw [e]
    have hB1 : |B| ≤ 3.2 / 2 ^ 105 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ |side * (th + X - arctan t.val)| + |B| := abs_sub _ _
      _ ≤ _ := by rw [hU] at inner; linarith
  · -- a base past atan(1/64): the base's high part leads
    have bv₁ : 0.0155 ≤ base.val := by linarith
    have bv₂ : base.val ≤ 3.1417 := by linarith
    have bh := bOk.hi_le
    have bl := bOk.small
    have bh₁ : 0.0154 ≤ base.hi := by
      have := bOk.val_le
      have k₂ : 0 ≤ base.hi := by
        by_contra hneg; push Not at hneg
        have : |base.hi| = -base.hi := abs_of_neg hneg
        have := U_le (abs_nonneg base.hi)
        unfold DD.val at bv₁; linarith [le_abs_self base.lo]
      rw [abs_of_nonneg k₂] at bl
      have := U_le k₂
      unfold DD.val at bv₁; linarith [le_abs_self base.lo]
    have bh₂ : base.hi ≤ 3.1418 := by
      have k₂ : 0 ≤ base.hi := by linarith
      rw [abs_of_nonneg k₂] at bl
      have := U_le k₂
      unfold DD.val at bv₂; linarith [neg_abs_le base.lo]
    have bl₁ : |base.lo| ≤ U * 3.1418 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ base.hi)] at bl
      exact bl.trans (by gcongr)
    have sd := side_double hs thd
    have lead₁ : Leads base.hi (side * th) := by
      left; rw [abs_mul, sa, one_mul, abs_of_nonneg (by linarith : 0 ≤ base.hi)]; linarith
    obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec bOk.hi sd lead₁
    set s := b.fastTwoSum base.hi (side * th)
    have st : |side * th| ≤ 0.007813 := by rw [abs_mul, sa, one_mul]; exact th₁
    have sh₁ : 0.0075 ≤ s.hi := by
      rw [s₃]
      have r := abs_le.1 (b.rnd_err (base.hi + side * th))
      have : |base.hi + side * th| ≤ 3.2 := by have := abs_add_le base.hi (side * th); rw [abs_of_nonneg (by linarith : 0 ≤ base.hi)] at this; linarith
      have := U_le (abs_nonneg (base.hi + side * th))
      linarith [(abs_le.1 st).1]
    have sh₂ : s.hi ≤ 3.2 := by
      rw [s₃]
      have r := abs_le.1 (b.rnd_err (base.hi + side * th))
      have : |base.hi + side * th| ≤ 3.1575 := by have := abs_add_le base.hi (side * th); rw [abs_of_nonneg (by linarith : 0 ≤ base.hi)] at this; linarith
      have := U_le (abs_nonneg (base.hi + side * th))
      linarith [r.2, (abs_le.1 st).2]
    have sl : |s.lo| ≤ U * 3.2 := by
      have := s₁.small; rw [abs_of_nonneg (by linarith : 0 ≤ s.hi)] at this
      exact this.trans (by gcongr)
    have y₁ := b.rnd_err (s.lo + base.lo)
    set Y := b.rnd (s.lo + base.lo)
    have sb : |s.lo + base.lo| ≤ U * 6.3418 := by have := abs_add_le s.lo base.lo; linarith
    have Y₁ : |Y - (s.lo + base.lo)| ≤ U * (U * 6.3418) + η := by
      have : U * |s.lo + base.lo| ≤ U * (U * 6.3418) := by gcongr
      linarith
    have Y₂ : |Y| ≤ U * 6.35 := by
      have := abs_sub_abs_le_abs_sub Y (s.lo + base.lo)
      have : U * (U * 6.3418) ≤ 1 / 10 ^ 15 * (U * 6.3418) := U_le (by positivity)
      have : η ≤ U * 0.0001 := by rw [hU]; linarith
      linarith
    have sX : |side * X| ≤ 1.5903e-7 := by rw [abs_mul, sa, one_mul]; exact X₁
    have z₁ := b.rnd_err (Y + side * X)
    set Z := b.rnd (Y + side * X)
    have YX : |Y + side * X| ≤ 1.5904e-7 := by
      have := abs_add_le Y (side * X)
      have : U * 6.35 ≤ 1 / 10 ^ 15 * 6.35 := U_le (by norm_num)
      linarith
    have Z₁ : |Z - (Y + side * X)| ≤ U * 1.5904e-7 + η := by
      have : U * |Y + side * X| ≤ U * 1.5904e-7 := by gcongr
      linarith
    have Z₂ : |Z| ≤ 1.5905e-7 := by
      have := abs_sub_abs_le_abs_sub Z (Y + side * X)
      have : U * 1.5904e-7 ≤ 1 / 10 ^ 15 * 1.5904e-7 := U_le (by norm_num)
      linarith
    have lead₂ : Leads s.hi Z := by
      left; rw [abs_of_nonneg (by linarith : 0 ≤ s.hi)]; linarith
    obtain ⟨f₁, f₂, -⟩ := b.fastTwoSum_spec s₁.hi (b.rnd_double _) lead₂
    refine ⟨f₁, ?_⟩
    rw [f₂]
    have e : s.hi + Z - (B + side * arctan t.val) = (Z - (Y + side * X)) + (Y - (s.lo + base.lo)) + (base.val - B)
        + side * (th + X - arctan t.val) := by
      have : s.hi + s.lo = base.hi + side * th := s₂
      unfold DD.val; linear_combination this
    rw [e]
    have k₁ := abs_add_le ((Z - (Y + side * X)) + (Y - (s.lo + base.lo)) + (base.val - B)) (side * (th + X - arctan t.val))
    have k₂ := abs_add_le ((Z - (Y + side * X)) + (Y - (s.lo + base.lo))) (base.val - B)
    have k₃ := abs_add_le (Z - (Y + side * X)) (Y - (s.lo + base.lo))
    have uu : U * (U * 6.3418) ≤ 1e-30 := by rw [hU]; norm_num
    rw [hU] at inner Z₁
    linarith

/-! ## The full kernel -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `full::angle`'s atan t, before the base. -/
def fullAtanSeries (t : DD α) : DD α :=
  let z := b.ddSqr t
  let p := b.ddAddBigOne (ddNeg (b.ddInv 7)) (b.rnd (z.hi * b.horner b.fullAtanCoef z.hi 6 4))
  let p := b.ddAddBig (b.ddInv 5) (b.ddMul z p)
  let p := b.ddAddBig (ddNeg (b.ddInv 3)) (b.ddMul z p)
  b.ddAddBig t (b.ddMul (b.ddMul t z) p)

end Machine

theorem fullAngle_eq (b : Build) (t base : DD ℝ) (side : ℝ) :
    b.fullAngle t base side = b.ddAddBig base (Machine.ddTimesSign (b.fullAtanSeries t) side) := rfl

theorem fullAtanTail_err (b : Build) {z z' : ℝ} (hz : |z| ≤ (tAtan ^ 2 : ℚ))
    (hz' : |z' - z| ≤ ((2 * u : ℚ) : ℝ) * (tAtan ^ 2 : ℚ)) :
    |polyFrom (fun k => ((fullA k : ℚ) : ℝ)) z 6 4| ≤ 0.111134
      ∧ |b.horner b.fullAtanCoef z' 6 4 - polyFrom (fun k => ((fullA k : ℚ) : ℝ)) z 6 4| ≤ 0.222334 * U := by
  have hR : (0 : ℚ) ≤ tAtan ^ 2 := by positivity
  have h := horner_err b (c := b.fullAtanCoef) (a := fullA) (e := fun k => coefErr (2 * k + 1)) hR
    (by unfold u; norm_num) (fun k => coefErr_nonneg _) hz hz' 6 4 (fun i hi => fullAtanCoef_err b (by omega))
  have v : (hornerBound fullA (fun k => coefErr (2 * k + 1)) (tAtan ^ 2) (2 * u) 6 4).1 ≤ 111134 / 1000000
      ∧ (hornerBound fullA (fun k => coefErr (2 * k + 1)) (tAtan ^ 2) (2 * u) 6 4).2 ≤ 222334 / 1000000 * u := by
    decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1
  have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  push_cast at w₁ w₂
  exact ⟨h.1.trans (w₁.trans (by norm_num)), h.2.trans (w₂.trans (by norm_num))⟩

set_option maxHeartbeats 2000000 in
/-- **The full kernel's atan t**, every step in double-double but the tail's. -/
theorem fullAtanSeries_err (b : Build) {t : DD ℝ} (ht : t.Ok) (hv : |t.val| ≤ 0.015627) :
    (b.fullAtanSeries t).Near (arctan t.val) (0.271 / 2 ^ 106) := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have hη'' := Build.η_le_U
  have hsl := Build.η_le_slack
  have v₂ : |t.val ^ 2| ≤ 2.44204e-4 := by
    rw [abs_pow]; calc _ ≤ (0.015627 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have t₀ : t.Near t.val 0 := ⟨ht, by simp⟩
  have hz : (b.ddSqr t).Near (t.val ^ 2) (1.48e-3 / 2 ^ 106) := t₀.sqr b hv (by norm_num)
  have zh := hz.hi_near v₂
  have zh' : |(b.ddSqr t).hi| ≤ 2.44205e-4 := (hz.hi_le v₂).trans (by norm_num)
  obtain ⟨g₁, g₂⟩ := fullAtanTail_err b (z := t.val ^ 2) (z' := (b.ddSqr t).hi)
    (by rw [tAtan_val]; linarith) (zh.trans (by rw [tAtan_val]; push_cast; rw [u_cast, hU]; norm_num))
  unfold Machine.fullAtanSeries
  dsimp only
  set z := b.ddSqr t
  set g := b.horner b.fullAtanCoef z.hi 6 4
  set G := polyFrom (fun k => ((fullA k : ℚ) : ℝ)) (t.val ^ 2) 6 4 with hG
  have w : |b.rnd (z.hi * g) - t.val ^ 2 * G| ≤ 1.09e-4 / 2 ^ 53 := by
    have e₁ := b.rnd_err (z.hi * g)
    have g₃ : |g| ≤ 0.111135 := by have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
    have m₁ := abs_mul_le zh' g₃
    have m₂ := abs_mul_le zh g₁
    have m₃ := abs_mul_le zh' g₂
    have split : b.rnd (z.hi * g) - t.val ^ 2 * G = (b.rnd (z.hi * g) - z.hi * g) + z.hi * (g - G) + (z.hi - t.val ^ 2) * G := by
      ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [hU] at *; norm_num at *; linarith
  have i₇ : (b.ddInv 7).Near (1 / 7) (0.143 / 2 ^ 105) := by
    have := ddInv_near b (n := 7) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₅ : (b.ddInv 5).Near (1 / 5) (0.2001 / 2 ^ 105) := by
    have := ddInv_near b (n := 5) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₃ : (b.ddInv 3).Near (1 / 3) (0.3334 / 2 ^ 105) := by
    have := ddInv_near b (n := 3) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have u₁ := abs_mul_le v₂ g₁
  have s₁ := i₇.neg.addBigOne b (b.rnd_double _) w (L := 0.1428) (V := 0.143) (W := 2.714e-5) (E := 1.0901e-4 / 2 ^ 53)
    (by norm_num) (by norm_num) (u₁.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₁ := b.ddAddBigOne (Machine.ddNeg (b.ddInv 7)) (b.rnd (z.hi * g))
  have a₁ : |-(1 / 7) + t.val ^ 2 * G| ≤ 0.142885 := (abs_add_le _ _).trans (by norm_num at u₁ ⊢; linarith)
  have s₂ := hz.mul b s₁ (E := 2.663e-8 / 2 ^ 53) v₂ a₁ (by norm_num)
  have a₂ := abs_mul_le v₂ a₁
  have s₃ := i₅.addBig b s₂ (L := 0.1999) (V := 0.2001) (W := 3.49e-5) (E := 2.664e-8 / 2 ^ 53)
    (by norm_num) (by norm_num) (a₂.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₂ := b.ddAddBig (b.ddInv 5) (b.ddMul z p₁)
  have a₃ : |1 / 5 + t.val ^ 2 * (-(1 / 7) + t.val ^ 2 * G)| ≤ 0.200035 :=
    (abs_add_le _ _).trans (by norm_num at a₂ ⊢; linarith)
  have s₄ := hz.mul b s₃ (E := 58600 / 2 ^ 106) v₂ a₃ (by norm_num)
  have a₄ := abs_mul_le v₂ a₃
  have s₅ := i₃.neg.addBig b s₄ (L := 0.3333) (V := 0.3334) (W := 4.885e-5) (E := 58603 / 2 ^ 106)
    (by norm_num) (by norm_num) (a₄.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₃ := b.ddAddBig (Machine.ddNeg (b.ddInv 3)) (b.ddMul z p₂)
  have a₅ : |-(1 / 3) + t.val ^ 2 * (1 / 5 + t.val ^ 2 * (-(1 / 7) + t.val ^ 2 * G))| ≤ 0.333383 :=
    (abs_add_le _ _).trans (by norm_num at a₄ ⊢; linarith)
  have v₃ : |t.val * t.val ^ 2| ≤ 3.8162e-6 := (abs_mul_le hv v₂).trans (by norm_num)
  have t₁ := t₀.mul b hz (E := 5.5e-5 / 2 ^ 106) hv v₂ (by norm_num)
  have t₂ := t₁.mul b s₅ (E := 0.2237 / 2 ^ 106) v₃ a₅ (by norm_num)
  set y₁ := b.ddMul t z
  set y₂ := b.ddMul y₁ p₃
  have H := abs_nonneg t.hi
  have hp : |t.hi| ≤ 0.015628 := by have := ht.hi_le; rw [hU] at this; linarith
  have y₃ : |y₂.hi| ≤ 1e-4 * |t.hi| + 20 * η := by
    have k₁ := (ddMul_hi b ht hz.ok).1
    have k₂ := (ddMul_hi b t₁.ok s₅.ok).1
    have k₃ : |p₃.hi| ≤ 0.33339 := (s₅.hi_le a₅).trans (by norm_num)
    have k₄ : |t.hi| * |z.hi| ≤ |t.hi| * 2.44205e-4 := by gcongr
    have k₅ : |y₁.hi| * |p₃.hi| ≤ |y₁.hi| * 0.33339 := by gcongr
    linarith
  obtain ⟨o₁, o₂⟩ := b.ddAddBig_err ht t₂.ok (Build.leads_of (by linarith)) (by
    have : |t.hi| ≤ |t.hi + y₂.hi| + |y₂.hi| := by
      calc |t.hi| = |(t.hi + y₂.hi) - y₂.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith)
  refine ⟨o₁, ?_⟩
  have S : t.val + t.val * t.val ^ 2 * (-(1 / 3) + t.val ^ 2 * (1 / 5 + t.val ^ 2 * (-(1 / 7) + t.val ^ 2 * G)))
      = atanSum 10 t.val := by
    rw [hG, polyFrom_eq]
    norm_num [atanSum, Finset.sum_range_succ, fullA]; ring
  have t₃ := abs_arctan_sub_atanSum 10 t.val
  have t₄ : |t.val| ^ (2 * 10 + 1) / (2 * 10 + 1) ≤ 0.0001 / 2 ^ 106 := by
    calc _ ≤ (0.015627 : ℝ) ^ (2 * 10 + 1) / (2 * 10 + 1) := by gcongr
      _ ≤ _ := by norm_num
  have split : (b.ddAddBig t y₂).val - arctan t.val = ((b.ddAddBig t y₂).val - (t.val + y₂.val))
      + (y₂.val - t.val * t.val ^ 2 * (-(1 / 3) + t.val ^ 2 * (1 / 5 + t.val ^ 2 * (-(1 / 7) + t.val ^ 2 * G))))
      - (arctan t.val - atanSum 10 t.val) := by rw [← S]; ring
  rw [split]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have e := t₂.err
  rw [UU_val] at o₂
  push_cast at t₃
  have : 3.01 * (1 / 2 ^ 106 : ℝ) * (|t.hi| + |y₂.hi|) ≤ 3.01 * (1 / 2 ^ 106) * (0.015628 + 1e-4 * 0.015628 + 20 * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
  have : (20 : ℝ) * η ≤ 1e-30 := by rw [show (1e-30 : ℝ) = 1e-30 by rfl]; linarith [η_le_200, show (1 : ℝ) / 2 ^ 200 ≤ 1e-40 by norm_num]
  norm_num at *; linarith

/-! ## A t below 2^-135 -/

theorem rnd_crude (b : Build) {x X : ℝ} (h : |x| ≤ X) : |b.rnd x| ≤ 2 * X + η := by
  have := rnd_abs_le b x
  have U₁ : U ≤ 1 := by rw [U_val]; norm_num
  have := mul_le_mul_of_nonneg_right U₁ (abs_nonneg x)
  linarith

theorem prod_crude (b : Build) (n : ℕ) {x y P : ℝ} (h : |x * y| ≤ P) : |b.prod n x y| ≤ 2 * P + η := by
  have := b.prod_err n x y
  have U₁ : U ≤ 1 := by rw [U_val]; norm_num
  have := mul_le_mul_of_nonneg_right U₁ (abs_nonneg (x * y))
  have := abs_sub_abs_le_abs_sub (b.prod n x y) (x * y)
  linarith

theorem fastTwoSum_crude (b : Build) {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |(b.fastTwoSum x y).hi| ≤ 12 * X + 10 * Y + 7 * η ∧ |(b.fastTwoSum x y).lo| ≤ 12 * X + 10 * Y + 7 * η := by
  have hη := η_pos
  unfold Machine.fastTwoSum; dsimp only
  have s₁ := rnd_crude b (x := x + y) (X := X + Y) ((abs_add_le _ _).trans (by linarith))
  have s₂ := rnd_crude b (x := b.rnd (x + y) - x) (X := 3 * X + 2 * Y + η) ((abs_sub _ _).trans (by linarith))
  have s₃ := rnd_crude b (x := y - b.rnd (b.rnd (x + y) - x)) (X := 6 * X + 5 * Y + 3 * η) ((abs_sub _ _).trans (by linarith))
  have := abs_nonneg x
  have := abs_nonneg y
  constructor <;> linarith

theorem ddMul_crude (b : Build) {x y : DD ℝ} {X Y : ℝ} (x₁ : |x.hi| ≤ X) (x₂ : |x.lo| ≤ X) (y₁ : |y.hi| ≤ Y)
    (y₂ : |y.lo| ≤ Y) : |(b.ddMul x y).hi| ≤ 500 * (X * Y) + 300 * η ∧ |(b.ddMul x y).lo| ≤ 500 * (X * Y) + 300 * η := by
  have hη := η_pos
  have X₀ := (abs_nonneg _).trans x₁
  have Y₀ := (abs_nonneg _).trans y₁
  have m₁ := abs_mul_le x₁ y₁
  have m₂ := abs_mul_le x₁ y₂
  have m₃ := abs_mul_le x₂ y₁
  unfold Machine.ddMul Machine.twoProd; dsimp only
  have p₁ := rnd_crude b m₁
  have p₂ := rnd_crude b (x := x.hi * y.hi - b.rnd (x.hi * y.hi)) (X := 3 * (X * Y) + η) ((abs_sub _ _).trans (by linarith))
  have q₁ := prod_crude b 20 m₂
  have q₂ := prod_crude b 21 m₃
  have r₁ := rnd_crude b (x := b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi) (X := 4 * (X * Y) + 2 * η) ((abs_add_le _ _).trans (by linarith))
  have r₂ := rnd_crude b (x := b.rnd (x.hi * y.hi - b.rnd (x.hi * y.hi)) + b.rnd (b.prod 20 x.hi y.lo + b.prod 21 x.lo y.hi))
    (X := 14 * (X * Y) + 8 * η) ((abs_add_le _ _).trans (by linarith))
  obtain ⟨f₁, f₂⟩ := fastTwoSum_crude b p₁ r₂
  have := mul_nonneg X₀ Y₀
  constructor <;> linarith

theorem ddSqr_crude (b : Build) {x : DD ℝ} {X : ℝ} (x₁ : |x.hi| ≤ X) (x₂ : |x.lo| ≤ X) (X₁ : X ≤ 1) :
    |(b.ddSqr x).hi| ≤ 500 * (X * X) + 300 * η ∧ |(b.ddSqr x).lo| ≤ 500 * (X * X) + 300 * η := by
  have hη := η_pos
  have X₀ := (abs_nonneg _).trans x₁
  have m₁ := abs_mul_le x₁ x₁
  unfold Machine.ddSqr Machine.twoProd; dsimp only
  have p₁ := rnd_crude b m₁
  have p₂ := rnd_crude b (x := x.hi * x.hi - b.rnd (x.hi * x.hi)) (X := 3 * (X * X) + η) ((abs_sub _ _).trans (by linarith))
  have d₁ := rnd_crude b (x := 2 * x.hi) (X := 2 * X) (by rw [abs_mul, abs_two]; linarith)
  have m₂ : |b.rnd (2 * x.hi) * x.lo| ≤ 4 * (X * X) + η := by
    rw [abs_mul]
    calc _ ≤ (2 * (2 * X) + η) * X := mul_le_mul d₁ x₂ (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith
  have q₁ := prod_crude b 23 m₂
  have r₂ := rnd_crude b (x := b.rnd (x.hi * x.hi - b.rnd (x.hi * x.hi)) + b.prod 23 (b.rnd (2 * x.hi)) x.lo)
    (X := 14 * (X * X) + 6 * η) ((abs_add_le _ _).trans (by linarith))
  obtain ⟨f₁, f₂⟩ := fastTwoSum_crude b p₁ r₂
  have := mul_nonneg X₀ X₀
  constructor <;> linarith

theorem ddAddBig_crude (b : Build) {x y : DD ℝ} {X Y : ℝ} (x₁ : |x.hi| ≤ X) (x₂ : |x.lo| ≤ X) (y₁ : |y.hi| ≤ Y)
    (y₂ : |y.lo| ≤ Y) : |(b.ddAddBig x y).hi| ≤ 500 * (X + Y) + 300 * η ∧ |(b.ddAddBig x y).lo| ≤ 500 * (X + Y) + 300 * η := by
  have hη := η_pos
  unfold Machine.ddAddBig; dsimp only
  obtain ⟨s₁, s₂⟩ := fastTwoSum_crude b x₁ y₁
  have r₁ := rnd_crude b (x := x.lo + y.lo) (X := X + Y) ((abs_add_le _ _).trans (by linarith))
  have r₂ := rnd_crude b (x := (b.fastTwoSum x.hi y.hi).lo + b.rnd (x.lo + y.lo)) (X := 14 * X + 12 * Y + 8 * η)
    ((abs_add_le _ _).trans (by linarith))
  obtain ⟨f₁, f₂⟩ := fastTwoSum_crude b s₁ r₂
  have := (abs_nonneg _).trans x₁
  have := (abs_nonneg _).trans y₁
  constructor <;> linarith

theorem ddAddBigOne_crude (b : Build) {x : DD ℝ} {y X Y : ℝ} (x₁ : |x.hi| ≤ X) (x₂ : |x.lo| ≤ X) (y₁ : |y| ≤ Y) :
    |(b.ddAddBigOne x y).hi| ≤ 500 * (X + Y) + 300 * η ∧ |(b.ddAddBigOne x y).lo| ≤ 500 * (X + Y) + 300 * η := by
  have hη := η_pos
  unfold Machine.ddAddBigOne; dsimp only
  obtain ⟨s₁, s₂⟩ := fastTwoSum_crude b x₁ y₁
  have r₂ := rnd_crude b (x := (b.fastTwoSum x.hi y).lo + x.lo) (X := 13 * X + 10 * Y + 7 * η)
    ((abs_add_le _ _).trans (by linarith))
  obtain ⟨f₁, f₂⟩ := fastTwoSum_crude b s₁ r₂
  have := (abs_nonneg _).trans x₁
  have := (abs_nonneg _).trans y₁
  constructor <;> linarith

theorem ddInv_parts (b : Build) {n : ℕ} (hn : 0 < n) : |(b.ddInv n).hi| ≤ 2 ∧ |(b.ddInv n).lo| ≤ 2 := by
  have h := ddInv_near b hn
  have n₁ : |1 / (n : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
  have e : 1 / (n : ℝ) / 2 ^ 105 + 1 / 2 ^ 200 ≤ 1 / 1000 := by
    have : 1 / (n : ℝ) / 2 ^ 105 ≤ 1 / 2 ^ 105 := by gcongr; exact (abs_le.1 n₁).2
    have : (1 : ℝ) / 2 ^ 105 + 1 / 2 ^ 200 ≤ 1 / 1000 := by norm_num
    linarith
  have h₁ := h.hi_le n₁
  have h₂ := h.ok.small
  have U₁ : U ≤ 1 := by rw [U_val]; norm_num
  have : U * |(b.ddInv n).hi| ≤ 1 * |(b.ddInv n).hi| := mul_le_mul_of_nonneg_right U₁ (abs_nonneg _)
  constructor <;> linarith

theorem fullAtanSeries_double (b : Build) (t : DD ℝ) : IsDouble (b.fullAtanSeries t).hi ∧ IsDouble (b.fullAtanSeries t).lo := by
  unfold Machine.fullAtanSeries Machine.ddAddBig Machine.fastTwoSum; exact ⟨b.rnd_double _, b.rnd_double _⟩

/-- **atan of a tiny t**: the full kernel's sum stays below 2^-126. -/
theorem fullAtanSeries_tiny (b : Build) {t : DD ℝ} (h₁ : |t.hi| ≤ 1 / 2 ^ 135) (h₂ : |t.lo| ≤ 1 / 2 ^ 135) :
    |(b.fullAtanSeries t).hi| ≤ 1 / 2 ^ 126 ∧ |(b.fullAtanSeries t).lo| ≤ 1 / 2 ^ 126 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / 2 ^ 135 := ⟨_, rfl⟩
  rw [← hτ] at h₁ h₂
  have τ₀ : 0 < τ := by rw [hτ]; positivity
  have τ₁ : τ ≤ 1e-40 := by rw [hτ]; norm_num
  have ητ : η ≤ 1e-100 * τ := by
    have k : (1 : ℝ) / 2 ^ 940 ≤ 1e-100 := (pow_le_pow' (by norm_num)).trans (tiny670.trans (by norm_num))
    have e : (1 : ℝ) / 2 ^ 1075 = 1 / 2 ^ 135 * (1 / 2 ^ 940) := by
      rw [show (1075 : ℕ) = 135 + 940 by norm_num, pow_add, one_div_mul_one_div]
    have h := η_tiny
    rw [e, ← hτ] at h
    calc η ≤ τ * (1 / 2 ^ 940) := h
      _ ≤ τ * 1e-100 := mul_le_mul_of_nonneg_left k τ₀.le
      _ = 1e-100 * τ := mul_comm _ _
  have hη := η_pos
  have ττ : τ * τ ≤ 1e-40 * τ := mul_le_mul_of_nonneg_right τ₁ τ₀.le
  unfold Machine.fullAtanSeries; dsimp only
  obtain ⟨z₁, z₂⟩ := ddSqr_crude b h₁ h₂ (by linarith)
  set z := b.ddSqr t
  have zτ : 500 * (τ * τ) + 300 * η ≤ τ := by linarith
  have hR : (0 : ℚ) ≤ tAtan ^ 2 := by positivity
  have zh : |z.hi - 0| ≤ ((2 * u : ℚ) : ℝ) * (tAtan ^ 2 : ℚ) := by
    rw [sub_zero, tAtan_val]; push_cast; rw [u_cast, U_val]
    have : τ ≤ 1e-30 := by linarith
    norm_num; linarith
  obtain ⟨g₁, g₂⟩ := fullAtanTail_err b (z := 0) (z' := z.hi) (by rw [abs_zero]; exact_mod_cast hR) zh
  set g := b.horner b.fullAtanCoef z.hi 6 4
  have g₃ : |g| ≤ 1 := by have := abs_sub_abs_le_abs_sub g (polyFrom (fun k => ((fullA k : ℚ) : ℝ)) 0 6 4); rw [U_val] at g₂; linarith
  have w₁ := rnd_crude b (x := z.hi * g) (X := τ) (by rw [abs_mul]; nlinarith [abs_nonneg g, abs_nonneg z.hi])
  obtain ⟨i₁, i₂⟩ := ddInv_parts b (n := 7) (by norm_num)
  obtain ⟨j₁, j₂⟩ := ddInv_parts b (n := 5) (by norm_num)
  obtain ⟨k₁, k₂⟩ := ddInv_parts b (n := 3) (by norm_num)
  have n₁ : |(Machine.ddNeg (b.ddInv 7)).hi| ≤ 2 := by unfold Machine.ddNeg; rw [abs_neg]; exact i₁
  have n₂ : |(Machine.ddNeg (b.ddInv 7)).lo| ≤ 2 := by unfold Machine.ddNeg; rw [abs_neg]; exact i₂
  have n₃ : |(Machine.ddNeg (b.ddInv 3)).hi| ≤ 2 := by unfold Machine.ddNeg; rw [abs_neg]; exact k₁
  have n₄ : |(Machine.ddNeg (b.ddInv 3)).lo| ≤ 2 := by unfold Machine.ddNeg; rw [abs_neg]; exact k₂
  obtain ⟨p₁, p₂⟩ := ddAddBigOne_crude b n₁ n₂ w₁
  set P₁ := b.ddAddBigOne (Machine.ddNeg (b.ddInv 7)) (b.rnd (z.hi * g))
  have P₁₁ : |P₁.hi| ≤ 1001 := by linarith
  have P₁₂ : |P₁.lo| ≤ 1001 := by linarith
  obtain ⟨m₁, m₂⟩ := ddMul_crude b (z₁.trans zτ) (z₂.trans zτ) P₁₁ P₁₂
  obtain ⟨p₃, p₄⟩ := ddAddBig_crude b j₁ j₂ m₁ m₂
  set P₂ := b.ddAddBig (b.ddInv 5) (b.ddMul z P₁)
  have P₂₁ : |P₂.hi| ≤ 1001 := by linarith
  have P₂₂ : |P₂.lo| ≤ 1001 := by linarith
  obtain ⟨m₃, m₄⟩ := ddMul_crude b (z₁.trans zτ) (z₂.trans zτ) P₂₁ P₂₂
  obtain ⟨p₅, p₆⟩ := ddAddBig_crude b n₃ n₄ m₃ m₄
  set P₃ := b.ddAddBig (Machine.ddNeg (b.ddInv 3)) (b.ddMul z P₂)
  have P₃₁ : |P₃.hi| ≤ 1001 := by linarith
  have P₃₂ : |P₃.lo| ≤ 1001 := by linarith
  obtain ⟨y₁, y₂⟩ := ddMul_crude b h₁ h₂ (z₁.trans zτ) (z₂.trans zτ)
  have Y : 500 * (τ * τ) + 300 * η ≤ 1e-30 * τ := by linarith
  obtain ⟨y₃, y₄⟩ := ddMul_crude b (y₁.trans Y) (y₂.trans Y) P₃₁ P₃₂
  have Y' : 500 * (1e-30 * τ * 1001) + 300 * η ≤ 1e-20 * τ := by linarith
  obtain ⟨a₁, a₂⟩ := ddAddBig_crude b h₁ h₂ (y₃.trans Y') (y₄.trans Y')
  have e : (1 : ℝ) / 2 ^ 126 = 512 * τ := by rw [hτ]; norm_num
  rw [e]
  constructor <;> linarith

/-! ## The full kernel's sum with the base -/

theorem base_bounds {base : DD ℝ} {B : ℝ} (bOk : base.Ok) (hb : |base.val - B| ≤ 3.2 / 2 ^ 105) (hB : 0.0156 ≤ B)
    (hB' : B ≤ 3.1416) : 0.0154 ≤ base.hi ∧ base.hi ≤ 3.1418 ∧ |base.lo| ≤ U * 3.1418 := by
  have hb' := abs_le.1 hb
  have e105 : (3.2 : ℝ) / 2 ^ 105 ≤ 1e-31 := by norm_num
  have bv₁ : 0.0155 ≤ base.val := by linarith
  have bv₂ : base.val ≤ 3.1417 := by linarith
  have bl := bOk.small
  have k₂ : 0 ≤ base.hi := by
    by_contra hneg; push Not at hneg
    have : |base.hi| = -base.hi := abs_of_neg hneg
    have := U_le (abs_nonneg base.hi)
    unfold DD.val at bv₁; linarith [le_abs_self base.lo]
  rw [abs_of_nonneg k₂] at bl
  have := U_le k₂
  have h₁ : 0.0154 ≤ base.hi := by unfold DD.val at bv₁; linarith [le_abs_self base.lo]
  have h₂ : base.hi ≤ 3.1418 := by unfold DD.val at bv₂; linarith [neg_abs_le base.lo]
  exact ⟨h₁, h₂, bl.trans (mul_le_mul_of_nonneg_left h₂ U_pos.le)⟩

theorem timesSign_parts {x : DD ℝ} {side : ℝ} (hs : side = 1 ∨ side = -1) :
    |(Machine.ddTimesSign x side).hi| = |x.hi| ∧ |(Machine.ddTimesSign x side).lo| = |x.lo|
      ∧ (Machine.ddTimesSign x side).val = side * x.val := by
  obtain ⟨sa, -⟩ := side_cases hs
  unfold Machine.ddTimesSign DD.val
  refine ⟨?_, ?_, by ring⟩ <;> rw [abs_mul, sa, mul_one]

theorem timesSign_double {x : DD ℝ} {side : ℝ} (hs : side = 1 ∨ side = -1) (h₁ : IsDouble x.hi) (h₂ : IsDouble x.lo) :
    IsDouble (Machine.ddTimesSign x side).hi ∧ IsDouble (Machine.ddTimesSign x side).lo := by
  unfold Machine.ddTimesSign
  dsimp only
  rw [mul_comm x.hi, mul_comm x.lo]
  exact ⟨side_double hs h₁, side_double hs h₂⟩

theorem timesSign_ok {x : DD ℝ} {side : ℝ} (hs : side = 1 ∨ side = -1) (h : x.Ok) : (Machine.ddTimesSign x side).Ok := by
  obtain ⟨p₁, p₂, -⟩ := timesSign_parts (x := x) hs
  obtain ⟨d₁, d₂⟩ := timesSign_double (x := x) hs h.hi h.lo
  exact ⟨d₁, d₂, by rw [p₁, p₂]; exact h.small⟩

/-- `add_dominant` of a double-double from 0.015 to 4 and a pair far below it, of doubles. -/
theorem ddAddBig_small (b : Build) {x y : DD ℝ} {Y : ℝ} (hx : x.Ok) (x₁ : 0.015 ≤ x.hi) (x₂ : x.hi ≤ 4)
    (y₁ : IsDouble y.hi) (h₁ : |y.hi| ≤ Y) (h₂ : |y.lo| ≤ Y) (hY : Y ≤ 0.001) :
    (b.ddAddBig x y).Ok ∧ |(b.ddAddBig x y).val - (x.val + y.val)| ≤ 3.01 * (U * U) * x.hi + 3 * (U * Y) + 4 * η := by
  have U₀ := U_pos; have hη := η_pos
  have U₁ : U ≤ 1 / 10 ^ 15 := by rw [U_val]; norm_num
  have Y₀ : 0 ≤ Y := (abs_nonneg _).trans h₁
  have η₁ : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  have x₀ : 0 ≤ x.hi := by linarith
  have P₀ : 0 ≤ U * x.hi := mul_nonneg U₀.le x₀
  have Q₀ : 0 ≤ U * Y := mul_nonneg U₀.le Y₀
  have Px : U * x.hi ≤ 1 / 10 ^ 15 * x.hi := U_le x₀
  have QY : U * Y ≤ 1 / 10 ^ 15 * Y := U_le Y₀
  have xl := hx.small; rw [abs_of_nonneg x₀] at xl
  unfold Machine.ddAddBig; dsimp only
  have l₁ : Leads x.hi y.hi := .inl (by rw [abs_of_nonneg x₀]; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hx.hi y₁ l₁
  set s := b.fastTwoSum x.hi y.hi
  have sh : |s.hi - (x.hi + y.hi)| ≤ U * |x.hi + y.hi| + η := by rw [s₃]; exact b.rnd_err _
  have xy : |x.hi + y.hi| ≤ x.hi + Y := (abs_add_le _ _).trans (by rw [abs_of_nonneg x₀]; linarith)
  have xyU : U * |x.hi + y.hi| ≤ U * x.hi + U * Y := by
    have := mul_le_mul_of_nonneg_left xy U₀.le; linarith
  have sh₁ : 0.0139 ≤ s.hi := by linarith [(abs_le.1 sh).1, (abs_le.1 h₁).1]
  have sh₂ : s.hi ≤ x.hi + Y + (U * x.hi + U * Y) + η := by linarith [(abs_le.1 sh).2, (abs_le.1 h₁).2]
  have sl := s₁.small; rw [abs_of_nonneg (by linarith : 0 ≤ s.hi)] at sl
  have sl' : |s.lo| ≤ U * x.hi + U * Y + U * (U * x.hi) + U * (U * Y) + U * η := by
    have := mul_le_mul_of_nonneg_left sh₂ U₀.le
    have e : U * (x.hi + Y + (U * x.hi + U * Y) + η) = U * x.hi + U * Y + U * (U * x.hi) + U * (U * Y) + U * η := by ring
    linarith
  have r₁ := b.rnd_err (x.lo + y.lo)
  set R₁ := b.rnd (x.lo + y.lo)
  have xyl : |x.lo + y.lo| ≤ U * x.hi + Y := (abs_add_le _ _).trans (by linarith)
  have xylU : U * |x.lo + y.lo| ≤ U * (U * x.hi) + U * Y := by
    have := mul_le_mul_of_nonneg_left xyl U₀.le; linarith
  have R₁b : |R₁| ≤ U * x.hi + Y + (U * (U * x.hi) + U * Y) + η := by
    have := abs_sub_abs_le_abs_sub R₁ (x.lo + y.lo); linarith
  have r₂ := b.rnd_err (s.lo + R₁)
  set R₂ := b.rnd (s.lo + R₁)
  have sR : |s.lo + R₁| ≤ 2 * (U * x.hi) + 2 * (U * Y) + 2 * (U * (U * x.hi)) + U * (U * Y) + U * η + Y + η := by
    have := abs_add_le s.lo R₁; linarith
  have sRU := mul_le_mul_of_nonneg_left sR U₀.le
  have UPx : U * (U * x.hi) ≤ 1 / 10 ^ 15 * (U * x.hi) := U_le P₀
  have UQ : U * (U * Y) ≤ 1 / 10 ^ 15 * (U * Y) := U_le Q₀
  have Uη : U * η ≤ 1 / 10 ^ 15 * η := U_le hη.le
  have R₂b : |R₂| ≤ 0.002 := by
    have := abs_sub_abs_le_abs_sub R₂ (s.lo + R₁)
    have := U_le (abs_nonneg (s.lo + R₁))
    have := mul_nonneg U₀.le P₀
    have := mul_nonneg U₀.le Q₀
    have := mul_nonneg U₀.le hη.le
    linarith
  have l₂ : Leads s.hi R₂ := .inl (by rw [abs_of_nonneg (by linarith : 0 ≤ s.hi)]; linarith)
  obtain ⟨f₁, f₂, -⟩ := b.fastTwoSum_spec s₁.hi (b.rnd_double _) l₂
  refine ⟨f₁, ?_⟩
  rw [f₂]
  have e : s.hi + R₂ - (x.val + y.val) = (R₂ - (s.lo + R₁)) + (R₁ - (x.lo + y.lo)) := by
    have : s.hi + s.lo = x.hi + y.hi := s₂
    unfold DD.val; linear_combination this
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have e₂ : U * (2 * (U * x.hi) + 2 * (U * Y) + 2 * (U * (U * x.hi)) + U * (U * Y) + U * η + Y + η)
      = 2 * (U * (U * x.hi)) + 2 * (U * (U * Y)) + 2 * (U * (U * (U * x.hi))) + U * (U * (U * Y)) + U * (U * η)
        + U * Y + U * η := by ring
  have n₁ : 0 ≤ U * (U * x.hi) := mul_nonneg U₀.le P₀
  have n₂ : 0 ≤ U * (U * Y) := mul_nonneg U₀.le Q₀
  have k₁ : U * (U * (U * x.hi)) ≤ 1 / 10 ^ 15 * (U * (U * x.hi)) := U_le n₁
  have k₂ : U * (U * (U * Y)) ≤ 1 / 10 ^ 15 * (U * (U * Y)) := U_le n₂
  have k₃ : U * (U * η) ≤ 1 / 10 ^ 15 * (U * η) := U_le (mul_nonneg U₀.le hη.le)
  have k₄ : U * (U * x.hi) = U * U * x.hi := by ring
  have k₅ : 0 ≤ U * η := mul_nonneg U₀.le hη.le
  rw [e₂] at sRU
  linarith

set_option maxHeartbeats 1000000 in
/-- **The full kernel**: base ± atan t, for a double-double t with |t| ≤ 0.0078127 and any base of the table, or a t below
2^-135 and a base past atan(1/64). -/
theorem fullAngle_err (b : Build) {t base : DD ℝ} {B side : ℝ} (hs : side = 1 ∨ side = -1)
    (bOk : base.Ok) (hb : |base.val - B| ≤ 3.2 / 2 ^ 105) (hB : 0 ≤ B) (hB' : B ≤ 3.1416)
    (ht : (t.Ok ∧ |t.val| ≤ 0.0078127 ∧ (base = ⟨0, 0⟩ ∨ 0.0156 ≤ B))
      ∨ (|t.hi| ≤ 1 / 2 ^ 135 ∧ |t.lo| ≤ 1 / 2 ^ 135 ∧ 0.0156 ≤ B)) :
    (b.fullAngle t base side).Ok ∧ |(b.fullAngle t base side).val - (B + side * arctan t.val)| ≤ 16.2 / 2 ^ 106 := by
  have U₀ := U_pos; have hη := η_pos
  have hU := U_val
  have η₁ : η ≤ 1 / 10 ^ 200 := η_tiny.trans ((pow_le_pow' (by norm_num)).trans tiny670)
  have UU := UU_val
  obtain ⟨sa, -⟩ := side_cases hs
  have hb' := abs_le.1 hb
  have e105 : (3.2 : ℝ) / 2 ^ 105 = 6.4 / 2 ^ 106 := by norm_num
  rw [fullAngle_eq]
  set a := b.fullAtanSeries t
  set y := Machine.ddTimesSign a side
  obtain ⟨yh, yl, yv⟩ := timesSign_parts (x := a) hs
  rcases ht with ⟨tOk, tv, hB0⟩ | ⟨t₁, t₂, hbig⟩
  · have A := fullAtanSeries_err b tOk (tv.trans (by norm_num))
    have at₁ : |arctan t.val| ≤ 0.0078127 := (abs_arctan_le t.val).trans tv
    have ah' : |a.hi| ≤ 0.007813 := (A.hi_le at₁).trans (by norm_num)
    have ah : |a.hi| ≤ 0.01563 := ah'.trans (by norm_num)
    have yOk := timesSign_ok hs A.ok
    have yE : |y.val - side * arctan t.val| ≤ 0.271 / 2 ^ 106 := by
      rw [yv, ← mul_sub, abs_mul, sa, one_mul]; exact A.err
    rcases hB0 with hz | hbig
    · have bh : base.hi = 0 := by rw [hz]
      have bv : base.val = 0 := by rw [hz]; simp [DD.val]
      obtain ⟨o₁, o₂⟩ := b.ddAddBig_err bOk yOk (by rw [bh]; exact .inr (.inl rfl))
        (by rw [bh, abs_zero, zero_add, zero_add]; have := abs_nonneg y.hi; have := Build.slack_pos; linarith)
      refine ⟨o₁, ?_⟩
      rw [bv] at hb'
      rw [bh, abs_zero, zero_add, yh] at o₂
      have o₂' : |(b.ddAddBig base y).val - (base.val + y.val)| ≤ 3.01 * (U * U) * |a.hi| := o₂
      calc _ = |((b.ddAddBig base y).val - (base.val + y.val)) + (y.val - side * arctan t.val) - B| := by
            rw [bv]; congr 1; ring
        _ ≤ |(b.ddAddBig base y).val - (base.val + y.val)| + |y.val - side * arctan t.val| + |B| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by
          have : |B| ≤ 3.2 / 2 ^ 105 := by rw [abs_le]; constructor <;> linarith
          have : 3.01 * (U * U) * |a.hi| ≤ 3.01 * (U * U) * 0.01563 := by gcongr
          rw [UU] at this o₂'; linarith
    · obtain ⟨bh₁, bh₂, -⟩ := base_bounds bOk hb hbig hB'
      have l : Leads base.hi y.hi := .inl (by rw [yh, abs_of_nonneg (by linarith : 0 ≤ base.hi)]; linarith)
      obtain ⟨o₁, o₂⟩ := b.ddAddBig_err bOk yOk l (by
        rw [yh, abs_of_nonneg (by linarith : 0 ≤ base.hi)]
        have : base.hi - |y.hi| ≤ |base.hi + y.hi| := by
          have := abs_sub_abs_le_abs_sub base.hi (-y.hi)
          rw [sub_neg_eq_add, abs_neg, abs_of_nonneg (by linarith : 0 ≤ base.hi)] at this; exact this
        rw [yh] at this
        have := Build.slack_pos
        linarith)
      refine ⟨o₁, ?_⟩
      rw [yh, abs_of_nonneg (by linarith : 0 ≤ base.hi)] at o₂
      have o₂' : |(b.ddAddBig base y).val - (base.val + y.val)| ≤ 3.01 * (U * U) * (base.hi + |a.hi|) := o₂
      calc _ = |((b.ddAddBig base y).val - (base.val + y.val)) + (y.val - side * arctan t.val) + (base.val - B)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by
          have : 3.01 * (U * U) * (base.hi + |a.hi|) ≤ 3.01 * (U * U) * (3.1418 + 0.01563) := by gcongr
          rw [UU] at this o₂'; linarith
  · obtain ⟨bh₁, bh₂, -⟩ := base_bounds bOk hb hbig hB'
    obtain ⟨a₁, a₂⟩ := fullAtanSeries_tiny b t₁ t₂
    obtain ⟨d₁, d₂⟩ := fullAtanSeries_double b t
    obtain ⟨e₁, e₂⟩ := timesSign_double (x := a) hs d₁ d₂
    have c : (1 : ℝ) / 2 ^ 126 ≤ 0.001 := by norm_num
    obtain ⟨o₁, o₂⟩ := ddAddBig_small b bOk (by linarith) (by linarith) e₁ (by rw [yh]; exact a₁) (by rw [yl]; exact a₂) c
    refine ⟨o₁, ?_⟩
    have o₂' : |(b.ddAddBig base y).val - (base.val + y.val)| ≤ 3.01 * (U * U) * base.hi + 3 * (U * (1 / 2 ^ 126)) + 4 * η := o₂
    have tv : |t.val| ≤ 2 / 2 ^ 135 := by unfold DD.val; have := abs_add_le t.hi t.lo; linarith
    have at₁ : |side * arctan t.val| ≤ 2 / 2 ^ 135 := by rw [abs_mul, sa, one_mul]; exact (abs_arctan_le _).trans tv
    have yv' : |y.val| ≤ 2 / 2 ^ 126 := by unfold DD.val; have := abs_add_le y.hi y.lo; rw [yh, yl] at this; linarith
    calc _ = |((b.ddAddBig base y).val - (base.val + y.val)) + y.val - side * arctan t.val + (base.val - B)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by
        have k₁ : 3.01 * (U * U) * base.hi ≤ 3.01 * (U * U) * 3.1418 := by gcongr
        have k₂ : U * (1 / 2 ^ 126) ≤ 1 / 2 ^ 170 := by rw [hU]; norm_num
        rw [UU] at k₁ o₂'
        have : (2 : ℝ) / 2 ^ 126 + 2 / 2 ^ 135 + 3 / 2 ^ 170 + 4 / 10 ^ 200 ≤ 0.001 / 2 ^ 106 := by norm_num
        linarith

end Libq
