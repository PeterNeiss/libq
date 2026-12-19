module

public import Libq.AsinTail

/-!
# The lean double-double kernel of asin and acos, assembled

`lean::arc_value`: nπ/128 plus or minus d.hi and the tail, in exact fast two-sums.
-/

@[expose] public section

namespace Libq
open Real

/-! ## π/128 -/

theorem piStep_facts (b : Build) : IsDouble b.ddPiStep.hi ∧ IsDouble b.ddPiStep.lo ∧ 0.02454 ≤ b.ddPiStep.hi
    ∧ b.ddPiStep.hi ≤ 0.02455 ∧ |b.ddPiStep.lo| ≤ 1e-17 ∧ |b.ddPiStep.val - π / 128| ≤ 1e-33 := by
  have hU := U_val; have hη := η_pos; have ηs := η_le_UU; have π₁ := pi_gt_d6; have π₂ := pi_lt_d4
  obtain ⟨o, e⟩ := ofFixed_err b (piQ 136) (S := 136) (by norm_num)
  set O := b.ofFixed (piQ 136) 136
  have pq := piQ_err 136
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  have pv : |(piQ 136 : ℝ) / 2 ^ 136 - π| ≤ 1 / 2 ^ 136 := by
    rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, mul_comm]; linarith
  have pa : |(piQ 136 : ℝ) / 2 ^ 136| ≤ 3.1417 := by
    have := abs_sub_abs_le_abs_sub ((piQ 136 : ℝ) / 2 ^ 136) π
    rw [abs_of_pos pi_pos] at this; have : (1 : ℝ) / 2 ^ 136 ≤ 1e-30 := by norm_num
    linarith
  have Ov : |O.val - π| ≤ 1e-31 := by
    have : 1 / 2 ^ 105 * |(piQ 136 : ℝ) / 2 ^ 136| ≤ 1 / 2 ^ 105 * 3.1417 := by gcongr
    have k : |O.val - π| ≤ |O.val - (piQ 136 : ℝ) / 2 ^ 136| + |(piQ 136 : ℝ) / 2 ^ 136 - π| := by
      calc |O.val - π| = |(O.val - (piQ 136 : ℝ) / 2 ^ 136) + ((piQ 136 : ℝ) / 2 ^ 136 - π)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    norm_num at *; linarith
  have h₁ := b.rnd_mul_zpow o.hi (-7)
  have h₂ := b.rnd_mul_zpow o.lo (-7)
  have z : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
  rw [z] at h₁ h₂
  have Oh := o.hi_near
  have Ol := o.lo_le
  have Ov' : |O.val| ≤ 3.1417 := by have := abs_sub_abs_le_abs_sub O.val π; rw [abs_of_pos pi_pos] at this; linarith
  have eh : b.ddPiStep.hi = b.rnd (O.hi * (1 / 128)) := by
    change b.rnd (O.hi * 2 ^ (-7 : ℤ)) = _; rw [z]
  have el : b.ddPiStep.lo = b.rnd (O.lo * (1 / 128)) := by
    change b.rnd (O.lo * 2 ^ (-7 : ℤ)) = _; rw [z]
  have ev : b.ddPiStep.val = b.ddPiStep.hi + b.ddPiStep.lo := rfl
  have η₀ : η ≤ 1e-40 := by
    have : U * U ≤ 1e-31 := UU_le
    linarith
  have Ohv : 3.1415 ≤ O.hi ∧ O.hi ≤ 3.1417 := by
    have := (abs_le.1 Oh); have := (abs_le.1 Ov)
    have : 1.001 * U * |O.val| ≤ 1.001 * U * 3.1417 := by gcongr
    rw [hU] at *; constructor <;> linarith
  have Olv : |O.lo| ≤ 4e-16 := by
    have : 1.001 * U * |O.val| ≤ 1.001 * U * 3.1417 := by gcongr
    rw [hU] at *; linarith
  refine ⟨b.rnd_double _, b.rnd_double _, ?_, ?_, ?_, ?_⟩
  · rw [eh]; have := (abs_le.1 h₁).1; linarith
  · rw [eh]; have := (abs_le.1 h₁).2; linarith
  · rw [el]; have := abs_sub_abs_le_abs_sub (b.rnd (O.lo * (1 / 128))) (O.lo * (1 / 128))
    rw [abs_mul] at this; norm_num at this; linarith
  · rw [ev, eh, el]
    have e : b.rnd (O.hi * (1 / 128)) + b.rnd (O.lo * (1 / 128)) - π / 128
        = (b.rnd (O.hi * (1 / 128)) - O.hi * (1 / 128)) + (b.rnd (O.lo * (1 / 128)) - O.lo * (1 / 128))
          + (O.val - π) / 128 := by unfold DD.val; ring
    rw [e]
    have := abs_add_le ((b.rnd (O.hi * (1 / 128)) - O.hi * (1 / 128)) + (b.rnd (O.lo * (1 / 128)) - O.lo * (1 / 128)))
      ((O.val - π) / 128)
    have := abs_add_le (b.rnd (O.hi * (1 / 128)) - O.hi * (1 / 128)) (b.rnd (O.lo * (1 / 128)) - O.lo * (1 / 128))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at *
    linarith

/-! ## Where n = 0 -/

theorem double_tiny {x : ℝ} (hx : IsDouble x) (h : |x| < 2 ^ (-1074 : ℤ)) : x = 0 := by
  obtain ⟨m, e, hm, he, rfl⟩ := hx
  have p : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at h
  have : |(m : ℝ)| < 1 := by
    by_contra c; push Not at c
    have : 1 * 2 ^ e ≤ |(m : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right c (by positivity)
    linarith
  have m₁ : |m| < 1 := by rw [← Int.cast_abs] at this; exact_mod_cast this
  have : m = 0 := Int.abs_lt_one_iff.mp m₁
  simp [this]

theorem rnd_tiny (b : Build) {x : ℝ} (h : |x| ≤ 2 ^ (-1076 : ℤ)) : b.rnd x = 0 := by
  have n := b.rnd_nearest x 0 isDouble_zero
  rw [zero_sub, abs_neg] at n
  refine double_tiny (b.rnd_double x) ?_
  have := abs_sub_abs_le_abs_sub (b.rnd x) x
  have e : (2 : ℝ) ^ (-1076 : ℤ) * 4 = 2 ^ (-1074 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
  have : (0 : ℝ) < 2 ^ (-1076 : ℤ) := by positivity
  linarith

/-- The table at j = 0 and at j = 64 (sin 0 = 0, sin(π/2) = 1, sin π = 0). -/
theorem sinTable_edges (b : Build) : b.sinTable 0 = ⟨0, 0⟩ ∧ b.sinTable 64 = ⟨1, 0⟩ ∧ b.sinTable 128 = ⟨0, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Machine.sinTable; simp [sinEntry_zero]
  · unfold Machine.sinTable Machine.sinEntry; simp
  · unfold Machine.sinTable; simp [sinEntry_zero]

theorem arcD_edge0 (b : Build) {a w : DD ℝ} (o : a.Ok) :
    (b.twoSum (b.twoProd a.hi 1).hi (-(b.twoProd w.hi 0).hi)).hi = a.hi ∧ arcDl b a w ⟨0, 0⟩ ⟨1, 0⟩ = a.lo := by
  have z : ∀ x : ℝ, b.rnd (x * 0) = 0 := fun x => by rw [mul_zero, b.rnd_zero]
  constructor
  · simp [Machine.twoSum, Machine.twoProd, b.rnd_eq o.hi, b.rnd_zero]
  · simp [arcDl, Machine.twoSum, Machine.twoProd, b.rnd_eq o.hi, b.rnd_eq o.lo, b.rnd_zero]

theorem arcD_edge64 (b : Build) {a w : DD ℝ} (wO : w.Ok) :
    (b.twoSum (b.twoProd a.hi 0).hi (-(b.twoProd w.hi 1).hi)).hi = -w.hi ∧ arcDl b a w ⟨1, 0⟩ ⟨0, 0⟩ = -w.lo := by
  constructor
  · simp [Machine.twoSum, Machine.twoProd, b.rnd_eq wO.hi, b.rnd_zero, b.rnd_neg]
  · simp [arcDl, Machine.twoSum, Machine.twoProd, b.rnd_eq wO.hi, b.rnd_eq wO.lo, b.rnd_zero, b.rnd_neg]

theorem tailHorner (b : Build) {t z : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 2.9929e-4) (tz' : |t - z| ≤ 2.9931e-4 * U) :
    |b.horner b.leanAsinCoef t 5 0| ≤ 0.16671 := by
  have hU := U_val; have U₀ := U_pos
  obtain ⟨H₁, H₂⟩ := tailHB_facts
  have H₁' : ((tailHB.1 : ℚ) : ℝ) ≤ 0.1667 := by
    have := (Rat.cast_le (K := ℝ)).2 H₁; norm_num at this ⊢; linarith
  have H₂' : ((tailHB.2 : ℚ) : ℝ) ≤ 0.334 * U := by
    have := (Rat.cast_le (K := ℝ)).2 H₂; rw [Rat.cast_mul, u_cast] at this; norm_num at this ⊢; linarith
  have tz : |t - z| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) := by
    have e : ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) = 1.0001 * U * 0.0173 ^ 2 := by
      rw [← u_cast]; push_cast; norm_num
    rw [e]; refine tz'.trans ?_; nlinarith
  have zz : |z| ≤ (((173 / 10000) ^ 2 : ℚ) : ℝ) := by rw [abs_of_nonneg z₀]; push_cast; norm_num; linarith
  obtain ⟨hm, he⟩ := horner_err b (c := b.leanAsinCoef) (a := asinA) (e := fun _ => 10001 / 10000 * u)
    (by norm_num) (by norm_num [u]) (fun _ => by norm_num [u]) zz tz 5 0 (fun i hi => by
      simpa using leanAsinCoef_err b (k := 0 + i) (by omega))
  change _ ≤ ((tailHB.1 : ℚ) : ℝ) at hm
  change _ ≤ ((tailHB.2 : ℚ) : ℝ) at he
  have := abs_sub_abs_le_abs_sub (b.horner b.leanAsinCoef t 5 0) (polyFrom (fun k => ((asinA k : ℚ) : ℝ)) z 5 0)
  rw [hU] at H₂'; linarith

/-- Where dl is within U of d.hi, so is the tail's sum: it leads no fast two-sum astray. -/
theorem arcTail_lead (b : Build) {dh dl : ℝ} (hl : IsDouble dl) (dh₁ : |dh| ≤ 0.0173)
    (dl₁ : |dl| ≤ U * |dh|) : |b.rnd (arcC b dh + arcE b dh dl)| ≤ |dh| := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  rcases lt_or_ge |dh| (2 ^ (-1022 : ℤ)) with sm | big
  · have d0 : dl = 0 := double_tiny hl (by
      have : U * |dh| ≤ U * 2 ^ (-1022 : ℤ) := mul_le_mul_of_nonneg_left sm.le U₀.le
      have e : U * (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1075 : ℤ) := by
        rw [U, ← zpow_add₀ (by norm_num)]; norm_num
      have : (2 : ℝ) ^ (-1075 : ℤ) < 2 ^ (-1074 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      linarith)
    have t0 : b.rnd (dh * dh) = 0 := rnd_tiny b (by
      rw [abs_mul]
      have : |dh| * |dh| ≤ 2 ^ (-1022 : ℤ) * 2 ^ (-1022 : ℤ) := mul_le_mul sm.le sm.le (abs_nonneg _) (by positivity)
      refine this.trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    unfold arcC arcE
    simp only [d0, t0, mul_zero, zero_mul, add_zero, b.rnd_zero]
    simp
  · have ηd : η ≤ U * |dh| := by
      have e : U * (2 : ℝ) ^ (-1022 : ℤ) = η := by rw [U, η, ← zpow_add₀ (by norm_num)]; norm_num
      rw [← e]; exact mul_le_mul_of_nonneg_left big U₀.le
    set z := dh * dh with hz
    have z₀ : 0 ≤ z := mul_self_nonneg dh
    have z₁ : z ≤ 2.9929e-4 := by
      have : z ≤ 0.0173 ^ 2 := by rw [hz, ← sq, ← sq_abs]; gcongr
      norm_num at this ⊢; linarith
    have te := b.rnd_err z
    rw [abs_of_nonneg z₀] at te
    set t := b.rnd z
    have tz' : |t - z| ≤ 2.9931e-4 * U := by
      have : U * z ≤ U * 2.9929e-4 := by gcongr
      have : η ≤ 0.00002e-4 * U := by have := η_le_UU; rw [hU] at *; norm_num at *; linarith
      linarith
    have hP := tailHorner b z₀ z₁ tz'
    have t₁ : |t| ≤ 2.993e-4 := by
      have := abs_sub_abs_le_abs_sub t z; rw [abs_of_nonneg z₀] at this
      have : 2.9931e-4 * U ≤ 0.00001e-4 := by rw [hU]; norm_num
      linarith
    have uu : U ≤ 1e-15 := by rw [hU]; norm_num
    obtain ⟨-, F₁⟩ := rnd_bound b (x := dl * (1 / 2 * t) + dl) (X := 1.0002 * U * |dh|) (by
      rw [show dl * (1 / 2 * t) + dl = dl * (1 + t / 2) by ring, abs_mul]
      have : |1 + t / 2| ≤ 1.0002 := by rw [abs_le]; constructor <;> nlinarith [abs_le.1 t₁]
      have := mul_le_mul dl₁ this (abs_nonneg _) (by positivity)
      linarith)
    obtain ⟨-, p₁⟩ := rnd_bound b (x := dh * t) (X := 2.993e-4 * |dh|) (by
      rw [abs_mul]; nlinarith [abs_nonneg dh, abs_nonneg t])
    set p5 := b.rnd (dh * t)
    have pq : |p5 * b.horner b.leanAsinCoef t 5 0| ≤ ((1 + U) * (2.993e-4 * |dh|) + η) * 0.16671 := by
      rw [abs_mul]; exact mul_le_mul p₁ hP (abs_nonneg _) (by positivity)
    have q5m : |p5 * b.horner b.leanAsinCoef t 5 0| ≤ 0.0000501 * |dh| := by nlinarith [abs_nonneg dh]
    obtain ⟨-, l₁⟩ := rnd_bound b (x := p5 * b.horner b.leanAsinCoef t 5 0 + b.rnd (dl * (1 / 2 * t) + dl))
      (X := 0.0000502 * |dh|) (by
      have := abs_add_le (p5 * b.horner b.leanAsinCoef t 5 0) (b.rnd (dl * (1 / 2 * t) + dl)); nlinarith [abs_nonneg dh])
    have e : b.rnd (arcC b dh + arcE b dh dl) = b.rnd (p5 * b.horner b.leanAsinCoef t 5 0 + b.rnd (dl * (1 / 2 * t) + dl)) := rfl
    rw [e]; nlinarith [abs_nonneg dh]

/-! ## The sums -/

set_option maxHeartbeats 2000000 in
/-- **nπ/128 + side·(d.hi + e + c)** in the code's exact fast two-sums and its last fma, for 0 ≤ n ≤ 128 an integer:
only that fma rounds at the size of c. -/
theorem arcSum_err (b : Build) {k : ℕ} (hk : k ≤ 128) {n side dh e c : ℝ} (hn : n = k) (hs : side = 1 ∨ side = -1)
    (hd : IsDouble dh) (he : IsDouble e) (dh₁ : |dh| ≤ 0.0173) (e₁ : |e| ≤ 7.0016 * U) (c₁ : |c| ≤ 8.6336e-7)
    (hL : k = 0 → |b.rnd (c + e)| ≤ |dh|) :
    (b.fastTwoSum (b.fastTwoSum (b.twoProd n b.ddPiStep.hi).hi (side * dh)).hi
        (b.rnd (side * c + b.rnd ((b.fastTwoSum (b.twoProd n b.ddPiStep.hi).hi (side * dh)).lo
          + b.rnd ((b.twoProd n b.ddPiStep.hi).lo + b.rnd (b.prod 96 n b.ddPiStep.lo + side * e)))))).Ok
      ∧ |(b.fastTwoSum (b.fastTwoSum (b.twoProd n b.ddPiStep.hi).hi (side * dh)).hi
        (b.rnd (side * c + b.rnd ((b.fastTwoSum (b.twoProd n b.ddPiStep.hi).hi (side * dh)).lo
          + b.rnd ((b.twoProd n b.ddPiStep.hi).lo + b.rnd (b.prod 96 n b.ddPiStep.lo + side * e)))))).val
          - (n * (π / 128) + side * (dh + e + c))| ≤ 0.96e-22 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have ηs := η_le_UU
  have uu : U ≤ 1e-15 := by rw [hU]; norm_num
  have η₀ : η ≤ 1e-40 := by
    have : U * U ≤ 1e-31 := UU_le
    linarith
  obtain ⟨sa, ss⟩ := side_cases hs
  obtain ⟨Ph, Pl, P₁, P₂, P₃, P₄⟩ := piStep_facts b
  set PS := b.ddPiStep
  have kd : IsDouble n := by rw [hn]; simpa using isDouble_int (n := k) (by rw [abs_of_nonneg (by positivity)]; norm_cast; omega)
  have k₀ : 0 ≤ n := by rw [hn]; positivity
  have k₁ : n ≤ 128 := by rw [hn]; exact_mod_cast hk
  have sd := side_double hs hd
  have se := side_double hs he
  have sdh : |side * dh| = |dh| := by rw [abs_mul, sa, one_mul]
  have sc : |side * c| = |c| := by rw [abs_mul, sa, one_mul]
  have sei : |side * e| = |e| := by rw [abs_mul, sa, one_mul]
  have ce : |c + e| ≤ 8.63361e-7 := by have := abs_add_le c e; rw [hU] at e₁; linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · -- n = 0: every part is exact but for the fma
    have n0 : n = 0 := by rw [hn, hk0]; simp
    subst n0
    have L := hL hk0
    have qh : (b.twoProd 0 PS.hi).hi = 0 := by simp [Machine.twoProd, b.rnd_zero]
    have ql : (b.twoProd 0 PS.hi).lo = 0 := by simp [Machine.twoProd, b.rnd_zero]
    have vh : (b.fastTwoSum 0 (side * dh)).hi = side * dh := by simp [Machine.fastTwoSum, b.rnd_eq sd]
    have vl : (b.fastTwoSum 0 (side * dh)).lo = 0 := by simp [Machine.fastTwoSum, b.rnd_eq sd, b.rnd_zero]
    have pr : b.prod 96 0 PS.lo = 0 := by unfold Machine.prod; split_ifs <;> simp [b.rnd_zero]
    rw [qh, ql, vh, vl, pr, zero_add, zero_add, zero_add, b.rnd_eq se, b.rnd_eq se, b.rnd_eq se]
    have key : b.rnd (side * c + side * e) = side * b.rnd (c + e) := by
      rcases hs with rfl | rfl
      · simp
      · rw [show -1 * c + -1 * e = -(c + e) by ring, b.rnd_neg]; ring
    rw [key]
    have sr := side_double hs (b.rnd_double (c + e))
    obtain ⟨f₁, f₂, -⟩ := b.fastTwoSum_spec sd sr (.inl (by rw [sdh, abs_mul, sa, one_mul]; exact L))
    refine ⟨f₁, ?_⟩
    rw [f₂, show side * dh + side * b.rnd (c + e) - (0 * (π / 128) + side * (dh + e + c))
      = side * (b.rnd (c + e) - (c + e)) by ring, abs_mul, sa, one_mul]
    obtain ⟨r₁, -⟩ := rnd_bound b ce
    have : U * 8.63361e-7 ≤ 0.9586e-22 := by rw [hU]; norm_num
    linarith
  · have kn : 1 ≤ n := by rw [hn]; exact_mod_cast hk1
    obtain ⟨q₁, q₂, qv, qh, ql⟩ := b.twoProd_spec kd Ph
    set q := b.twoProd n PS.hi
    have kP : |n * PS.hi| ≤ 3.1424 := by rw [abs_mul, abs_of_nonneg k₀, abs_of_nonneg (by linarith)]; nlinarith
    have kP₀ : 0.02454 ≤ n * PS.hi := by nlinarith
    have qh₁ : 0.0245 ≤ |q.hi| := by
      have := (abs_le.1 qh).1; have : U * |n * PS.hi| ≤ U * 3.1424 := by gcongr
      rw [le_abs]; left; linarith
    have qh₂ : |q.hi| ≤ 3.1425 := by
      have := abs_sub_abs_le_abs_sub q.hi (n * PS.hi); have : U * |n * PS.hi| ≤ U * 3.1424 := by gcongr
      linarith
    have ql₁ : |q.lo| ≤ 3.1424 * U + 2 * η := by
      have : U * |n * PS.hi| ≤ U * 3.1424 := by gcongr
      linarith
    obtain ⟨vO, vv, vh⟩ := b.fastTwoSum_spec q₁ sd (.inl (by rw [sdh]; linarith))
    set v := b.fastTwoSum q.hi (side * dh)
    have vsum : |q.hi + side * dh| ≤ 3.16 := by have := abs_add_le q.hi (side * dh); linarith
    have vh₂ : 0.0071 ≤ |v.hi| := by
      rw [vh]
      have a₁ : 0.0072 ≤ |q.hi + side * dh| := by
        have := abs_sub_abs_le_abs_sub q.hi (-(side * dh)); rw [sub_neg_eq_add, abs_neg] at this; linarith
      have := abs_sub_abs_le_abs_sub (q.hi + side * dh) (b.rnd (q.hi + side * dh))
      have r := b.rnd_err (q.hi + side * dh); have : U * |q.hi + side * dh| ≤ U * 3.16 := by gcongr
      rw [abs_sub_comm] at r; linarith
    have vh₁ : |v.hi| ≤ 3.17 := by
      rw [vh]; have := abs_sub_abs_le_abs_sub (b.rnd (q.hi + side * dh)) (q.hi + side * dh)
      have := b.rnd_err (q.hi + side * dh); have : U * |q.hi + side * dh| ≤ U * 3.16 := by gcongr
      linarith
    have vl₁ : |v.lo| ≤ 3.17 * U := vO.small.trans (by nlinarith)
    have pe := b.prod_err 96 n PS.lo
    set pr := b.prod 96 n PS.lo
    have kl : |n * PS.lo| ≤ 1.28e-15 := by rw [abs_mul, abs_of_nonneg k₀]; nlinarith [abs_nonneg PS.lo]
    have pr₁ : |pr| ≤ 1.3e-15 := by
      have := abs_sub_abs_le_abs_sub pr (n * PS.lo); have : U * |n * PS.lo| ≤ U * 1.28e-15 := by gcongr
      nlinarith
    obtain ⟨e₁', m₁⟩ := rnd_bound b (x := pr + side * e) (X := 2.1e-15) (by
      have := abs_add_le pr (side * e); rw [hU] at e₁; linarith)
    set z₁ := b.rnd (pr + side * e)
    obtain ⟨e₂, m₂⟩ := rnd_bound b (x := q.lo + z₁) (X := 2.5e-15) (by
      have := abs_add_le q.lo z₁; nlinarith)
    set z₂ := b.rnd (q.lo + z₁)
    obtain ⟨e₃, m₃⟩ := rnd_bound b (x := v.lo + z₂) (X := 2.9e-15) (by
      have := abs_add_le v.lo z₂; nlinarith)
    set z₃ := b.rnd (v.lo + z₂)
    obtain ⟨e₄, m₄⟩ := rnd_bound b (x := side * c + z₃) (X := 8.6337e-7) (by
      have := abs_add_le (side * c) z₃; rw [sc] at this; nlinarith)
    set z₄ := b.rnd (side * c + z₃)
    obtain ⟨rO, rv, -⟩ := b.fastTwoSum_spec vO.hi (b.rnd_double _) (.inl (by nlinarith))
    refine ⟨rO, ?_⟩
    rw [rv]
    have eq : v.hi + z₄ - (n * (π / 128) + side * (dh + e + c)) = (z₄ - (side * c + z₃)) + (z₃ - (v.lo + z₂))
        + (z₂ - (q.lo + z₁)) + (z₁ - (pr + side * e)) + (pr - n * PS.lo) + (q.val - n * PS.hi)
        + n * (PS.val - π / 128) := by
      have : v.hi + v.lo = q.hi + side * dh := vv
      unfold DD.val at *; linear_combination this
    rw [eq]
    have t₀ := abs_add_le ((z₄ - (side * c + z₃)) + (z₃ - (v.lo + z₂)) + (z₂ - (q.lo + z₁)) + (z₁ - (pr + side * e))
      + (pr - n * PS.lo) + (q.val - n * PS.hi)) (n * (PS.val - π / 128))
    have t₁ := abs_add_le ((z₄ - (side * c + z₃)) + (z₃ - (v.lo + z₂)) + (z₂ - (q.lo + z₁)) + (z₁ - (pr + side * e))
      + (pr - n * PS.lo)) (q.val - n * PS.hi)
    have t₂ := abs_add_le ((z₄ - (side * c + z₃)) + (z₃ - (v.lo + z₂)) + (z₂ - (q.lo + z₁)) + (z₁ - (pr + side * e)))
      (pr - n * PS.lo)
    have t₃ := abs_add_le ((z₄ - (side * c + z₃)) + (z₃ - (v.lo + z₂)) + (z₂ - (q.lo + z₁))) (z₁ - (pr + side * e))
    have t₄ := abs_add_le ((z₄ - (side * c + z₃)) + (z₃ - (v.lo + z₂))) (z₂ - (q.lo + z₁))
    have t₅ := abs_add_le (z₄ - (side * c + z₃)) (z₃ - (v.lo + z₂))
    have t₆ : |n * (PS.val - π / 128)| ≤ 128 * 1e-33 := by
      rw [abs_mul, abs_of_nonneg k₀]; exact mul_le_mul k₁ P₄ (abs_nonneg _) (by norm_num)
    have t₇ : |pr - n * PS.lo| ≤ U * 1.28e-15 + η := pe.trans (by gcongr)
    have : U * 8.6337e-7 + U * 2.9e-15 + U * 2.5e-15 + U * 2.1e-15 + U * 1.28e-15 ≤ 0.9586e-22 := by
      rw [hU]; norm_num
    linarith

/-! ## The kernel -/

/-- d.hi, and the last sums with the sign. -/
noncomputable def arcDh (b : Build) (a w s c : DD ℝ) : ℝ := (b.twoSum (b.twoProd a.hi c.hi).hi (-(b.twoProd w.hi s.hi).hi)).hi
noncomputable def arcFinal (b : Build) (acos : Bool) (sign : ℝ) (j : ℕ) (dh e c : ℝ) : DD ℝ :=
  let side : ℝ := if acos then -sign else 1
  let n : ℝ := if acos then 64 - sign * j else j
  let q := b.twoProd n b.ddPiStep.hi
  let v := b.fastTwoSum q.hi (side * dh)
  let s := b.rnd (v.lo + b.rnd (q.lo + b.rnd (b.prod 96 n b.ddPiStep.lo + side * e)))
  let r := b.fastTwoSum v.hi (b.rnd (side * c + s))
  if acos then r else ⟨r.hi * sign, r.lo * sign⟩

/-- `lean::arc_value` in the names of the parts above. -/
theorem ddArcLean_eq (b : Build) (acos : Bool) (X : DD ℝ) : b.ddArcLean acos X =
    let sign : ℝ := if X.hi < 0 then -1 else 1
    let a : DD ℝ := ⟨X.hi * sign, X.lo * sign⟩
    let w := b.ddSqrt (arcSquare b a)
    let j := arcStep b a w
    let sj := b.sinTable j
    let cj := b.sinTable ((j + 64 : ℕ) : ℤ)
    arcFinal b acos sign j (arcDh b a w sj cj) (arcE b (arcDh b a w sj cj) (arcDl b a w sj cj))
      (arcC b (arcDh b a w sj cj)) := rfl

set_option maxHeartbeats 4000000 in
/-- **The lean kernel** of asin and acos within 5.35·10^-22 (`lean_asin::Abs`), for a reading's double-double with
|x.hi| < 1, or ±1 exactly. -/
theorem ddArcLean_err (b : Build) (acos : Bool) {X : DD ℝ} (o : X.Ok) (nX : X.Ones)
    (h₁ : |X.hi| < 1 ∨ (|X.hi| = 1 ∧ X.lo = 0)) :
    (b.ddArcLean acos X).Ok
      ∧ |(b.ddArcLean acos X).val - (if acos then arccos X.val else arcsin X.val)| ≤ 5.35e-22 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have UU : U * U = 1 / 2 ^ 106 := UU_val
  rw [ddArcLean_eq]
  dsimp only
  set sign : ℝ := if X.hi < 0 then -1 else 1 with hsign
  have s₁ : sign = 1 ∨ sign = -1 := by rw [hsign]; split_ifs <;> simp
  obtain ⟨sa, ss⟩ := side_cases s₁
  set a : DD ℝ := ⟨X.hi * sign, X.lo * sign⟩ with ha
  have aO : a.Ok := timesSign_ok s₁ o
  -- a = |x|
  have key : a.Ones ∧ a.hi = |X.hi| ∧ a.val = |X.val| ∧ arcsin X.val = sign * arcsin a.val := by
    rcases le_or_gt 0 X.hi with h | h
    · have e : sign = 1 := by rw [hsign, ite_eq_right (not_lt.2 h)]
      have v₀ := DD.val_nonneg o h
      have ea : a = X := by rw [ha, e]; simp
      rw [ea, e]
      exact ⟨nX, (abs_of_nonneg h).symm, (abs_of_nonneg v₀).symm, by ring⟩
    · have e : sign = -1 := by rw [hsign, ite_eq_left h]
      have v₀ : X.val ≤ 0 := by
        have := DD.val_nonneg o.neg (show 0 ≤ (Machine.ddNeg X).hi by simp [Machine.ddNeg]; linarith)
        simp [DD.val, Machine.ddNeg] at this; unfold DD.val; linarith
      have ea : a = Machine.ddNeg X := by rw [ha, e]; simp [Machine.ddNeg]
      have av : a.val = -X.val := by rw [ea]; simp [DD.val, Machine.ddNeg]; ring
      refine ⟨by rw [ea]; exact nX.neg, by rw [ha, e, abs_of_neg h]; ring, by rw [av, abs_of_nonpos v₀], ?_⟩
      rw [av, arcsin_neg, e]; ring
  obtain ⟨aN, ah, av, asx⟩ := key
  have ha₀ : 0 ≤ a.hi := by rw [ah]; exact abs_nonneg _
  have h₁' : a.hi < 1 ∨ (a.hi = 1 ∧ a.lo = 0) := by
    rcases h₁ with h | ⟨h, l⟩
    · left; rw [ah]; exact h
    · right; refine ⟨by rw [ah, h], ?_⟩
      change X.lo * sign = 0; rw [l, zero_mul]
  obtain ⟨A₀, A₁, -⟩ := arcAbs_facts aO aN ha₀ h₁'
  have ha₁ : a.hi ≤ 1 := by rcases h₁' with h | h <;> [linarith; linarith [h.1]]
  -- the root and the step
  obtain ⟨wO, w₀, we⟩ := arcRoot_err b aO aN ha₀ h₁'
  set w := b.ddSqrt (arcSquare b a)
  obtain ⟨j₁, jθ⟩ := arcStep_angle b aO ha₀ A₀ A₁ wO w₀ we
  set j := arcStep b a w
  set A := a.val
  set W := √(1 - A ^ 2) with hW
  have W₀ : 0 ≤ W := sqrt_nonneg _
  have W₁ : W ≤ 1 := sqrt_le_one.2 (by nlinarith)
  set θ := (j : ℝ) * (π / 128)
  set α := arcsin A
  -- the table
  obtain ⟨sN, -⟩ := sinTable_near b j
  obtain ⟨cN, -⟩ := sinTable_near b ((j + 64 : ℕ) : ℤ)
  set sj := b.sinTable j
  set cj := b.sinTable ((j + 64 : ℕ) : ℤ)
  have es : ((j : ℤ) : ℝ) * (π / 128) = θ := by push_cast; rfl
  have ec : (((j + 64 : ℕ) : ℤ) : ℝ) * (π / 128) = θ + π / 2 := by push_cast; ring
  rw [es] at sN; rw [ec, sin_add_pi_div_two] at cN
  have sv : |sj.val| ≤ 1.000001 := by
    have := sN.err; have := abs_sin_le_one θ; have := abs_sub_abs_le_abs_sub sj.val (sin θ); norm_num at *; linarith
  have cv : |cj.val| ≤ 1.000001 := by
    have := cN.err; have := abs_cos_le_one θ; have := abs_sub_abs_le_abs_sub cj.val (cos θ); norm_num at *; linarith
  have sh : |sj.hi| ≤ 1.0001 := (sN.ok.hi_le).trans (by rw [hU]; nlinarith)
  have ch : |cj.hi| ≤ 1.0001 := (cN.ok.hi_le).trans (by rw [hU]; nlinarith)
  have wv : |w.val| ≤ 1.0001 := by
    have := abs_sub_abs_le_abs_sub w.val W; rw [abs_of_nonneg W₀] at this; norm_num at we; linarith
  have wh : w.hi ≤ 1.001 := (le_abs_self _).trans (wO.hi_le.trans (by rw [hU]; nlinarith))
  -- D = a·cos θ − w·sin θ = sin(α − θ)
  set D := A * cos θ - W * sin θ with hD
  have Dsin : D = sin (α - θ) := by rw [hD, sin_sub, sin_arcsin (by linarith) A₁, cos_arcsin]
  have D₁ : |D| ≤ 0.017101 := by rw [Dsin]; exact (abs_sin_le_abs).trans jθ
  have TD : |(A * cj.val - w.val * sj.val) - D| ≤ 2.66e-23 := by
    have e : (A * cj.val - w.val * sj.val) - D = A * (cj.val - cos θ) - w.val * (sj.val - sin θ) - (w.val - W) * sin θ := by
      rw [hD]; ring
    rw [e]
    have k₁ : |A * (cj.val - cos θ)| ≤ 1 * (1.0001 / 2 ^ 105) := by
      rw [abs_mul, abs_of_nonneg A₀]; exact mul_le_mul A₁ cN.err (abs_nonneg _) (by norm_num)
    have k₂ : |w.val * (sj.val - sin θ)| ≤ 1.0001 * (1.0001 / 2 ^ 105) := by
      rw [abs_mul]; exact mul_le_mul wv sN.err (abs_nonneg _) (by norm_num)
    have k₃ : |(w.val - W) * sin θ| ≤ 1 / 2 ^ 75 * 1 := by
      rw [abs_mul]; exact mul_le_mul we (abs_sin_le_one θ) (abs_nonneg _) (by norm_num)
    have := abs_sub (A * (cj.val - cos θ) - w.val * (sj.val - sin θ)) ((w.val - W) * sin θ)
    have := abs_sub (A * (cj.val - cos θ)) (w.val * (sj.val - sin θ))
    have c₁ : (1 : ℝ) * (1.0001 / 2 ^ 105) ≤ 1e-31 := by norm_num
    have c₂ : (1.0001 : ℝ) * (1.0001 / 2 ^ 105) ≤ 1e-31 := by norm_num
    have c₃ : (1 : ℝ) / 2 ^ 75 * 1 ≤ 2.6470e-23 := by norm_num
    linarith
  have hT : |A * cj.val - w.val * sj.val| ≤ 0.0172 := by
    have := abs_sub_abs_le_abs_sub (A * cj.val - w.val * sj.val) D; linarith
  obtain ⟨dhd, -, dl₁, dh₁, dE⟩ := arcD_err b aO ha₀ ha₁ wO w₀ wh sN.ok cN.ok sh ch hT
  set dh := arcDh b a w sj cj with hdh
  set dl := arcDl b a w sj cj with hdl
  replace dhd : IsDouble dh := dhd
  replace dh₁ : |dh| ≤ 0.0173 := dh₁
  replace dE : |dh + dl - (A * cj.val - w.val * sj.val)| ≤ 23.1 * (U * U) := dE
  have dD : |dh + dl - D| ≤ 2.67e-23 := by
    have := abs_add_le (dh + dl - (A * cj.val - w.val * sj.val)) ((A * cj.val - w.val * sj.val) - D)
    have : 23.1 * (U * U) ≤ 3e-31 := by rw [UU]; norm_num
    have e : dh + dl - D = (dh + dl - (A * cj.val - w.val * sj.val)) + ((A * cj.val - w.val * sj.val) - D) := by ring
    rw [e]; linarith
  obtain ⟨tE, c₁, e₁⟩ := arcTail_err b dh₁ dl₁ (dD.trans (by norm_num))
  set ee := arcE b dh dl with hee
  set cc := arcC b dh with hcc
  have aD : arcsin D = α - θ := by
    rw [Dsin, arcsin_sin] <;> linarith [abs_le.1 jθ, pi_gt_three]
  have tail : |dh + ee + cc - (α - θ)| ≤ 4.39e-22 := by rw [← aD]; nlinarith [abs_nonneg (dh + dl - D)]
  have eed : IsDouble ee := b.rnd_double _
  -- where n = 0, the tail stays within d.hi
  have T := sinTable_edges b
  have edge0 : j = 0 → |b.rnd (cc + ee)| ≤ |dh| := fun hj => by
    have e1 : sj = ⟨0, 0⟩ := by show b.sinTable (j : ℤ) = _; rw [hj]; exact T.1
    have e2 : cj = ⟨1, 0⟩ := by show b.sinTable ((j + 64 : ℕ) : ℤ) = _; rw [hj]; exact T.2.1
    obtain ⟨E₁, E₂⟩ := arcD_edge0 b aO (w := w)
    have d1 : dh = a.hi := by rw [hdh, e1, e2]; exact E₁
    have d2 : dl = a.lo := by rw [hdl, e1, e2]; exact E₂
    rw [hcc, hee, d1, d2]
    exact arcTail_lead b aO.lo (by rw [← d1]; exact dh₁) aO.small
  have edge64 : j = 64 → |b.rnd (cc + ee)| ≤ |dh| := fun hj => by
    have e1 : sj = ⟨1, 0⟩ := by show b.sinTable (j : ℤ) = _; rw [hj]; exact T.2.1
    have e2 : cj = ⟨0, 0⟩ := by show b.sinTable ((j + 64 : ℕ) : ℤ) = _; rw [hj]; exact T.2.2
    obtain ⟨E₁, E₂⟩ := arcD_edge64 b wO (a := a)
    have d1 : dh = -w.hi := by rw [hdh, e1, e2]; exact E₁
    have d2 : dl = -w.lo := by rw [hdl, e1, e2]; exact E₂
    rw [hcc, hee, d1, d2]
    exact arcTail_lead b wO.lo.neg (by rw [← d1]; exact dh₁) (by rw [abs_neg, abs_neg]; exact wO.small)
  have jθ' : |α - θ| ≤ 0.017101 := jθ
  unfold arcFinal
  cases acos with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨rO, rE⟩ := arcSum_err b (k := j) (by omega) (n := (j : ℝ)) rfl (Or.inl rfl) dhd eed dh₁ e₁ c₁ edge0
    refine ⟨timesSign_ok s₁ rO, ?_⟩
    generalize hr : b.fastTwoSum (b.fastTwoSum (b.twoProd (j : ℝ) b.ddPiStep.hi).hi (1 * dh)).hi
      (b.rnd (1 * cc + b.rnd ((b.fastTwoSum (b.twoProd (j : ℝ) b.ddPiStep.hi).hi (1 * dh)).lo
        + b.rnd ((b.twoProd (j : ℝ) b.ddPiStep.hi).lo + b.rnd (b.prod 96 (j : ℝ) b.ddPiStep.lo + 1 * ee))))) = r at rE ⊢
    have e : (⟨r.hi * sign, r.lo * sign⟩ : DD ℝ).val = sign * r.val := by unfold DD.val; ring
    rw [e, asx, ← mul_sub, abs_mul, sa, one_mul]
    calc |r.val - α| = |(r.val - ((j : ℝ) * (π / 128) + 1 * (dh + ee + cc))) + (dh + ee + cc - (α - θ))| := by
          congr 1; ring
      _ ≤ 0.96e-22 + 4.39e-22 := (abs_add_le _ _).trans (add_le_add rE tail)
      _ ≤ _ := by norm_num
  | true =>
    simp only [ite_true]
    rw [arccos_eq_pi_div_two_sub_arcsin, asx]
    have hk : ∃ k : ℕ, k ≤ 128 ∧ (64 : ℝ) - sign * j = k ∧ (k = 0 → j = 64) := by
      rcases s₁ with hs | hs
      · exact ⟨64 - j, by omega, by rw [hs, Nat.cast_sub j₁]; push_cast; ring, fun h => by omega⟩
      · exact ⟨64 + j, by omega, by rw [hs]; push_cast; ring, fun h => by omega⟩
    obtain ⟨k, kb, kE, k0⟩ := hk
    have sd : -sign = 1 ∨ -sign = -1 := by rcases s₁ with h | h <;> rw [h] <;> simp
    obtain ⟨rO, rE⟩ := arcSum_err b (k := k) kb kE sd dhd eed dh₁ e₁ c₁ (fun h => edge64 (k0 h))
    refine ⟨rO, ?_⟩
    generalize hr : b.fastTwoSum (b.fastTwoSum (b.twoProd (64 - sign * j) b.ddPiStep.hi).hi (-sign * dh)).hi
      (b.rnd (-sign * cc + b.rnd ((b.fastTwoSum (b.twoProd (64 - sign * j) b.ddPiStep.hi).hi (-sign * dh)).lo
        + b.rnd ((b.twoProd (64 - sign * j) b.ddPiStep.hi).lo
          + b.rnd (b.prod 96 (64 - sign * j) b.ddPiStep.lo + -sign * ee))))) = r at rE ⊢
    calc |r.val - (π / 2 - sign * α)|
        = |(r.val - ((64 - sign * j) * (π / 128) + -sign * (dh + ee + cc))) - sign * (dh + ee + cc - (α - θ))| := by
          congr 1; ring
      _ ≤ |r.val - ((64 - sign * j) * (π / 128) + -sign * (dh + ee + cc))| + |sign * (dh + ee + cc - (α - θ))| :=
          abs_sub _ _
      _ ≤ 0.96e-22 + 4.39e-22 := by rw [abs_mul, sa, one_mul]; exact add_le_add rE tail
      _ ≤ _ := by norm_num

end Libq
