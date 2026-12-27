module

public import Libq.AsinDouble
public import Libq.AtanDDRes

/-!
# asin and acos on the double-double tier

`lean::arc_value` and `full::arc_value` (include/q/math/detail/dd.hpp). The lean kernel takes θ = jπ/128 near asin a,
a = |x|, from the table step of the smaller of a and w = √(1 − a²), and adds asin d, d = a·cos θ − w·sin θ, by a short
series, whose product joins the small terms in one fma; acos is π/2 − asin x. The full kernel is atan2 with the
cofactor √((1 − x)(1 + x)) as one argument.
-/

@[expose] public section

namespace Libq
open Real

/-- `AsinStep` (dd.hpp's `asin_steps`): for m = k/128, k ≤ 91, the j whose table sine is nearest. -/
def asinStep : List ℕ := [0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9,
  10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19,
  20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24, 24, 24, 25, 25, 26, 26, 26, 27, 27, 28, 28, 28, 29, 29, 30, 30, 30,
  31, 31, 32, 32]

/-- `lean_asin_c`: the series of (asin d − d)/d³ in d², 1/6 + 3t/40 + 5t²/112 + 35t³/1152 + 63t⁴/2816. -/
def leanAsinNum : ℕ → ℚ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 35 | _ => 63
def leanAsinDen : ℕ → ℚ
  | 0 => 6 | 1 => 40 | 2 => 112 | 3 => 1152 | _ => 2816

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def leanAsinCoef (k : ℕ) : α := b.rnd ((leanAsinNum k : α) / (leanAsinDen k : α))

/-- `consts::PiStep`: π/128. -/
def ddPiStep : DD α := b.ddScale (b.ofFixed (piQ 136) 136) (-7)

/-- `lean::arc_value`: asin x, or acos x (`acos`). -/
def ddArcLean [FloorSemiring α] (acos : Bool) (x : DD α) : DD α :=
  let sign : α := if x.hi < 0 then -1 else 1
  let a : DD α := ⟨x.hi * sign, x.lo * sign⟩
  let p := b.twoProd a.hi a.hi
  let h := b.fastTwoSum 1 (-p.hi)
  let w := b.ddSqrt (b.twoSum h.hi (b.rnd (h.lo - b.rnd (p.lo + b.prod 94 (2 * a.hi) a.lo))))
  let high := w.hi < a.hi
  let k := asinStep.getD ⌊b.rnd ((if high then w.hi else a.hi) * 128 + 1 / 2)⌋₊ 0
  let j := if high then 64 - k else k
  let sj := b.sinTable j
  let cj := b.sinTable (j + 64)
  let p1 := b.twoProd a.hi cj.hi
  let p2 := b.twoProd w.hi sj.hi
  let d := b.twoSum p1.hi (-p2.hi)
  let dl := b.rnd (b.rnd (d.lo + b.rnd (p1.lo - p2.lo))
    + b.rnd (b.rnd (a.hi * cj.lo + b.rnd (a.lo * cj.hi)) - b.rnd (w.hi * sj.lo + b.rnd (w.lo * sj.hi))))
  let t := b.rnd (d.hi * d.hi)
  let e := b.rnd (dl * (1 / 2 * t) + dl)
  let side : α := if acos then -sign else 1
  let n : α := if acos then 64 - sign * j else j
  let q := b.twoProd n b.ddPiStep.hi
  let v := b.fastTwoSum q.hi (side * d.hi)
  let s := b.rnd (v.lo + b.rnd (q.lo + b.rnd (b.prod 96 n b.ddPiStep.lo + side * e)))
  let r := b.fastTwoSum v.hi (b.rnd (side * (b.rnd (d.hi * t) * b.horner b.leanAsinCoef t 5 0) + s))
  if acos then r else ⟨r.hi * sign, r.lo * sign⟩

/-- `asin_cofactor`: √((1 − x)(1 + x)). -/
def asinCofactor (x : DD α) : DD α := b.ddSqrt (b.ddMul (b.ddAddOne (ddNeg x) 1) (b.ddAddOne x 1))

/-- `full::arc_value`: atan2 of x and the cofactor. -/
def ddArcFull (acos : Bool) (x : DD α) : DD α :=
  let w := b.asinCofactor x
  if acos then b.ddAtan2 true w x else b.ddAtan2 true x w

/-- `Set::arc_value` of either set. -/
def ddArc [FloorSemiring α] (full acos : Bool) (x : DD α) : DD α := if full then b.ddArcFull acos x else b.ddArcLean acos x

end Machine

/-! ## The table's step -/

/-- sin(jπ/128) from its Taylor sum at j·(355/113)/128: within 4.7·10^-7, all the step's check needs. -/
def sinApprox (j : ℕ) : ℚ := sinSum 8 ((j : ℚ) * (355 / 113) / 128)

theorem sinApprox_near {j : ℕ} (hj : j ≤ 64) : |(sinApprox j : ℝ) - sin (j * (π / 128))| ≤ 4.7e-7 := by
  have π₁ := pi_gt_d6; have π₂ := pi_lt_d6
  have j₁ : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have j₀ : (0 : ℝ) ≤ j := by positivity
  set x : ℚ := (j : ℚ) * (355 / 113) / 128 with hx
  have xv : (x : ℝ) = j * (355 / 113) / 128 := by rw [hx]; push_cast; ring
  have x₁ : |(x : ℝ)| ≤ 1.6 := by
    rw [xv, abs_of_nonneg (by positivity)]; nlinarith
  have s₁ := sin_sub_sinSum 7 (x : ℝ)
  have s₂ : |(x : ℝ)| ^ (2 * 7 + 3) / ((2 * 7 + 3).factorial : ℝ) ≤ 1e-9 := by
    calc _ ≤ (1.6 : ℝ) ^ (2 * 7 + 3) / ((2 * 7 + 3).factorial : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have s₃ : |sin (x : ℝ) - sin (j * (π / 128))| ≤ 4.65e-7 := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [xv, show (j : ℝ) * (355 / 113) / 128 - j * (π / 128) = j / 128 * (355 / 113 - π) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ j / 128)]
    have : |(355 / 113 : ℝ) - π| ≤ 9.3e-7 := by rw [abs_le]; constructor <;> linarith
    calc j / 128 * |(355 / 113 : ℝ) - π| ≤ 64 / 128 * 9.3e-7 := by gcongr
      _ ≤ _ := by norm_num
  unfold sinApprox
  rw [sinSum_cast, ← hx]
  rw [abs_sub_comm] at s₁
  calc _ = |(sinSum 8 (x : ℝ) - sin x) + (sin (x : ℝ) - sin (j * (π / 128)))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The step's reach, and what an index k leaves for m: [(k − ½)/128, (k + ½)/128] with the rounding, up to √½. -/
def stepDelta : ℚ := 171 / 10000
def sinErr : ℚ := 47 / 100000000
def stepLow (k : ℕ) : ℚ := ((k : ℚ) - 1 / 2) / 128 - 1 / 2 ^ 50
def stepHigh (k : ℕ) : ℚ := min (((k : ℚ) + 1 / 2) / 128 + 1 / 2 ^ 50) (70711 / 100000)

/-- sin(θ ± δ) for θ = jπ/128 against the ends, by the table's sines and Taylor's bounds of δ. -/
def stepOk (k : ℕ) : Bool :=
  let j := asinStep.getD k 0
  let S := sinApprox j
  let C := sinApprox (64 - j)
  let δ := stepDelta
  j ≤ 32 && 0 ≤ C - sinErr && stepHigh k ≤ min ((S - sinErr) * (1 - δ ^ 2 / 2)) (S - sinErr) + (C - sinErr) * (δ - δ ^ 3 / 6)
    && (S + sinErr) * (1 - δ ^ 2 / 2 + 5 * δ ^ 4 / 96) - (C - sinErr) * (δ - δ ^ 3 / 6) ≤ stepLow k

set_option maxHeartbeats 4000000 in
theorem stepOk_all : ∀ k < 92, stepOk k = true := by decide +kernel

/-- An angle θ = jπ/128 is within δ of asin m where rational bounds of sin(θ − δ) and sin(θ + δ) enclose m. -/
theorem angle_of_ends {j : ℕ} (j₁ : j ≤ 32) {m δ : ℝ} (δ₀ : 0 < δ) (δ₁ : δ ≤ 1 / 50) (m₀ : -1 ≤ m) (m₁ : m ≤ 1)
    (up : m ≤ min (((sinApprox j : ℝ) - 4.7e-7) * (1 - δ ^ 2 / 2)) ((sinApprox j : ℝ) - 4.7e-7)
      + ((sinApprox (64 - j) : ℝ) - 4.7e-7) * (δ - δ ^ 3 / 6))
    (dn : ((sinApprox j : ℝ) + 4.7e-7) * (1 - δ ^ 2 / 2 + 5 * δ ^ 4 / 96)
      - ((sinApprox (64 - j) : ℝ) - 4.7e-7) * (δ - δ ^ 3 / 6) ≤ m) : |arcsin m - j * (π / 128)| ≤ δ := by
  have π₀ := pi_pos; have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  have j₁' : (j : ℝ) ≤ 32 := by exact_mod_cast j₁
  set θ := (j : ℝ) * (π / 128)
  have θ₀ : 0 ≤ θ := by positivity
  have θ₁ : θ ≤ π / 4 := by
    have : θ ≤ 32 * (π / 128) := mul_le_mul_of_nonneg_right j₁' (by positivity)
    linarith
  have sS : |(sinApprox j : ℝ) - sin θ| ≤ 4.7e-7 := sinApprox_near (show j ≤ 64 by omega)
  have sC := sinApprox_near (show 64 - j ≤ 64 by omega)
  have cθ : cos θ = sin (((64 - j : ℕ) : ℝ) * (π / 128)) := by
    rw [Nat.cast_sub (by omega), ← sin_pi_div_two_sub]; congr 1; push_cast; ring
  rw [← cθ] at sC
  set S : ℝ := (sinApprox j : ℝ)
  set C : ℝ := (sinApprox (64 - j) : ℝ)
  have d2 : δ ^ 2 ≤ 1 / 2500 := by nlinarith
  have cδ := one_sub_sq_div_two_le_cos (x := δ)
  have cδ' : cos δ ≤ 1 - δ ^ 2 / 2 + 5 * δ ^ 4 / 96 := by
    have := (abs_le.1 (cos_bound (x := δ) (by rw [abs_of_pos δ₀]; linarith))).2
    rw [abs_of_pos δ₀] at this; linarith
  have sδ := (sin_gt_sub_cube (x := δ) δ₀).le
  have d3 : 0 ≤ δ - δ ^ 3 / 6 := by nlinarith
  have sθ₀ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi θ₀ (by linarith)
  have cθ₀ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  obtain ⟨a₁, a₂⟩ := abs_le.1 sS
  obtain ⟨b₁, b₂⟩ := abs_le.1 sC
  have cδ₀ : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  -- sin(θ + δ) ≥ m and sin(θ − δ) ≤ m
  have s₁ : m ≤ sin (θ + δ) := by
    rw [sin_add]
    have t₁ : min ((S - 4.7e-7) * (1 - δ ^ 2 / 2)) (S - 4.7e-7) ≤ sin θ * cos δ := by
      rcases le_total 0 (S - 4.7e-7) with h | h
      · refine (min_le_left _ _).trans ?_
        exact mul_le_mul (by linarith) cδ (by linarith) sθ₀
      · refine (min_le_right _ _).trans ?_
        exact h.trans (mul_nonneg sθ₀ cδ₀)
    have t₂ : (C - 4.7e-7) * (δ - δ ^ 3 / 6) ≤ cos θ * sin δ := mul_le_mul (by linarith) sδ d3 cθ₀
    exact up.trans (add_le_add t₁ t₂)
  have s₂ : sin (θ - δ) ≤ m := by
    rw [sin_sub]
    have t₁ : sin θ * cos δ ≤ (S + 4.7e-7) * (1 - δ ^ 2 / 2 + 5 * δ ^ 4 / 96) :=
      mul_le_mul (by linarith) cδ' cδ₀ (by linarith)
    have t₂ : (C - 4.7e-7) * (δ - δ ^ 3 / 6) ≤ cos θ * sin δ := mul_le_mul (by linarith) sδ d3 cθ₀
    exact (sub_le_sub t₁ t₂).trans dn
  rw [abs_le]
  constructor
  · have := (le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨m₀, m₁⟩).2 s₂
    linarith
  · have := (arcsin_le_iff_le_sin ⟨m₀, m₁⟩ ⟨by linarith, by linarith⟩).2 s₁
    linarith

/-- **The table's step**: for m between an index's ends, asin m is within 0.0171 of jπ/128. -/
theorem step_angle {k : ℕ} (hk : k < 92) {m : ℝ} (h₁ : (stepLow k : ℝ) ≤ m) (h₂ : m ≤ stepHigh k) :
    |arcsin m - asinStep.getD k 0 * (π / 128)| ≤ 0.0171 ∧ asinStep.getD k 0 ≤ 32 := by
  have c := stepOk_all k hk
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨j₁, -⟩, up⟩, dn⟩ := c
  set j := asinStep.getD k 0
  have hi₁ : ((stepHigh k : ℚ) : ℝ) ≤ 70711 / 100000 := by
    have : stepHigh k ≤ 70711 / 100000 := min_le_right _ _
    have := (Rat.cast_le (K := ℝ)).2 this; norm_num at this ⊢; linarith
  have lo₁ : (-1 : ℝ) ≤ ((stepLow k : ℚ) : ℝ) := by
    have : -1 ≤ stepLow k := by unfold stepLow; have : (0 : ℚ) ≤ k := by positivity
                                linarith
    have := (Rat.cast_le (K := ℝ)).2 this; norm_num at this ⊢; linarith
  refine ⟨angle_of_ends j₁ (by norm_num) (by norm_num) (by linarith) (by linarith) (h₂.trans ?_) (le_trans ?_ h₁), j₁⟩
  · have := (Rat.cast_le (K := ℝ)).2 up
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_min, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat] at this
    convert this using 3 <;> norm_num [stepDelta, sinErr]
  · have := (Rat.cast_le (K := ℝ)).2 dn
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at this
    convert this using 3 <;> norm_num [stepDelta, sinErr]

end Libq
