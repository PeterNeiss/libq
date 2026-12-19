module

public import Libq.AsinFit
public import Libq.AsinCore
public import Libq.AtanDouble
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# asin and acos on the double tier

`asin_k` (include/q/math/detail/fp.hpp): up to |x| = 1/2 the fit, x·q(x²); past it asin |x| = π/2 − 2·asin √u with
u = (1 − |x|)/2 exact and q taken at u itself, which is s² for s = √u. acos is π/2 − asin x up to 1/2, 2·asin √u above,
π − 2·asin √u below. The bound is relative; an inexact reading adds the slope 1/√(1 − x²), which the code takes at the
double that it reads.
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `asin_k::q`: the fit by Horner's rule. -/
def asinPoly (N : ℕ) (z : α) : α := b.horner (fun k => (((asinFit N).at k : ℚ) : α)) z N 0
/-- `asin_k::w`: asin √u for u = (1 − a)/2, as √u·q(u). -/
def asinHalf (N : ℕ) (a : α) : α :=
  let u := b.rnd (b.rnd (1 - a) * (1 / 2))
  b.rnd (b.root u * b.asinPoly N u)
/-- asin a for 0 ≤ a ≤ 1: a·q(a²), or π/2 − 2w as one fma. -/
def asinAbs (N : ℕ) (a : α) : α :=
  if a ≤ 1 / 2 then b.rnd (a * b.asinPoly N (b.rnd (a * a))) else b.rnd (-2 * b.asinHalf N a + (piHalfHi : α))
/-- `asin_k::asin`. -/
def asinValue (N : ℕ) (x : α) : α := Machine.signed x (b.asinAbs N |x|)
/-- `asin_k::acos`: π/2 − asin x (its product may fuse into the difference), 2w, or π − 2w as one fma. -/
def acosValue (N : ℕ) (x : α) : α :=
  if |x| ≤ 1 / 2 then b.rnd ((piHalfHi : α) - Machine.signed x (b.prod 91 |x| (b.asinPoly N (b.rnd (|x| * |x|)))))
  else if 0 < x then b.rnd (2 * b.asinHalf N |x|) else b.rnd (-2 * b.asinHalf N |x| + (piDouble : α))
/-- `Rel·v + tiny`, its product at place `n`. -/
def relBound (n : ℕ) (Rel v : α) : α := b.rnd (b.prod n Rel v + 1 / 2 ^ 500)
/-- The slope 1/√((1 − x)(1 + x)). -/
def asinSlope (x : α) : α := b.rnd (1 / b.root (b.rnd (b.rnd (1 - x) * b.rnd (1 + x))))

end Machine

/-! ## The constants -/

/-- `asin_k`'s constants before `up`: Horner's error at the rounded square (`LoRel`) and at the exact argument (`W`),
and the polynomial's magnitude. -/
def asinHornerErr (N : ℕ) : ℚ := (hornerBound (asinFit N).at (fun _ => 0) (1 / 4) (10001 / 10000 * u) N 0).2
def asinHornerErr0 (N : ℕ) : ℚ := (hornerBound (asinFit N).at (fun _ => 0) (1 / 4) 0 N 0).2
def asinHornerMag (N : ℕ) : ℚ := (hornerBound (asinFit N).at (fun _ => 0) (1 / 4) 0 N 0).1
def asinLoRel (N : ℕ) : ℚ := asinHornerErr N + dyadic (asinFit N).err + u
def asinW (N : ℕ) : ℚ := asinHornerErr0 N + dyadic (asinFit N).err + 2 * u
def asinHiRel (N : ℕ) : ℚ := 2 * asinW N + u + 111 / 100 * (u / 2) / (5235 / 10000)
def asinAcosRel (N : ℕ) : ℚ :=
  max (asinLoRel N / 2 + u + 111 / 100 * (u / 2) / (10471 / 10000)) (max (asinW N) (asinW N / 2 + u + 111 / 100 * u / (20943 / 10000)))

/-! ## How arcsin moves -/

/-- **arcsin's chord past a point**: from 0 ≤ X < 1 up to x ≤ 1 it rises at most twice the slope at X times the step,
as sin lies above its chord from asin X to π/2, and L/2 ≤ tan(L/2) = (1 − X)/cos(asin X) for L = π/2 − asin X. -/
theorem arcsin_chord {X x : ℝ} (X₀ : 0 ≤ X) (X₁ : X < 1) (hx : X ≤ x) (x₁ : x ≤ 1) :
    arcsin x - arcsin X ≤ 2 * (x - X) / √((1 - X) * (1 + X)) := by
  have π₀ := pi_pos
  set α := arcsin X with hαdef
  set β := arcsin x with hβdef
  have hα : sin α = X := sin_arcsin (by linarith) X₁.le
  have hβ : sin β = x := sin_arcsin (by linarith) x₁
  have α₀ : 0 ≤ α := arcsin_nonneg.2 X₀
  have α₁ : α < π / 2 := arcsin_lt_pi_div_two.2 X₁
  have αβ : α ≤ β := arcsin_le_arcsin hx
  have β₁ : β ≤ π / 2 := arcsin_le_pi_div_two x
  have cα : cos α = √((1 - X) * (1 + X)) := by rw [hαdef, cos_arcsin]; congr 1; ring
  have c₀ : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, α₁⟩
  set L := π / 2 - α with hL
  have L₀ : 0 < L := by linarith
  -- the chord of sin from α to π/2 lies under it
  have ch : (β - α) / L * (1 - X) ≤ x - X := by
    have cc := strictConcaveOn_sin_Icc.concaveOn
    have h := cc.2 (show α ∈ Set.Icc 0 π from ⟨α₀, by linarith⟩) (show π / 2 ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩)
      (show 0 ≤ (π / 2 - β) / L from div_nonneg (by linarith) L₀.le) (show 0 ≤ (β - α) / L from div_nonneg (by linarith) L₀.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    have e : (π / 2 - β) / L * α + (β - α) / L * (π / 2) = β := by field_simp; ring
    rw [e, hβ, hα, sin_pi_div_two] at h
    have e' : (π / 2 - β) / L * X + (β - α) / L * 1 - X = (β - α) / L * (1 - X) := by field_simp; ring
    linarith
  -- (1 − X)/L ≥ cos α / 2
  have half : cos α / 2 * L ≤ 1 - X := by
    set H := L / 2 with hH
    have H₀ : 0 < H := by positivity
    have H₁ : H < π / 2 := by linarith
    have t := lt_tan H₀ H₁
    have cH : 0 < cos H := cos_pos_of_mem_Ioo ⟨by linarith, H₁⟩
    have sH : 0 < sin H := sin_pos_of_pos_of_lt_pi H₀ (by linarith)
    rw [tan_eq_sin_div_cos, lt_div_iff₀ cH] at t
    have eα : α = π / 2 - 2 * H := by rw [hH, hL]; ring
    have sα : sin α = cos (2 * H) := by rw [eα, sin_pi_div_two_sub]
    have cα' : cos α = sin (2 * H) := by rw [eα, cos_pi_div_two_sub]
    rw [← hα, sα, cα', sin_two_mul, cos_two_mul, cos_sq', show L = 2 * H by rw [hH]; ring]
    nlinarith
  have X₁' : 0 < 1 - X := by linarith
  rw [← cα, le_div_iff₀ c₀]
  have h₁ : (β - α) * (1 - X) ≤ (x - X) * L := by
    have := ch; rw [div_mul_eq_mul_div, div_le_iff₀ L₀] at this; linarith
  have h₂ : (β - α) * (cos α / 2 * L) ≤ (β - α) * (1 - X) := mul_le_mul_of_nonneg_left half (by linarith)
  nlinarith

/-- Below the point, the slope at the point bounds the move (mean value theorem). -/
theorem arcsin_sub_le_of_le {X x : ℝ} (x₀ : 0 ≤ x) (hx : x ≤ X) (X₁ : X < 1) :
    arcsin X - arcsin x ≤ (X - x) / √((1 - X) * (1 + X)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  obtain ⟨c, ⟨c₁, c₂⟩, hc⟩ := exists_hasDerivAt_eq_slope arcsin (fun y => 1 / √(1 - y ^ 2)) hx
    continuous_arcsin.continuousOn fun y hy => hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])
  have r₀ : 0 < (1 - X) * (1 + X) := by nlinarith
  have hc' : arcsin X - arcsin x = (X - x) * (1 / √(1 - c ^ 2)) := by
    rw [hc]; field_simp [show (X - x) ≠ 0 by linarith]
  have s : 1 / √(1 - c ^ 2) ≤ 1 / √((1 - X) * (1 + X)) :=
    one_div_le_one_div_of_le (sqrt_pos.2 r₀) (sqrt_le_sqrt (by nlinarith))
  rw [hc']
  calc (X - x) * (1 / √(1 - c ^ 2)) ≤ (X - x) * (1 / √((1 - X) * (1 + X))) := mul_le_mul_of_nonneg_left s (by linarith)
    _ = _ := by ring

/-- **arcsin moves by at most twice the slope at X** for a step of at most |X|/2, with |X| < 1 and |x| ≤ 1. -/
theorem arcsin_move {X x : ℝ} (X₁ : |X| < 1) (x₁ : |x| ≤ 1) (hd : |x - X| ≤ |X| / 2) :
    |arcsin x - arcsin X| ≤ 2 * |x - X| / √((1 - X) * (1 + X)) := by
  suffices h : ∀ X x : ℝ, 0 ≤ X → X < 1 → |x| ≤ 1 → |x - X| ≤ X / 2 →
      |arcsin x - arcsin X| ≤ 2 * |x - X| / √((1 - X) * (1 + X)) by
    rcases le_total 0 X with h₀ | h₀
    · rw [abs_of_nonneg h₀] at X₁ hd; exact h X x h₀ X₁ x₁ hd
    · rw [abs_of_nonpos h₀] at X₁ hd
      have e₁ : |-x - -X| = |x - X| := by rw [show -x - -X = -(x - X) by ring, abs_neg]
      have k := h (-X) (-x) (by linarith) X₁ (by rwa [abs_neg]) (by rw [e₁]; exact hd)
      rw [arcsin_neg, arcsin_neg, e₁, show -arcsin x - -arcsin X = -(arcsin x - arcsin X) by ring, abs_neg,
        show (1 - -X) * (1 + -X) = (1 - X) * (1 + X) by ring] at k
      exact k
  intro X x X₀ X₁ x₁ hd
  obtain ⟨d₁, d₂⟩ := abs_le.1 hd
  have r₀ : 0 < √((1 - X) * (1 + X)) := sqrt_pos.2 (by nlinarith)
  rcases le_total X x with h | h
  · rw [abs_of_nonneg (show 0 ≤ x - X by linarith), abs_of_nonneg (sub_nonneg.2 (arcsin_le_arcsin h))]
    exact arcsin_chord X₀ X₁ h (abs_le.1 x₁).2
  · rw [abs_of_nonpos (show x - X ≤ 0 by linarith), abs_of_nonpos (sub_nonpos.2 (arcsin_le_arcsin h))]
    have := arcsin_sub_le_of_le (by linarith) h X₁
    rw [neg_sub, neg_sub]
    calc _ ≤ (X - x) / √((1 - X) * (1 + X)) := this
      _ ≤ _ := by gcongr; linarith

theorem asinConst_facts {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) :
    0 ≤ asinHornerErr N ∧ asinHornerErr N ≤ 2 * u ∧ 0 ≤ asinHornerErr0 N ∧ asinHornerErr0 N ≤ 2 * u
      ∧ asinHornerMag N ≤ 1048 / 1000 ∧ asinLoRel N ≤ 1 / 30000 ∧ asinHiRel N ≤ 1 / 10000 ∧ asinAcosRel N ≤ 1 / 30000
      ∧ nonnegQ (addP (asinFit N).poly [-1 / 2]) 4 0 1 2 = true := by
  interval_cases N <;> decide +kernel

theorem hornerBound_fst (a e : ℕ → ℚ) (Z D : ℚ) (n j : ℕ) : (hornerBound a e Z D n j).1 = (hornerBound a e Z 0 n j).1 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [hornerBound, ih]

/-! ## The kernel -/

/-- The fit by Horner's rule at z' within D/4 of z ≤ 1/4. -/
theorem asinPoly_err (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {z z' : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 1 / 4) {D : ℚ}
    (D₀ : 0 ≤ D) (hz : |z' - z| ≤ D * (1 / 4)) :
    |evalP (asinFit N).poly z| ≤ (asinHornerMag N : ℝ)
      ∧ |b.asinPoly N z' - evalP (asinFit N).poly z| ≤ ((hornerBound (asinFit N).at (fun _ => 0) (1 / 4) D N 0).2 : ℝ) := by
  have zz : |z| ≤ ((1 / 4 : ℚ) : ℝ) := by rw [abs_of_nonneg z₀]; push_cast; exact z₁
  have zz' : |z' - z| ≤ (D : ℝ) * ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hz
  obtain ⟨m, e⟩ := horner_err b (c := fun k => (((asinFit N).at k : ℚ) : ℝ)) (a := (asinFit N).at) (e := fun _ => 0)
    (by norm_num) D₀ (fun _ => le_rfl) zz zz' N 0 (fun i _ => by simp)
  have eP := polyFrom_getD (asinFit N).poly z 0
  rw [(asinFit_facts h₁ h₂).2.2.2.2, Nat.sub_zero, List.drop_zero] at eP
  change polyFrom (fun k => (((asinFit N).at k : ℚ) : ℝ)) z N 0 = _ at eP
  rw [eP] at m e
  refine ⟨?_, e⟩
  rw [asinHornerMag, ← hornerBound_fst _ _ _ D]; exact m

/-- The fit is past 1/2 on [0, 1/4], and so is Horner's value. -/
theorem asinPoly_pos (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {z z' : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 1 / 4) {D : ℚ}
    (D₀ : 0 ≤ D) (hz : |z' - z| ≤ D * (1 / 4)) (hD : (hornerBound (asinFit N).at (fun _ => 0) (1 / 4) D N 0).2 ≤ 1 / 4) :
    1 / 4 ≤ b.asinPoly N z' := by
  have c := (asinConst_facts h₁ h₂).2.2.2.2.2.2.2.2
  obtain ⟨q₁, q₂⟩ := quarter z₀ z₁
  have n := nonnegQ_sound c q₁ q₂
  simp only [evalP_addP, evalP] at n
  push_cast at n
  have e := (asinPoly_err b h₁ h₂ z₀ z₁ D₀ hz).2
  have hD' : ((hornerBound (asinFit N).at (fun _ => 0) (1 / 4) D N 0).2 : ℝ) ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hD
    rwa [show ((1 / 4 : ℚ) : ℝ) = 1 / 4 by norm_num] at this
  have := (abs_le.1 e).1
  linarith

/-- **asin on |x| ≤ 1/2**: a·q(a²), the square rounded; and the product as the code takes it, within its rounding. -/
theorem asinLo_err (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {a : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ 1 / 2) {p : ℝ}
    (hp : |p - a * b.asinPoly N (b.rnd (a * a))| ≤ U * |a * b.asinPoly N (b.rnd (a * a))| + η) :
    0 ≤ a * b.asinPoly N (b.rnd (a * a)) ∧ |p - arcsin a| ≤ 1.15 * (asinLoRel N : ℝ) * arcsin a + η := by
  have hU := U_val; have hη := η_pos; have hη' := Build.η_le_U
  obtain ⟨f₁, f₂, -, -, f₅, -, -, -⟩ := asinConst_facts h₁ h₂
  have f₁' : (0 : ℝ) ≤ (asinHornerErr N : ℝ) := by exact_mod_cast f₁
  have f₂' : (asinHornerErr N : ℝ) ≤ 2 * U := by rw [← u_cast]; exact_mod_cast f₂
  have f₅' : (asinHornerMag N : ℝ) ≤ 1.048 := by
    have : ((asinHornerMag N : ℚ) : ℝ) ≤ ((1048 / 1000 : ℚ) : ℝ) := by exact_mod_cast f₅
    push_cast at this; linarith
  have E₁ : ((dyadic (asinFit N).err : ℚ) : ℝ) ≤ 1 / 10000 := by
    have : ((dyadic (asinFit N).err : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast (asinFit_facts h₁ h₂).2.2.1
    push_cast at this; linarith
  have aa : a * a ≤ 1 / 4 := by nlinarith
  have sqe : |b.rnd (a * a) - a * a| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * (1 / 4) := by
    have r := b.rnd_err (a * a)
    rw [abs_of_nonneg (by positivity : 0 ≤ a * a)] at r
    have : U * (a * a) ≤ U * (1 / 4) := by gcongr
    push_cast; rw [u_cast]; rw [hU] at *; linarith
  have sqe' : |b.rnd (a * a) - a * a| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * (1 / 4) := sqe
  obtain ⟨m, e⟩ := asinPoly_err b h₁ h₂ (z := a * a) (z' := b.rnd (a * a)) (D := 10001 / 10000 * u) (by positivity) aa
    (by norm_num [u]) (by exact_mod_cast sqe)
  have pos := asinPoly_pos b h₁ h₂ (z := a * a) (z' := b.rnd (a * a)) (D := 10001 / 10000 * u) (by positivity) aa
    (by norm_num [u]) (by exact_mod_cast sqe') (by
      change asinHornerErr N ≤ 1 / 4; exact f₂.trans (by norm_num [u]))
  change |b.asinPoly N (b.rnd (a * a)) - evalP (asinFit N).poly (a * a)| ≤ (asinHornerErr N : ℝ) at e
  have f := asinFit_err h₁ h₂ (x := a) (by rw [abs_of_nonneg a₀]; exact a₁)
  rw [pow_two, abs_of_nonneg (arcsin_nonneg.2 a₀)] at f
  set h := b.asinPoly N (b.rnd (a * a))
  set Q := evalP (asinFit N).poly (a * a)
  set A := arcsin a
  set E := ((dyadic (asinFit N).err : ℚ) : ℝ)
  have aA := le_arcsin_self a₀ (by linarith)
  have hQ : |h| ≤ 1.0481 := by
    have : |h| ≤ |Q| + |h - Q| := by
      calc |h| = |Q + (h - Q)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at f₂'; linarith
  have ah : |a * h| ≤ 1.0481 * A := by rw [abs_mul, abs_of_nonneg a₀]; nlinarith [abs_nonneg h]
  have aE : |a * h - a * Q| ≤ (asinHornerErr N : ℝ) * A := by
    rw [← mul_sub, abs_mul, abs_of_nonneg a₀]
    calc a * |h - Q| ≤ a * (asinHornerErr N : ℝ) := mul_le_mul_of_nonneg_left e a₀
      _ ≤ A * (asinHornerErr N : ℝ) := by gcongr
      _ = _ := by ring
  have hp' : |p - a * h| ≤ U * (1.0481 * A) + η := hp.trans (by gcongr)
  have er : |p - A| ≤ (1.0481 * U + asinHornerErr N + 1.15 * E) * A + η := by
    calc |p - A| = |(p - a * h) + (a * h - a * Q) + (a * Q - A)| := by congr 1; ring
      _ ≤ |p - a * h| + |a * h - a * Q| + |a * Q - A| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by nlinarith
  have hL : ((asinLoRel N : ℚ) : ℝ) = asinHornerErr N + E + U := by rw [asinLoRel]; push_cast; rw [u_cast]
  refine ⟨mul_nonneg a₀ (by linarith), er.trans ?_⟩
  rw [hL]
  have k : 1.0481 * U + asinHornerErr N + 1.15 * E ≤ 1.15 * (asinHornerErr N + E + U) := by linarith [U_pos]
  have := mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ A)
  linarith

/-- For a double a in [1/2, 1], 1 − a and its half are doubles, multiples of 2^-54. -/
theorem half_exact (b : Build) {a : ℝ} (ha : IsDouble a) (a₀ : 1 / 2 ≤ a) (a₁ : a ≤ 1) :
    b.rnd (b.rnd (1 - a) * (1 / 2)) = (1 - a) / 2 := by
  obtain ⟨n, hn⟩ := ha.multiple_of (t := -53) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  have z : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
  have z' : (2 : ℝ) ^ (-54 : ℤ) = 1 / 18014398509481984 := by norm_num
  rw [z] at hn
  have n₁ : (n : ℝ) ≤ 9007199254740992 := by rw [hn] at a₁; linarith
  have n₀ : (4503599627370496 : ℝ) ≤ n := by rw [hn] at a₀; linarith
  have n₁' : n ≤ 9007199254740992 := by exact_mod_cast n₁
  have n₀' : 4503599627370496 ≤ n := by exact_mod_cast n₀
  have m : |(9007199254740992 - n : ℤ)| ≤ 2 ^ 53 := by rw [abs_le]; constructor <;> omega
  have d₁ : IsDouble (1 - a) := by
    have : 1 - a = ((9007199254740992 - n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by rw [hn, z]; push_cast; ring
    rw [this]; exact isDouble_of_le m (by norm_num)
  have d₂ : IsDouble ((1 - a) * (1 / 2)) := by
    have : (1 - a) * (1 / 2) = ((9007199254740992 - n : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by rw [hn, z']; push_cast; ring
    rw [this]; exact isDouble_of_le m (by norm_num)
  rw [b.rnd_eq d₁, b.rnd_eq d₂]; ring

theorem arcsin_le_sixth {s : ℝ} (s₀ : 0 ≤ s) (s₁ : s ≤ 1 / 2) : arcsin s ≤ π / 6 := by
  have π₀ := pi_pos
  rw [arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, sin_pi_div_six]; exact s₁

/-- **`asin_k::w`**: asin √u for u = (1 − a)/2, from the rounded root and the fit at u. -/
theorem asinHalf_err (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {a : ℝ} (ha : IsDouble a) (a₀ : 1 / 2 ≤ a)
    (a₁ : a ≤ 1) :
    0 ≤ b.asinHalf N a ∧ |b.asinHalf N a - arcsin √((1 - a) / 2)| ≤ 1.15 * (asinW N : ℝ) * arcsin √((1 - a) / 2) + 3 * η := by
  have hU := U_val; have hη := η_pos; have hη' := Build.η_le_U
  obtain ⟨-, -, f₃, f₄, f₅, -, -, -⟩ := asinConst_facts h₁ h₂
  have f₃' : (0 : ℝ) ≤ (asinHornerErr0 N : ℝ) := by exact_mod_cast f₃
  have f₄' : (asinHornerErr0 N : ℝ) ≤ 2 * U := by rw [← u_cast]; exact_mod_cast f₄
  have f₅' : (asinHornerMag N : ℝ) ≤ 1.048 := by
    have : ((asinHornerMag N : ℚ) : ℝ) ≤ ((1048 / 1000 : ℚ) : ℝ) := by exact_mod_cast f₅
    push_cast at this; linarith
  unfold Machine.asinHalf
  dsimp only
  rw [half_exact b ha a₀ a₁]
  set v := (1 - a) / 2 with hv
  have v₀ : 0 ≤ v := by rw [hv]; linarith
  have v₁ : v ≤ 1 / 4 := by rw [hv]; linarith
  set s := √v with hs
  have s₀ : 0 ≤ s := sqrt_nonneg v
  have s₁ : s ≤ 1 / 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have ss : s ^ 2 = v := sq_sqrt v₀
  have rs : |b.root v - s| ≤ U * s + η := by
    have := b.rnd_err s; rw [abs_of_nonneg s₀] at this; rw [b.root_eq]; exact this
  have r₀ : 0 ≤ b.root v := by rw [b.root_eq]; exact b.rnd_nonneg s₀
  have zz : |v - v| ≤ (0 : ℚ) * (1 / 4) := by simp
  obtain ⟨m, e⟩ := asinPoly_err b h₁ h₂ (z := v) (z' := v) (D := 0) v₀ v₁ le_rfl (by exact_mod_cast zz)
  have pos := asinPoly_pos b h₁ h₂ (z := v) (z' := v) (D := 0) v₀ v₁ le_rfl (by exact_mod_cast zz) (by
      change asinHornerErr0 N ≤ 1 / 4; exact f₄.trans (by norm_num [u]))
  change |b.asinPoly N v - evalP (asinFit N).poly v| ≤ (asinHornerErr0 N : ℝ) at e
  have f := asinFit_err h₁ h₂ (x := s) (by rw [abs_of_nonneg s₀]; exact s₁)
  rw [ss, abs_of_nonneg (arcsin_nonneg.2 s₀)] at f
  set h := b.asinPoly N v
  set Q := evalP (asinFit N).poly v
  set θ := arcsin s
  set E := ((dyadic (asinFit N).err : ℚ) : ℝ)
  have sθ := le_arcsin_self s₀ (by linarith)
  have hQ : |h| ≤ 1.0481 := by
    have : |h| ≤ |Q| + |h - Q| := by
      calc |h| = |Q + (h - Q)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at f₄'; linarith
  have h₀ : 0 ≤ h := by linarith
  have rh : |b.root v * h| ≤ (1.0001 * s + η) * 1.0481 := by
    rw [abs_mul, abs_of_nonneg r₀]
    have : b.root v ≤ 1.0001 * s + η := by have := (abs_le.1 rs).2; rw [hU] at *; nlinarith
    exact mul_le_mul this hQ (abs_nonneg _) (by positivity)
  have w := b.rnd_err (b.root v * h)
  refine ⟨b.rnd_nonneg (mul_nonneg r₀ h₀), ?_⟩
  have t₁ : |b.root v * h - s * h| ≤ (U * s + η) * 1.0481 := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul rs hQ (abs_nonneg _) (by positivity)
  have t₂ : |s * h - s * Q| ≤ s * (asinHornerErr0 N : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg s₀]; exact mul_le_mul_of_nonneg_left e s₀
  have tot : |b.rnd (b.root v * h) - θ| ≤ U * ((1.0001 * s + η) * 1.0481) + η + (U * s + η) * 1.0481
      + s * (asinHornerErr0 N : ℝ) + 1.15 * E * θ := by
    calc _ = |(b.rnd (b.root v * h) - b.root v * h) + (b.root v * h - s * h) + (s * h - s * Q) + (s * Q - θ)| := by
          congr 1; ring
      _ ≤ |b.rnd (b.root v * h) - b.root v * h| + |b.root v * h - s * h| + |s * h - s * Q| + |s * Q - θ| :=
          (abs_add_le _ _).trans (by gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _))
      _ ≤ _ := by
        have : U * |b.root v * h| ≤ U * ((1.0001 * s + η) * 1.0481) := by gcongr
        linarith
  have hW : ((asinW N : ℚ) : ℝ) = asinHornerErr0 N + E + 2 * U := by rw [asinW]; push_cast; rw [u_cast]
  rw [hW]
  have k₁ : s * (asinHornerErr0 N : ℝ) ≤ θ * (asinHornerErr0 N : ℝ) := by gcongr
  have k₂ : U * s ≤ U * θ := by gcongr
  have k₃ : U * η ≤ η := by have := U_pos; rw [hU] at *; nlinarith
  nlinarith

/-- **asin past 1/2**: π/2 − 2w as one fma. -/
theorem asinHi_err (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {a : ℝ} (ha : IsDouble a) (a₀ : 1 / 2 ≤ a)
    (a₁ : a ≤ 1) :
    0 ≤ b.rnd (-2 * b.asinHalf N a + (piHalfHi : ℝ))
      ∧ |b.rnd (-2 * b.asinHalf N a + (piHalfHi : ℝ)) - arcsin a| ≤ 1.15 * (asinHiRel N : ℝ) * arcsin a + 8 * η := by
  have hU := U_val; have hη := η_pos; have hη' := Build.η_le_U
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  obtain ⟨w₀, we⟩ := asinHalf_err b h₁ h₂ ha a₀ a₁
  have ph := piHalfHi_near
  have hA := arcsin_half_angle (by linarith : 0 ≤ a) a₁
  set θ := arcsin √((1 - a) / 2)
  set w := b.asinHalf N a
  have θ₀ : 0 ≤ θ := arcsin_nonneg.2 (sqrt_nonneg _)
  have θ₁ : θ ≤ π / 6 := arcsin_le_sixth (sqrt_nonneg _) (sqrt_le_iff.2 ⟨by norm_num, by linarith⟩)
  have W₀ : (asinW N : ℝ) ≤ 1 / 20000 := by
    have : asinW N ≤ 1 / 20000 := by
      have := (asinConst_facts h₁ h₂).2.2.2.2.2.2.1
      unfold asinHiRel at this; have : 0 ≤ u := by norm_num [u]
      linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    rwa [show ((1 / 20000 : ℚ) : ℝ) = 1 / 20000 by norm_num] at this
  have W₀' : 0 ≤ (asinW N : ℝ) := by
    have : 0 ≤ asinW N := by
      unfold asinW; have := (asinConst_facts h₁ h₂).2.2.1; have := (asinFit_facts h₁ h₂).2.1
      have : 0 ≤ u := by norm_num [u]
      linarith
    exact_mod_cast this
  set A := arcsin a
  have A₁ : 0.52358 ≤ A := by rw [hA]; linarith
  have d : |(-2 * w + (piHalfHi : ℝ)) - A| ≤ 2 * (1.15 * (asinW N : ℝ) * θ + 3 * η) + 0.552 * U := by
    rw [hA]
    calc _ = |-2 * (w - θ) + ((piHalfHi : ℝ) - π / 2)| := by congr 1; ring
      _ ≤ |-2 * (w - θ)| + |((piHalfHi : ℚ) : ℝ) - π / 2| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith
  have r := b.rnd_err (-2 * w + (piHalfHi : ℝ))
  have big : |-2 * w + (piHalfHi : ℝ)| ≤ 1.0002 * A := by
    have : |-2 * w + (piHalfHi : ℝ)| ≤ |A| + |(-2 * w + (piHalfHi : ℝ)) - A| := by
      calc _ = |A + ((-2 * w + (piHalfHi : ℝ)) - A)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg (by linarith : 0 ≤ A)] at this
    have : 1.15 * (asinW N : ℝ) * θ ≤ 1.15 * (1 / 20000) * 0.5236 := by gcongr; linarith
    rw [hU] at *; linarith
  constructor
  · refine b.rnd_nonneg ?_
    have := (abs_le.1 we).2
    have : 1.15 * (asinW N : ℝ) * θ ≤ 1.15 * (1 / 20000) * 0.5236 := by gcongr; linarith
    have := (abs_le.1 ph).1
    rw [hU] at *; linarith
  · have hH : ((asinHiRel N : ℚ) : ℝ) = 2 * (asinW N : ℝ) + U + 1.11 * (U / 2) / 0.5235 := by
      rw [asinHiRel]; push_cast; rw [u_cast]; norm_num
    rw [hH]
    have k₁ : 2 * (1.15 * (asinW N : ℝ) * θ) ≤ 2.3 * (asinW N : ℝ) * A := by
      have : θ ≤ A := by linarith
      nlinarith
    have k₂ : 0.552 * U ≤ 1.0543 * U * A := by nlinarith [U_pos]
    have k₃ : U * |-2 * w + (piHalfHi : ℝ)| ≤ U * (1.0002 * A) := by gcongr
    have tot : |b.rnd (-2 * w + (piHalfHi : ℝ)) - A| ≤ |b.rnd (-2 * w + (piHalfHi : ℝ)) - (-2 * w + (piHalfHi : ℝ))|
        + |(-2 * w + (piHalfHi : ℝ)) - A| := by
      calc _ = |(b.rnd (-2 * w + (piHalfHi : ℝ)) - (-2 * w + (piHalfHi : ℝ))) + ((-2 * w + (piHalfHi : ℝ)) - A)| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have UA := mul_nonneg U_pos.le (show 0 ≤ A by linarith)
    calc _ ≤ _ := tot
      _ ≤ (U * |-2 * w + (piHalfHi : ℝ)| + η) + (2 * (1.15 * (asinW N : ℝ) * θ + 3 * η) + 0.552 * U) := add_le_add r d
      _ ≤ (U * (1.0002 * A) + η) + (2.3 * (asinW N : ℝ) * A + 6 * η + 1.0543 * U * A) := by linarith
      _ ≤ _ := by
        have e : 1.15 * (2 * (asinW N : ℝ) + U + 1.11 * (U / 2) / 0.5235) * A
            = 2.3 * (asinW N : ℝ) * A + (1.15 + 1.15 * 1.11 / 2 / 0.5235) * (U * A) := by ring
        rw [e]; norm_num; nlinarith

/-- **asin of a = |x|**, with the code's `Rel` at least both paths' constants. -/
theorem asinAbs_err (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {a : ℝ} (ha : IsDouble a) (a₀ : 0 ≤ a) (a₁ : a ≤ 1)
    {R : ℝ} (hL : (asinLoRel N : ℝ) ≤ R) (hH : (asinHiRel N : ℝ) ≤ R) :
    0 ≤ b.asinAbs N a ∧ |b.asinAbs N a - arcsin a| ≤ 1.15 * R * arcsin a + 8 * η := by
  have hη := η_pos
  have A₀ := arcsin_nonneg.2 a₀
  unfold Machine.asinAbs
  split_ifs with h
  · have r := b.rnd_err (a * b.asinPoly N (b.rnd (a * a)))
    obtain ⟨p₀, e⟩ := asinLo_err b h₁ h₂ a₀ h r
    refine ⟨b.rnd_nonneg p₀, e.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 1.15)) A₀
    linarith
  · obtain ⟨p₀, e⟩ := asinHi_err b h₁ h₂ ha (by linarith) a₁
    refine ⟨p₀, e.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 1.15)) A₀
    linarith

theorem prod_nonneg (b : Build) (n : ℕ) {x y : ℝ} (h : 0 ≤ x * y) : 0 ≤ b.prod n x y := by
  unfold Machine.prod; split_ifs
  · exact h
  · exact b.rnd_nonneg h

set_option maxHeartbeats 1000000 in
/-- **acos**: π/2 − asin x up to 1/2, 2w above, π − 2w below. -/
theorem acos_err (b : Build) {N : ℕ} (h₁ : 3 ≤ N) (h₂ : N ≤ 14) {x : ℝ} (hx : IsDouble x) (x₁ : |x| ≤ 1) {R : ℝ}
    (hR : (asinAcosRel N : ℝ) ≤ R) :
    0 ≤ b.acosValue N x ∧ |b.acosValue N x - arccos x| ≤ 1.15 * R * arccos x + 8 * η := by
  have hU := U_val; have hη := η_pos; have hη' := Build.η_le_U; have U₀ := U_pos
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  obtain ⟨x₂, x₃⟩ := abs_le.1 x₁
  have hA : ((asinAcosRel N : ℚ) : ℝ) = max ((asinLoRel N : ℝ) / 2 + U + 1.11 * (U / 2) / 1.0471)
      (max (asinW N : ℝ) ((asinW N : ℝ) / 2 + U + 1.11 * U / 2.0943)) := by
    rw [asinAcosRel]; push_cast; rw [u_cast]; norm_num
  rw [hA] at hR
  have R₁ := (le_max_left _ _).trans hR
  have R₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have R₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have L₀ : 0 ≤ (asinLoRel N : ℝ) := by
    have : 0 ≤ asinLoRel N := by
      unfold asinLoRel; have := (asinConst_facts h₁ h₂).1; have := (asinFit_facts h₁ h₂).2.1
      have : 0 ≤ u := by norm_num [u]
      linarith
    exact_mod_cast this
  have W₁ : (asinW N : ℝ) ≤ 1 / 20000 := by
    have : asinW N ≤ 1 / 20000 := by
      have := (asinConst_facts h₁ h₂).2.2.2.2.2.2.1
      unfold asinHiRel at this; have : 0 ≤ u := by norm_num [u]
      linarith
    have := (Rat.cast_le (K := ℝ)).2 this
    rwa [show ((1 / 20000 : ℚ) : ℝ) = 1 / 20000 by norm_num] at this
  have W₀ : 0 ≤ (asinW N : ℝ) := by
    have : 0 ≤ asinW N := by
      unfold asinW; have := (asinConst_facts h₁ h₂).2.2.1; have := (asinFit_facts h₁ h₂).2.1
      have : 0 ≤ u := by norm_num [u]
      linarith
    exact_mod_cast this
  have L₁ : (asinLoRel N : ℝ) ≤ 1 / 30000 := by
    have := (Rat.cast_le (K := ℝ)).2 (asinConst_facts h₁ h₂).2.2.2.2.2.1
    rwa [show ((1 / 30000 : ℚ) : ℝ) = 1 / 30000 by norm_num] at this
  unfold Machine.acosValue
  split_ifs with h h'
  · -- π/2 − asin x
    set a := |x|
    have a₀ : 0 ≤ a := abs_nonneg x
    have pe := b.prod_err 91 a (b.asinPoly N (b.rnd (a * a)))
    obtain ⟨p₀, e⟩ := asinLo_err b h₁ h₂ a₀ h pe
    set p := b.prod 91 a (b.asinPoly N (b.rnd (a * a)))
    obtain ⟨se, -⟩ := signed_err arcsin_neg x p
    set q := Machine.signed x p
    have s₁ : arcsin a ≤ π / 6 := arcsin_le_sixth a₀ h
    have sA₀ := arcsin_nonneg.2 a₀
    have sA : arcsin a ≤ 0.5236 := by linarith
    have As : arccos x = π / 2 - arcsin x := arccos_eq_pi_div_two_sub_arcsin x
    have u₁ : arcsin x ≤ arcsin a := arcsin_le_arcsin (le_abs_self x)
    have u₂ : arcsin (-a) ≤ arcsin x := arcsin_le_arcsin (neg_abs_le x)
    rw [arcsin_neg] at u₂
    have C₁ : 1.0471 ≤ arccos x := by rw [As]; linarith
    set C := arccos x
    have sm : 1.15 * (asinLoRel N : ℝ) * arcsin a ≤ 0.0001 := by
      have := mul_le_mul L₁ sA sA₀ (by norm_num); linarith
    have ph := piHalfHi_near
    have d : |((piHalfHi : ℝ) - q) - C| ≤ 0.552 * U + (1.15 * (asinLoRel N : ℝ) * arcsin a + η) := by
      rw [As]
      calc _ = |((piHalfHi : ℝ) - π / 2) - (q - arcsin x)| := by congr 1; ring
        _ ≤ |((piHalfHi : ℚ) : ℝ) - π / 2| + |q - arcsin x| := abs_sub _ _
        _ ≤ _ := by rw [se]; linarith
    have k₁ : 1.15 * (asinLoRel N : ℝ) * arcsin a ≤ 1.15 * ((asinLoRel N : ℝ) / 2) * C := by
      have : arcsin a ≤ C / 2 := by rw [As]; linarith
      have := mul_le_mul_of_nonneg_left this L₀
      linarith
    have big : |(piHalfHi : ℝ) - q| ≤ 1.0001 * C := by
      have : |(piHalfHi : ℝ) - q| ≤ |C| + |((piHalfHi : ℝ) - q) - C| := by
        calc _ = |C + (((piHalfHi : ℝ) - q) - C)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [abs_of_nonneg (by linarith : 0 ≤ C)] at this
      rw [hU] at *; linarith
    have r := b.rnd_err ((piHalfHi : ℝ) - q)
    have v₀ : 0 ≤ (piHalfHi : ℝ) - q := by
      have := (abs_le.1 d).1; rw [hU] at *; linarith
    refine ⟨b.rnd_nonneg v₀, ?_⟩
    have CA := mul_nonneg U₀.le (show 0 ≤ C by linarith)
    have k₂ : 0.552 * U ≤ 0.5272 * (U * C) := by nlinarith
    have k₃ : 1.15 * ((asinLoRel N : ℝ) / 2) * C + (1.15 + 1.15 * 1.11 / 2 / 1.0471) * (U * C) ≤ 1.15 * R * C := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R₁ (by norm_num : (0 : ℝ) ≤ 1.15))
        (show 0 ≤ C by linarith)
      calc _ = 1.15 * ((asinLoRel N : ℝ) / 2 + U + 1.11 * (U / 2) / 1.0471) * C := by ring
        _ ≤ _ := this
    calc |b.rnd ((piHalfHi : ℝ) - q) - C|
        = |(b.rnd ((piHalfHi : ℝ) - q) - ((piHalfHi : ℝ) - q)) + (((piHalfHi : ℝ) - q) - C)| := by congr 1; ring
      _ ≤ |b.rnd ((piHalfHi : ℝ) - q) - ((piHalfHi : ℝ) - q)| + |((piHalfHi : ℝ) - q) - C| := abs_add_le _ _
      _ ≤ (U * |(piHalfHi : ℝ) - q| + η) + (0.552 * U + (1.15 * (asinLoRel N : ℝ) * arcsin a + η)) := add_le_add r d
      _ ≤ (U * (1.0001 * C) + η) + (0.5272 * (U * C) + (1.15 * ((asinLoRel N : ℝ) / 2) * C + η)) := by
        have : U * |(piHalfHi : ℝ) - q| ≤ U * (1.0001 * C) := by gcongr
        linarith
      _ ≤ _ := by
        have : U * (1.0001 * C) = 1.0001 * (U * C) := by ring
        rw [this]; norm_num at k₃ ⊢; linarith
  · -- 2w above 1/2
    have a₀ : 1 / 2 ≤ |x| := by linarith
    rw [abs_of_pos h'] at a₀ ⊢
    obtain ⟨w₀, we⟩ := asinHalf_err b h₁ h₂ hx a₀ x₃
    have ha := arcsin_half_angle (by linarith : 0 ≤ x) x₃
    have Ac : arccos x = 2 * arcsin √((1 - x) / 2) := by rw [arccos_eq_pi_div_two_sub_arcsin, ha]; ring
    set θ := arcsin √((1 - x) / 2)
    set w := b.asinHalf N x
    have wd : IsDouble w := b.rnd_double _
    have e2 : b.rnd (2 * w) = 2 * w := by
      have := wd.mul_zpow (k := 1) (by norm_num); rw [zpow_one, mul_comm] at this; exact b.rnd_eq this
    rw [e2, Ac]
    refine ⟨by linarith, ?_⟩
    have θ₀ : 0 ≤ θ := arcsin_nonneg.2 (sqrt_nonneg _)
    calc |2 * w - 2 * θ| = 2 * |w - θ| := by rw [← mul_sub, abs_mul, abs_two]
      _ ≤ 2 * (1.15 * (asinW N : ℝ) * θ + 3 * η) := by gcongr
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right R₂ θ₀; nlinarith
  · -- π − 2w below −1/2
    have hn : x < 0 := by
      by_contra c; push Not at c
      rcases c.lt_or_eq with c | c
      · exact h' c
      · rw [← c, abs_zero] at h; norm_num at h
    have a₀ : 1 / 2 ≤ |x| := by linarith
    have a₁ : |x| ≤ 1 := x₁
    obtain ⟨w₀, we⟩ := asinHalf_err b h₁ h₂ hx.abs a₀ a₁
    have ha := arcsin_half_angle (abs_nonneg x) a₁
    have Ac : arccos x = π - 2 * arcsin √((1 - |x|) / 2) := by
      have e₁ : arccos (-|x|) = π - arccos |x| := arccos_neg _
      rw [show -|x| = x by rw [abs_of_neg hn]; ring] at e₁
      rw [e₁, arccos_eq_pi_div_two_sub_arcsin, ha]; ring
    set θ := arcsin √((1 - |x|) / 2)
    set w := b.asinHalf N |x|
    have θ₀ : 0 ≤ θ := arcsin_nonneg.2 (sqrt_nonneg _)
    have θ₁ : θ ≤ π / 6 := arcsin_le_sixth (sqrt_nonneg _) (sqrt_le_iff.2 ⟨by norm_num, by linarith⟩)
    have pd := piDouble_near
    have C₁ : 2.0943 ≤ arccos x := by rw [Ac]; linarith
    have d : |(-2 * w + (piDouble : ℝ)) - arccos x| ≤ 2 * (1.15 * (asinW N : ℝ) * θ + 3 * η) + 1.104 * U := by
      rw [Ac]
      calc _ = |-2 * (w - θ) + ((piDouble : ℝ) - π)| := by congr 1; ring
        _ ≤ |-2 * (w - θ)| + |((piDouble : ℚ) : ℝ) - π| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul]; norm_num; linarith
    have small : 2 * (1.15 * (asinW N : ℝ) * θ + 3 * η) + 1.104 * U ≤ 0.0001 := by
      have : (asinW N : ℝ) * θ ≤ 1 / 20000 * 0.5236 := mul_le_mul W₁ (by linarith) θ₀ (by norm_num)
      rw [hU] at *; linarith
    have big : |-2 * w + (piDouble : ℝ)| ≤ 1.0001 * arccos x := by
      have : |-2 * w + (piDouble : ℝ)| ≤ |arccos x| + |(-2 * w + (piDouble : ℝ)) - arccos x| := by
        calc _ = |arccos x + ((-2 * w + (piDouble : ℝ)) - arccos x)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [abs_of_nonneg (by linarith : 0 ≤ arccos x)] at this
      linarith
    have r := b.rnd_err (-2 * w + (piDouble : ℝ))
    refine ⟨b.rnd_nonneg (by have := (abs_le.1 d).1; linarith), ?_⟩
    have CA := mul_nonneg U₀.le (show 0 ≤ arccos x by linarith)
    have k₁ : 2 * (1.15 * (asinW N : ℝ) * θ) ≤ 1.15 * ((asinW N : ℝ) / 2) * arccos x := by
      have t : θ ≤ arccos x / 4 := by rw [Ac]; linarith only [θ₁]
      have := mul_le_mul_of_nonneg_left t W₀
      linarith only [this]
    have k₂ : 1.104 * U ≤ 0.5272 * (U * arccos x) := by
      have := mul_le_mul_of_nonneg_left C₁ U₀.le; linarith only [this, U₀]
    have k₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R₃ (by norm_num : (0 : ℝ) ≤ 1.15))
      (show 0 ≤ arccos x by linarith)
    have tot : |b.rnd (-2 * w + (piDouble : ℝ)) - arccos x| ≤ (U * (1.0001 * arccos x) + η)
        + (2 * (1.15 * (asinW N : ℝ) * θ + 3 * η) + 1.104 * U) := by
      calc _ = |(b.rnd (-2 * w + (piDouble : ℝ)) - (-2 * w + (piDouble : ℝ))) + ((-2 * w + (piDouble : ℝ)) - arccos x)| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by
          have : U * |-2 * w + (piDouble : ℝ)| ≤ U * (1.0001 * arccos x) := by gcongr
          linarith
    refine tot.trans ?_
    have k₄ : 1.15 * ((asinW N : ℝ) / 2) * arccos x + (1.15 + 1.15 * 1.11 / 2.0943) * (U * arccos x)
        ≤ 1.15 * R * arccos x := by
      calc _ = 1.15 * ((asinW N : ℝ) / 2 + U + 1.11 * U / 2.0943) * arccos x := by ring
        _ ≤ _ := k₃
    have : U * (1.0001 * arccos x) = 1.0001 * (U * arccos x) := by ring
    rw [this]; norm_num at k₄ ⊢; linarith

/-! ## The attempts -/

/-- `Rel·v + tiny` as the code rounds it, for v ≥ 0. -/
theorem relBound_ge (b : Build) (n : ℕ) {Rel v : ℝ} (hR : 0 ≤ Rel) (hv : 0 ≤ v) :
    2 ^ (-500 : ℤ) ≤ b.relBound n Rel v ∧ 0.99 * (Rel * v + 2 ^ (-500 : ℤ)) ≤ b.relBound n Rel v := by
  have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have h₁ : 0 ≤ Rel * v := by positivity
  have p₁ := (abs_le.1 (b.prod_err n Rel v)).1
  have p₀ : 0 ≤ b.prod n Rel v := prod_nonneg b n h₁
  unfold Machine.relBound
  rw [e]
  rw [abs_of_nonneg h₁] at p₁
  generalize b.prod n Rel v = P at *
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have s₂ := (abs_le.1 (b.rnd_err (P + 2 ^ (-500 : ℤ)))).1
    rw [abs_of_nonneg (by linarith)] at s₂
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    rw [U_val] at *
    linarith

theorem asinSlope_near (b : Build) {X : ℝ} (hX : IsDouble X) (h : |X| < 1) :
    Rel (b.asinSlope X) (1 / √((1 - X) * (1 + X))) 5 := by
  have U₀ := U_pos
  have Xa := hX.abs.below_one h
  obtain ⟨a₁, a₂⟩ := abs_le.1 Xa
  have lu : (1 : ℝ) / 2 ^ 250 ≤ U * U := by rw [U_val]; norm_num
  have uu : U * U ≤ U * 1 := by gcongr; rw [U_val]; norm_num
  have p := (Rel.refl (by linarith : 0 < 1 - X)).rnd b (by norm_num) (low_900 (by linarith))
  have q := (Rel.refl (by linarith : 0 < 1 + X)).rnd b (by norm_num) (low_900 (by linarith))
  have big : U * U ≤ (1 - X) * (1 + X) := by gcongr <;> linarith
  have r := ((p.mul q (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 (lu.trans big))).root b (by norm_num)
    (low_1800 (lu.trans big))
  have top : √((1 - X) * (1 + X)) ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg X])
  exact (((Rel.refl one_pos).div r (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 (low_one (by
    rw [le_div_iff₀ r.pos]; linarith)))).mono (by norm_num)

/-- The size of `asin_k` at the output's target, and its constants `Rel` and `AcosRel`. -/
structure AsinSize where
  N : ℕ
  Rel : ℝ
  AcosRel : ℝ
  h₁ : 3 ≤ N
  h₂ : N ≤ 14
  hLo : ((asinLoRel N : ℚ) : ℝ) ≤ 1.001 * Rel
  hHi : ((asinHiRel N : ℚ) : ℝ) ≤ 1.001 * Rel
  hAcos : ((asinAcosRel N : ℚ) : ℝ) ≤ 1.001 * AcosRel
  hTop : Rel ≤ 1 / 10000 ∧ AcosRel ≤ 1 / 10000

theorem AsinSize.ge (size : AsinSize) : 3 * U ≤ size.Rel ∧ 1.99 * U ≤ size.AcosRel := by
  have U₀ := U_pos
  have E₀ : (0 : ℝ) < (dyadic (asinFit size.N).err : ℚ) := by exact_mod_cast (asinFit_facts size.h₁ size.h₂).2.1
  have H₀ : (0 : ℝ) ≤ (asinHornerErr0 size.N : ℚ) := by exact_mod_cast (asinConst_facts size.h₁ size.h₂).2.2.1
  have hH := size.hHi; have hA := size.hAcos
  have e₁ : ((asinHiRel size.N : ℚ) : ℝ) = 2 * ((asinHornerErr0 size.N : ℚ) + (dyadic (asinFit size.N).err : ℚ) + 2 * U)
      + U + 1.11 * (U / 2) / 0.5235 := by rw [asinHiRel, asinW]; push_cast; rw [u_cast]; norm_num
  have e₂ : ((asinW size.N : ℚ) : ℝ) ≤ ((asinAcosRel size.N : ℚ) : ℝ) := by
    have : asinW size.N ≤ asinAcosRel size.N := (le_max_left _ _).trans (le_max_right _ _)
    exact_mod_cast this
  have e₃ : ((asinW size.N : ℚ) : ℝ) = (asinHornerErr0 size.N : ℚ) + (dyadic (asinFit size.N).err : ℚ) + 2 * U := by
    rw [asinW]; push_cast; rw [u_cast]
  have k₁ : 6 * U ≤ ((asinHiRel size.N : ℚ) : ℝ) := by
    rw [e₁]; norm_num; linarith
  have k₂ : 2 * U ≤ ((asinAcosRel size.N : ℚ) : ℝ) := by linarith
  constructor
  · linarith
  · linarith

/-- Where the reading leaves [−1, 1], or reaches ±1 inexactly: the code's slope is no number or infinite there. -/
def asinPole (rd : Reading) (X : ℝ) : Prop := ¬(|X| < 1 ∨ (|X| = 1 ∧ rd = .exact))

noncomputable def asinFpValue (b : Build) (size : AsinSize) (x : ℚ) (rd : Reading) : ℝ := b.asinValue size.N (rd.double b x)
noncomputable def asinAttemptBound (b : Build) (size : AsinSize) (x : ℚ) (rd : Reading) : ℝ :=
  let X := rd.double b x
  b.fpInputBound rd (b.relBound 92 size.Rel (b.asinAbs size.N |X|)) X (b.asinSlope X)
noncomputable def acosFpValue (b : Build) (size : AsinSize) (x : ℚ) (rd : Reading) : ℝ := b.acosValue size.N (rd.double b x)
noncomputable def acosAttemptBound (b : Build) (size : AsinSize) (x : ℚ) (rd : Reading) : ℝ :=
  let X := rd.double b x
  b.fpInputBound rd (b.relBound 93 size.AcosRel (acosFpValue b size x rd)) X (b.asinSlope X)

theorem asinAbs_double (b : Build) (N : ℕ) (a : ℝ) : IsDouble (b.asinAbs N a) := by
  unfold Machine.asinAbs; split_ifs <;> exact b.rnd_double _

theorem acosValue_double (b : Build) (N : ℕ) (x : ℝ) : IsDouble (b.acosValue N x) := by
  unfold Machine.acosValue; split_ifs <;> exact b.rnd_double _

/-- The slope is not negative, and below 1.02·2^26.5 for |X| < 1: far from adding to the tiny part of a bound. -/
theorem asinSlope_facts (b : Build) {X : ℝ} (hX : IsDouble X) (X₁ : |X| ≤ 1) :
    0 ≤ b.asinSlope X ∧ η * b.asinSlope X ≤ 0.001 * 2 ^ (-500 : ℤ) := by
  have hη := η_pos; have U₀ := U_pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 X₁
  have nn : 0 ≤ b.asinSlope X := by
    unfold Machine.asinSlope
    refine b.rnd_nonneg (div_nonneg zero_le_one ?_)
    rw [b.root_eq]; exact b.rnd_nonneg (sqrt_nonneg _)
  refine ⟨nn, ?_⟩
  have h₄ : 1e30 * η ≤ 2 ^ (-500 : ℤ) := by
    have : η ≤ 2 ^ (-575 : ℤ) * 2 ^ (-500 : ℤ) := by
      unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have c : (2 : ℝ) ^ (-575 : ℤ) ≤ 1e-30 :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-575 : ℤ) ≤ 2 ^ (-100 : ℤ)).trans (by norm_num)
    have : (2 : ℝ) ^ (-575 : ℤ) * 2 ^ (-500 : ℤ) ≤ 1e-30 * 2 ^ (-500 : ℤ) := by gcongr
    linarith
  rcases X₁.lt_or_eq with h | h
  · obtain ⟨-, l₂⟩ := (asinSlope_near b hX h).bounds (by norm_num)
    have Xa := hX.abs.below_one h
    have pr : (1 - X) * (1 + X) = (1 - |X|) * (1 + |X|) := by have := abs_mul_abs_self X; linarith
    have r₁ : U ≤ (1 - X) * (1 + X) := by rw [pr]; nlinarith [abs_nonneg X]
    have r₂ : (1 / 2 ^ 27 : ℝ) ≤ √((1 - X) * (1 + X)) := le_sqrt_of_sq_le (by rw [U_val] at r₁; norm_num; linarith)
    have : 1 / √((1 - X) * (1 + X)) ≤ 2 ^ 27 := by
      rw [div_le_iff₀ (by positivity)]; have : (2 : ℝ) ^ 27 * (1 / 2 ^ 27) = 1 := by norm_num
      nlinarith
    have s₁ : b.asinSlope X ≤ 2 ^ 28 := by linarith
    have s₂ : η * b.asinSlope X ≤ η * 2 ^ 28 := by gcongr
    have e : (2 : ℝ) ^ 28 = 268435456 := by norm_num
    rw [e] at s₂
    have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-500 : ℤ) = t at *
    linarith
  · have z : b.asinSlope X = 0 := by
      unfold Machine.asinSlope
      rcases abs_eq (zero_le_one' ℝ) |>.1 h with e | e <;> rw [e] <;> norm_num [b.root_eq, b.rnd_eq isDouble_zero]
    rw [z, mul_zero]; positivity

set_option maxHeartbeats 1000000 in
/-- **asin on the double tier**, for |x| ≤ 1. -/
theorem asin_result (b : Build) (size : AsinSize) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) (x₁ : |(x : ℝ)| ≤ 1)
    (np : ¬asinPole rd (rd.double b x)) :
    KernelResult (asinFpValue b size x rd) (asinAttemptBound b size x rd) (arcsin x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have hη' := Build.η_le_U
  obtain ⟨Xd, -, -, -⟩ := reading_near b hrd
  have near := reading_near4 b hrd
  unfold asinPole at np; rw [not_not] at np
  unfold asinAttemptBound asinFpValue
  dsimp only
  set X := rd.double b x with hX
  have X₁ : |X| ≤ 1 := by rcases np with h | ⟨h, -⟩ <;> linarith
  obtain ⟨R₁, -⟩ := size.ge
  have hT := size.hTop.1
  obtain ⟨m₀, e⟩ := asinAbs_err b size.h₁ size.h₂ Xd.abs (abs_nonneg X) X₁ size.hLo size.hHi
  set m := b.asinAbs size.N |X|
  obtain ⟨se, sa⟩ := signed_err arcsin_neg X m
  obtain ⟨B₁, B₂⟩ := relBound_ge b 92 (by linarith : 0 ≤ size.Rel) m₀
  have Bd : IsDouble (b.relBound 92 size.Rel m) := b.rnd_double _
  set B := b.relBound 92 size.Rel m
  have A₀ : 0 ≤ arcsin |X| := arcsin_nonneg.2 (abs_nonneg X)
  -- arcsin |X| against m
  have κ : 1.15 * (1.001 * size.Rel) ≤ 0.0003 := by linarith
  have oa := of_rel A₀ κ e
  rw [abs_of_nonneg m₀] at oa
  have close : |Machine.signed X m - arcsin X| ≤ 1.187 * B := by
    rw [se]
    refine e.trans ?_
    have h₁ : 1.15 * (1.001 * size.Rel) * arcsin |X| ≤ 1.15 * (1.001 * size.Rel) * (1.0004 * m + 1.0004 * (8 * η)) :=
      mul_le_mul_of_nonneg_left oa (by linarith)
    have h₂ : size.Rel * η ≤ η := by nlinarith
    have tη : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have Rm : 0 ≤ size.Rel * m := mul_nonneg (by linarith) m₀
    nlinarith
  have Um : U * |Machine.signed X m| ≤ B := by
    rw [sa, abs_of_nonneg m₀]
    have : 3 * (U * m) ≤ size.Rel * m := by nlinarith
    have : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
    have : 0 ≤ U * m := mul_nonneg U₀.le m₀
    linarith
  obtain ⟨sl₀, slη⟩ := asinSlope_facts b Xd X₁
  refine fp_result b (f := arcsin) hrd (signed_double (asinAbs_double b _ _)) Bd B₁ Um sl₀ (by linarith) close
    (fun _ => ?_)
  -- the input's part
  change |arcsin X - arcsin x| ≤ 1.1 * (1 / 2 ^ 50 * |X| * b.asinSlope X) + 0.005 * B
  have B₀ : 0 ≤ B := le_trans (by positivity) B₁
  have s₀ := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50) (abs_nonneg X)) sl₀
  by_cases ex : rd = .exact
  · have : X = x := by rw [hX, ex]; rfl
    rw [show arcsin X - arcsin x = 0 by rw [this]; ring, abs_zero]
    linarith
  have Xl : |X| < 1 := by rcases np with h | ⟨-, h⟩; exacts [h, absurd h ex]
  have sl := asinSlope_near b Xd Xl
  obtain ⟨l₁, -⟩ := sl.bounds (by norm_num)
  have r₀ : 0 < √((1 - X) * (1 + X)) := sqrt_pos.2 (by
    have := abs_mul_abs_self X; nlinarith [abs_nonneg X])
  have d : |(x : ℝ) - X| ≤ |X| / 2 := by
    rw [abs_sub_comm]; have : 4.01 * U * |X| ≤ |X| / 2 := by rw [hU]; nlinarith [abs_nonneg X]
    linarith
  have mv := arcsin_move Xl x₁ d
  rw [abs_sub_comm] at mv
  have i₀ : 0 ≤ 1 / √((1 - X) * (1 + X)) := by positivity
  have k : 2 * |(x : ℝ) - X| / √((1 - X) * (1 + X)) ≤ 8.02 * U * |X| * (1 / √((1 - X) * (1 + X))) := by
    rw [abs_sub_comm, div_eq_mul_one_div]
    have : 2 * |X - (x : ℝ)| ≤ 8.02 * U * |X| := by linarith
    exact mul_le_mul_of_nonneg_right this i₀
  have k' : 8.02 * U * |X| * (1 / √((1 - X) * (1 + X))) ≤ 1.1 * (1 / 2 ^ 50 * |X| * b.asinSlope X) := by
    have t : 1 / √((1 - X) * (1 + X)) ≤ 1.0000002 * b.asinSlope X := by linarith
    have hX₀ := abs_nonneg X
    have m₁ := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 8.02 * U * |X|)
    have e₁ : 8.02 * U * |X| * (1.0000002 * b.asinSlope X) = 8.02 * 1.0000002 * (U * (|X| * b.asinSlope X)) := by ring
    have e₂ : 1.1 * (1 / 2 ^ 50 * |X| * b.asinSlope X) = 1.1 * 8 * (U * (|X| * b.asinSlope X)) := by rw [hU]; ring
    have m₂ : 0 ≤ U * (|X| * b.asinSlope X) := by positivity
    rw [e₂]; rw [e₁] at m₁; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **acos on the double tier**, for |x| ≤ 1. -/
theorem acos_result (b : Build) (size : AsinSize) {x : ℚ} {rd : Reading} (hrd : rd.Fits x) (x₁ : |(x : ℝ)| ≤ 1)
    (np : ¬asinPole rd (rd.double b x)) :
    KernelResult (acosFpValue b size x rd) (acosAttemptBound b size x rd) (arccos x) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos; have hη' := Build.η_le_U
  obtain ⟨Xd, -, -, -⟩ := reading_near b hrd
  have near := reading_near4 b hrd
  unfold asinPole at np; rw [not_not] at np
  unfold acosAttemptBound acosFpValue
  dsimp only
  set X := rd.double b x with hX
  have X₁ : |X| ≤ 1 := by rcases np with h | ⟨h, -⟩ <;> linarith
  obtain ⟨-, R₁⟩ := size.ge
  have hT := size.hTop.2
  obtain ⟨m₀, e⟩ := acos_err b size.h₁ size.h₂ Xd X₁ size.hAcos
  set m := b.acosValue size.N X
  obtain ⟨B₁, B₂⟩ := relBound_ge b 93 (by linarith : 0 ≤ size.AcosRel) m₀
  have Bd : IsDouble (b.relBound 93 size.AcosRel m) := b.rnd_double _
  set B := b.relBound 93 size.AcosRel m
  have A₀ : 0 ≤ arccos X := arccos_nonneg X
  have κ : 1.15 * (1.001 * size.AcosRel) ≤ 0.0003 := by linarith
  have oa := of_rel A₀ κ e
  rw [abs_of_nonneg m₀] at oa
  have close : |m - arccos X| ≤ 1.187 * B := by
    refine e.trans ?_
    have h₁ : 1.15 * (1.001 * size.AcosRel) * arccos X ≤ 1.15 * (1.001 * size.AcosRel) * (1.0004 * m + 1.0004 * (8 * η)) :=
      mul_le_mul_of_nonneg_left oa (by linarith)
    have h₂ : size.AcosRel * η ≤ η := by nlinarith
    have tη : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have Rm : 0 ≤ size.AcosRel * m := mul_nonneg (by linarith) m₀
    nlinarith
  have Um : U * |m| ≤ B := by
    rw [abs_of_nonneg m₀]
    have : 1.99 * (U * m) ≤ size.AcosRel * m := by nlinarith
    have : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
    have : 0 ≤ U * m := mul_nonneg U₀.le m₀
    linarith
  obtain ⟨sl₀, slη⟩ := asinSlope_facts b Xd X₁
  refine fp_result b (f := arccos) hrd (acosValue_double b _ _) Bd B₁ Um sl₀ (by linarith) close (fun _ => ?_)
  change |arccos X - arccos x| ≤ 1.1 * (1 / 2 ^ 50 * |X| * b.asinSlope X) + 0.005 * B
  have B₀ : 0 ≤ B := le_trans (by positivity) B₁
  have s₀ := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 50) (abs_nonneg X)) sl₀
  by_cases ex : rd = .exact
  · have : X = x := by rw [hX, ex]; rfl
    rw [show arccos X - arccos x = 0 by rw [this]; ring, abs_zero]
    linarith
  have Xl : |X| < 1 := by rcases np with h | ⟨-, h⟩; exacts [h, absurd h ex]
  have sl := asinSlope_near b Xd Xl
  obtain ⟨l₁, -⟩ := sl.bounds (by norm_num)
  have d : |(x : ℝ) - X| ≤ |X| / 2 := by
    rw [abs_sub_comm]; have : 4.01 * U * |X| ≤ |X| / 2 := by rw [hU]; nlinarith [abs_nonneg X]
    linarith
  have mv := arcsin_move Xl x₁ d
  have ac : |arccos X - arccos x| = |arcsin x - arcsin X| := by
    rw [arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin]; congr 1; ring
  rw [ac]
  have i₀ : 0 ≤ 1 / √((1 - X) * (1 + X)) := by positivity
  have k : 2 * |(x : ℝ) - X| / √((1 - X) * (1 + X)) ≤ 8.02 * U * |X| * (1 / √((1 - X) * (1 + X))) := by
    rw [abs_sub_comm, div_eq_mul_one_div]
    have : 2 * |X - (x : ℝ)| ≤ 8.02 * U * |X| := by linarith
    exact mul_le_mul_of_nonneg_right this i₀
  have k' : 8.02 * U * |X| * (1 / √((1 - X) * (1 + X))) ≤ 1.1 * (1 / 2 ^ 50 * |X| * b.asinSlope X) := by
    have t : 1 / √((1 - X) * (1 + X)) ≤ 1.0000002 * b.asinSlope X := by linarith
    have hX₀ := abs_nonneg X
    have m₁ := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 8.02 * U * |X|)
    have e₁ : 8.02 * U * |X| * (1.0000002 * b.asinSlope X) = 8.02 * 1.0000002 * (U * (|X| * b.asinSlope X)) := by ring
    have e₂ : 1.1 * (1 / 2 ^ 50 * |X| * b.asinSlope X) = 1.1 * 8 * (U * (|X| * b.asinSlope X)) := by rw [hU]; ring
    have m₂ : 0 ≤ U * (|X| * b.asinSlope X) := by positivity
    rw [e₂]; rw [e₁] at m₁; linarith
  linarith

end Libq
