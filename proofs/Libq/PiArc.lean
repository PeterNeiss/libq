module

public import Libq.PiTan
public import Libq.AsinCall
public import Libq.AtanCall

/-!
# asin, acos, atan and atan2 into a unit with a factor of π

`pi_arc`: the radian functions straight into a unit (n/d)·π (°, a turn). The double tier takes the radian full kernel's
value v and bound, and scales both by c = fl(d/(n·π)): y = v·c within `bound·c·(1 + 2^-50) + 2^-51·|y| + tiny`, which
leaves room for c's and y's roundings (`piArc_kernel`). The double-double tier does the same with a kernel's pair and the
constant as a pair (`piArcPair_result`). The integer path is `pi_arc_core` over the radian core,
exact where Niven's theorem allows (`half_turns`). Any other value is at least the radian gap times d/(n·π) ≥ 2^-(Down+3)
from 0, which `Down` more bits keep as far from 0 as the angle is.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `pi_arc`'s constant c = fl(d/fl(n·π)) for n, d doubles exactly; `pi_arc_double`'s value v·c and its bound
`bound·c·(1 + 2^-50) + 2^-51·|y| + tiny`. -/
def piArcConst (N D : α) : α := b.rnd (D / b.rnd (N * (piDouble : α)))
def piArcDouble (v c : α) : α := b.rnd (v * c)
def piArcBound (bound c y : α) : α :=
  b.rnd (b.rnd (b.prod 98 (b.rnd (bound * c)) (1 + 1 / 2 ^ 50) + b.prod 99 (1 / 2 ^ 51) |y|) + 1 / 2 ^ 500)

end Machine

/-- c within 2.37·U of d/(n·π). -/
theorem piArcConst_rel (b : Build) {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (hN' : N < 2 ^ 53) :
    Rel (b.piArcConst N D) (D / (N * π)) 2.37 := by
  have hU := U_val; have U₀ := U_pos
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  have N₀ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have N₁ : (N : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hN'.le
  have D₀ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have low : ∀ {z : ℝ}, 1 / 2 ^ 60 ≤ z → 2 ^ (-900 : ℤ) ≤ z := fun {z} h => by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 60 := by
      rw [show (-900 : ℤ) = -((900 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  have P : Rel ((piDouble : ℚ) : ℝ) π 0.36 := ⟨pi_pos, by
    have := piDouble_near
    have : 1.104 * U ≤ 0.36 * U * π := by nlinarith
    linarith⟩
  have m := ((Rel.refl (by positivity : (0 : ℝ) < N)).mul P (by norm_num) (by norm_num)).rnd b (by norm_num)
    (low (by nlinarith))
  have q := (Rel.refl (by positivity : (0 : ℝ) < D)).div m (by norm_num) (by norm_num)
  have big : 1 / 2 ^ 60 ≤ (D : ℝ) / (N * π) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (q.rnd b (by norm_num) (low big)).mono (by norm_num)

set_option maxHeartbeats 2000000 in
/-- **The scaled kernel**: a radian result v within its bound of θ gives y = fl(v·c) within `pi_arc_double`'s bound of
θ·d/(n·π). -/
theorem piArc_kernel (b : Build) {v bound θ : ℝ} (K : KernelResult v bound θ) {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hN' : N < 2 ^ 53) :
    KernelResult (b.piArcDouble v (b.piArcConst N D))
      (b.piArcBound bound (b.piArcConst N D) (b.piArcDouble v (b.piArcConst N D))) (θ * D / (N * π)) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηs : η ≤ 1e-12 * (U * U) := η_le_UU
  have UU : U * U ≤ 1e-31 := UU_le
  obtain ⟨k₁, k₂, k₃, k₄⟩ := K
  have hc := piArcConst_rel b hN hD hN'
  set c := b.piArcConst N D
  set ct : ℝ := D / (N * π) with hct
  obtain ⟨c₁, c₂⟩ := hc.bounds (by norm_num)
  have ct₀ := hc.pos
  have c₀ : 0 < c := by linarith
  have cE := hc.err
  have B₀ : 0 < bound := lt_of_lt_of_le (by positivity) k₂
  set y := b.piArcDouble v c with hy
  have yE : |y - v * c| ≤ U * |v * c| + η := b.rnd_err _
  rw [abs_mul, abs_of_pos c₀] at yE
  -- the atoms
  set vc := |v| * c with hvc
  set Bc := bound * c with hBc
  have vc₀ : 0 ≤ vc := by positivity
  have Bc₀ : 0 < Bc := by positivity
  have Y : θ * D / (N * π) = θ * ct := by rw [hct]; ring
  rw [Y]
  -- |y − θ·ct| ≤ U·vc + η + 1.2·Bc + 2.3701·U·(vc + 1.2·Bc)
  have t₁ : |v * c - θ * c| ≤ 1.2 * Bc := by
    rw [← sub_mul, abs_mul, abs_of_pos c₀, hBc]
    calc |v - θ| * c ≤ 1.2 * bound * c := by gcongr
      _ = _ := by ring
  have θv : |θ| ≤ |v| + 1.2 * bound := by
    calc |θ| = |v - (v - θ)| := by congr 1; ring
      _ ≤ |v| + |v - θ| := abs_sub _ _
      _ ≤ _ := by linarith
  have t₂ : |θ * c - θ * ct| ≤ 2.3701 * U * (vc + 1.2 * Bc) := by
    rw [← mul_sub, abs_mul]
    have h₁ : |c - ct| ≤ 2.37 * U * ct := cE
    have h₂ : ct ≤ c / 0.9999999 := by rw [le_div_iff₀ (by norm_num)]; linarith
    calc |θ| * |c - ct| ≤ (|v| + 1.2 * bound) * (2.37 * U * (c / 0.9999999)) := by
          gcongr
          exact h₁.trans (by gcongr)
      _ = 2.37 / 0.9999999 * U * (vc + 1.2 * Bc) := by rw [hvc, hBc]; ring
      _ ≤ _ := by gcongr; norm_num
  have close : |y - θ * ct| ≤ 3.3702 * (U * vc) + 1.2 * Bc + 2.8442 * (U * Bc) + η := by
    calc |y - θ * ct| = |(y - v * c) + (v * c - θ * c) + (θ * c - θ * ct)| := by congr 1; ring
      _ ≤ |y - v * c| + |v * c - θ * c| + |θ * c - θ * ct| := abs_add_three _ _ _
      _ ≤ (U * vc + η) + 1.2 * Bc + 2.3701 * U * (vc + 1.2 * Bc) := by
          gcongr
      _ ≤ _ := by
          have : 0 ≤ U * vc := by positivity
          have : 0 ≤ U * Bc := by positivity
          linarith
  -- |y| against v·c
  have yv : vc ≤ 1.0000001 * |y| + 1.0000001 * η := by
    have : vc ≤ |y| + |y - v * c| := by
      calc vc = |v * c| := by rw [abs_mul, abs_of_pos c₀]
        _ = |y - (y - v * c)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have : U * vc ≤ 1.2e-16 * vc := by gcongr; rw [hU]; norm_num
    nlinarith
  -- the code's bound from below
  have q₀ := b.rnd_nonneg Bc₀.le
  have q₁ := rnd_ge b Bc₀.le
  set q := b.rnd Bc
  have K₀ : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 := by norm_num
  have p₁ := prod_ge b 98 q₀ K₀
  have p₁' : 0 ≤ b.prod 98 q (1 + 1 / 2 ^ 50) := prod_nonneg b 98 (mul_nonneg q₀ K₀)
  have y₀ := abs_nonneg y
  have p₂ := prod_ge b 99 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 51) y₀
  have p₂' : 0 ≤ b.prod 99 (1 / 2 ^ 51) |y| := prod_nonneg b 99 (by positivity)
  set P₁ := b.prod 98 q (1 + 1 / 2 ^ 50)
  set P₂ := b.prod 99 (1 / 2 ^ 51) |y|
  have s₀ := b.rnd_nonneg (add_nonneg p₁' p₂')
  have s₁ := rnd_ge b (add_nonneg p₁' p₂')
  set S := b.rnd (P₁ + P₂)
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have τ₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have f₁ := rnd_ge b (by linarith : 0 ≤ S + 2 ^ (-500 : ℤ))
  have bd : b.piArcBound bound c y = b.rnd (S + 2 ^ (-500 : ℤ)) := by
    unfold Machine.piArcBound; rw [e]
  rw [bd]
  set B' := b.rnd (S + 2 ^ (-500 : ℤ))
  have low : Bc * (1 + 3.9 * U) + 3.99 * (U * |y|) + 0.99 * 2 ^ (-500 : ℤ) ≤ B' := by
    have h₁ : (1 / 2 ^ 51 : ℝ) * |y| = 4 * (U * |y|) := by rw [hU]; ring
    rw [h₁] at p₂
    generalize (2 : ℝ) ^ (-500 : ℤ) = τ at *
    generalize U * |y| = Uy at *
    rw [hU] at *
    norm_num at *
    nlinarith
  have UBc : 0 ≤ U * Bc := by positivity
  have Uy₀ : 0 ≤ U * |y| := by positivity
  refine ⟨b.rnd_double _, ?_, ?_, ?_⟩
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · nlinarith
  · have : U * vc ≤ 1.0000001 * (U * |y|) + 1.0000001 * (U * η) := by
      have := mul_le_mul_of_nonneg_left yv U₀.le
      linarith
    have : U * η ≤ η := by
      have : U ≤ 1 := by rw [hU]; norm_num
      nlinarith
    nlinarith

/-! ## The radian cores -/

theorem abs_arcFn_le (acos : Bool) (x : ℝ) : |arcFn acos x| ≤ π := by
  have π₀ := pi_pos
  unfold arcFn
  cases acos
  · simp only [Bool.false_eq_true, ite_false]
    rw [abs_le]; constructor <;> linarith [neg_pi_div_two_le_arcsin x, arcsin_le_pi_div_two x]
  · simp only [ite_true]
    rw [abs_le]; constructor <;> linarith [arccos_nonneg x, arccos_le_pi x]

theorem abs_atan2R_le (y x : ℝ) : |atan2R y x| ≤ π := by
  have π₀ := pi_pos
  have b₁ := neg_pi_div_two_lt_arctan (y / x); have b₂ := arctan_lt_pi_div_two (y / x)
  unfold atan2R
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · rw [abs_le]; constructor <;> linarith
  · have : arctan (y / x) ≤ 0 := by
      have := arctan_le_arctan_iff.2 (div_nonpos_of_nonneg_of_nonpos h₃ h₂.le); rwa [arctan_zero] at this
    rw [abs_le]; constructor <;> linarith
  · have : 0 ≤ arctan (y / x) := arctan_nonneg.2 (div_nonneg_of_nonpos (not_le.1 h₃).le h₂.le)
    rw [abs_le]; constructor <;> linarith
  all_goals rw [abs_le]; constructor <;> linarith

theorem arcRun_arcsin (acos : Bool) {x : ℚ} (hx : |(x : ℝ)| ≤ 1) : ArcRun (arcsinCore acos x) (arcFn acos x) where
  holds V h₁ h₂ := by have := (arcsinCore_spec h₁ h₂ hx acos).holds; unfold arcFn; exact this
  error V := by unfold arcsinCore; dsimp only; split_ifs <;> norm_num
  scale V := by right; unfold arcsinCore; dsimp only; split_ifs <;> push_cast <;> rfl
  small := abs_arcFn_le acos x

theorem arcRun_atan {n d : ℤ} (hd : 0 < d) : ArcRun (atanCore n d) (arctan ((n : ℝ) / d)) where
  holds V h₁ h₂ := (atanCore_spec h₁ (by omega) (n := n) hd).holds
  error V := by unfold atanCore; norm_num
  scale V := by left; unfold atanCore; push_cast; rfl
  small := by
    have := neg_pi_div_two_lt_arctan ((n : ℝ) / d); have := arctan_lt_pi_div_two ((n : ℝ) / d); have := pi_pos
    rw [abs_le]; constructor <;> linarith

theorem arcRun_atan2 {yn yd xn xd : ℤ} (hy : 0 < yd) (hx : 0 < xd) :
    ArcRun (atan2Core yn yd xn xd) (atan2R ((yn : ℝ) / yd) ((xn : ℝ) / xd)) where
  holds V h₁ h₂ := (atan2Core_spec h₁ (by omega) (yn := yn) (xn := xn) hy hx).holds
  error V := by unfold atan2Core; dsimp only; split_ifs <;> norm_num
  scale V := by left; unfold atan2Core; dsimp only; split_ifs <;> push_cast <;> rfl
  small := abs_atan2R_le _ _

/-! ## Niven's values -/

/-- `pi_arc_core::half_turns`: θ/π of asin (acos false) or acos (true) at 0, ±½, ±1. -/
def arcHalf (acos : Bool) (x : ℚ) : Option ℚ :=
  if x = -1 then some (if acos then 1 else -1 / 2)
  else if x = -1 / 2 then some (if acos then 2 / 3 else -1 / 6)
  else if x = 0 then some (if acos then 1 / 2 else 0)
  else if x = 1 / 2 then some (if acos then 1 / 3 else 1 / 6)
  else if x = 1 then some (if acos then 0 else 1 / 2)
  else none

/-- θ/π of atan at 0 and ±1. -/
def atanHalf (x : ℚ) : Option ℚ :=
  if x = 0 then some 0 else if x = 1 then some (1 / 4) else if x = -1 then some (-1 / 4) else none

/-- θ/π of atan2 on the axes and the diagonals. -/
def atan2Half (y x : ℚ) : Option ℚ :=
  if y = 0 then some (if x < 0 then 1 else 0)
  else if x = 0 then some (if y < 0 then -1 / 2 else 1 / 2)
  else if y = x ∨ y = -x then
    some (if y < 0 then (if x < 0 then -3 / 4 else -1 / 4) else (if x < 0 then 3 / 4 else 1 / 4))
  else none

theorem arcsin_half : arcsin (1 / 2 : ℝ) = π / 6 := by
  have := pi_pos
  rw [← sin_pi_div_six]; exact arcsin_sin (by linarith) (by linarith)

theorem arcHalf_spec (acos : Bool) {x h : ℚ} (e : arcHalf acos x = some h) : arcFn acos x = h * π := by
  have ac : ∀ v : ℝ, arccos v = π / 2 - arcsin v := arccos_eq_pi_div_two_sub_arcsin
  have m : arcsin (-1 / 2 : ℝ) = -(π / 6) := by rw [neg_div, arcsin_neg, arcsin_half]
  unfold arcHalf at e
  unfold arcFn
  cases acos <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e ⊢ <;>
    split_ifs at e <;> cases e <;> subst_vars <;> push_cast <;>
    simp only [ac, arcsin_neg_one, arcsin_one, arcsin_zero, arcsin_half, m] <;> ring

theorem atanHalf_spec {x h : ℚ} (e : atanHalf x = some h) : arctan x = h * π := by
  unfold atanHalf at e
  split_ifs at e <;> cases e <;> subst_vars <;> push_cast
  · simp
  · rw [arctan_one]; ring
  · rw [arctan_neg, arctan_one]; ring

theorem atan2Half_spec {y x h : ℚ} (e : atan2Half y x = some h) : atan2R y x = h * π := by
  have π₀ := pi_pos
  unfold atan2Half at e
  by_cases hy : y = 0
  · simp only [hy, ite_true, Option.some.injEq] at e
    subst hy e
    unfold atan2R
    by_cases hx : x < 0
    · have : (x : ℝ) < 0 := by exact_mod_cast hx
      simp [hx, this, not_lt.2 this.le]
    · have : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.1 hx
      rcases this.lt_or_eq with h' | h'
      · simp [hx, h']
      · simp [hx, ← h']
  by_cases hx : x = 0
  · simp only [hy, hx, ite_false, ite_true, Option.some.injEq] at e
    subst hx e
    unfold atan2R
    by_cases s : y < 0
    · have : (y : ℝ) < 0 := by exact_mod_cast s
      simp [s, this, not_lt.2 this.le]; ring
    · have : (0 : ℝ) < y := lt_of_le_of_ne (by exact_mod_cast not_lt.1 s) (by exact_mod_cast (Ne.symm hy))
      simp [s, this]; ring
  by_cases hd : y = x ∨ y = -x
  swap
  · simp [hy, hx, hd] at e
  simp only [hy, hx, hd, ite_false, ite_true, Option.some.injEq] at e
  subst e
  have x₀ : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  unfold atan2R
  rcases hd with d | d
  · subst d
    have q : (y : ℝ) / y = 1 := div_self x₀
    by_cases s : y < 0
    · have : (y : ℝ) < 0 := by exact_mod_cast s
      simp [s, this, not_lt.2 this.le, not_le.2 this, q, arctan_one]; ring
    · have : (0 : ℝ) < y := lt_of_le_of_ne (by exact_mod_cast not_lt.1 s) (Ne.symm x₀)
      simp [s, this, q, arctan_one]; ring
  · subst d
    have q : ((-x : ℚ) : ℝ) / x = -1 := by push_cast; rw [neg_div, div_self x₀]
    by_cases s : x < 0
    · have : (x : ℝ) < 0 := by exact_mod_cast s
      have ny : ¬-x < 0 := by linarith
      have ny' : (0 : ℝ) ≤ ((-x : ℚ) : ℝ) := by push_cast; linarith
      simp only [ny, s, ite_false, ite_true, not_lt.2 this.le, this, ny', q, arctan_neg, arctan_one]; push_cast; ring
    · have : (0 : ℝ) < x := lt_of_le_of_ne (by exact_mod_cast not_lt.1 s) (Ne.symm x₀)
      have ny : -x < 0 := by
        have : (0 : ℚ) < x := by exact_mod_cast this
        linarith
      simp only [ny, s, ite_false, ite_true, this, q, arctan_neg, arctan_one]; push_cast; ring


/-! ## The values' distance from 0 -/

/-- A radian value at least 2^-(bits+2) from 0 is, in the unit, at least 2^-(W + bits + Down + 2) from it, as
d/(n·π) ≥ 2^-(Down+3). -/
theorem piArc_gap {θ : ℝ} {N D Down bits W : ℕ} (hN : 0 < N) (hD : 0 < D) (hDn : N < D * 2 ^ (Down + 1)) (hW : 3 ≤ W)
    (g : 1 / 2 ^ (bits + 2) ≤ |θ|) : 1 / 2 ^ (W + bits + Down + 2) ≤ |θ * D / (N * π)| := by
  have π₁ := pi_lt_d2; have π₀ := pi_pos
  have N₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have D₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have Dn : (N : ℝ) ≤ D * 2 ^ (Down + 1) := by exact_mod_cast hDn.le
  rw [abs_div, abs_mul, abs_of_pos D₀, abs_of_pos (by positivity : (0 : ℝ) < N * π), le_div_iff₀ (by positivity)]
  rw [show W + bits + Down + 2 = (bits + 2) + (Down + 1) + (W - 1) by omega, pow_add, pow_add]
  set A := (2 : ℝ) ^ (bits + 2)
  set P := (2 : ℝ) ^ (Down + 1)
  set Q := (2 : ℝ) ^ (W - 1)
  have Q₄ : (4 : ℝ) ≤ Q := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ Q := pow_le_pow_right₀ (by norm_num) (by omega)
  have A₀ : 0 < A := by positivity
  have P₀ : 0 < P := by positivity
  calc 1 / (A * P * Q) * (N * π) ≤ 1 / (A * P * Q) * (D * P * π) := by gcongr
    _ = 1 / A * D * (π / Q) := by field_simp
    _ ≤ 1 / A * D * 1 := by gcongr; rw [div_le_one (by linarith)]; linarith
    _ ≤ |θ| * D := by rw [mul_one]; exact mul_le_mul_of_nonneg_right g D₀.le

/-! ## The call -/

/-- The call: θ (asin, acos, atan or atan2 in radians) in the unit (n/d)·π, rounded once; exact where θ/π is `half`. -/
noncomputable def piArcCall (run : ℕ → Approx) (θ : ℝ) (half : Option ℚ) (Amp Down N D bits W : ℕ) (quick : ℕ → Quick) :
    Call where
  y := θ * D / (N * π)
  exact := half.map (fun h => h * D / N)
  steps := steps (piArcCore run Amp Down N D) quick (precisions W bits)

noncomputable def piArcFpValue (b : Build) (v : ℝ) (N D : ℕ) : ℝ := b.piArcDouble v (b.piArcConst N D)
noncomputable def piArcFpBound (b : Build) (v bound : ℝ) (N D : ℕ) : ℝ :=
  b.piArcBound bound (b.piArcConst N D) (piArcFpValue b v N D)

/-- `pi_arc_pair`: a kernel's pair and its bound in the unit. -/
noncomputable def piArcPairValue (b : Build) (v : DD ℝ) (N D : ℕ) : DD ℝ := b.ddMul v (b.ddOverPi (D : ℝ) N)
noncomputable def piArcPairBound (b : Build) (v : DD ℝ) (bound : ℝ) (N D : ℕ) : ℝ :=
  b.ddScaledBound bound (b.ddOverPi (D : ℝ) N).hi (piArcPairValue b v N D).hi

/-- What the unit asks of a double-double kernel: a normalized pair within a bound that is not next to 0. -/
structure PairResult (v : DD ℝ) (bound θ : ℝ) : Prop where
  ok : v.Ok
  least : 1 / 2 ^ 130 ≤ bound
  close : |v.val - θ| ≤ 1.2 * bound

theorem ddInputBound_low (b : Build) (rd : DdReading) {B x s : ℝ} (hs : 0 ≤ s) (hB : 1 / 2 ^ 120 ≤ B) :
    1 / 2 ^ 130 ≤ b.ddInputBound rd B x s := by
  have hη := η_le_200; have η₀ := η_pos
  have B₀ : 0 ≤ B := le_trans (by positivity) hB
  unfold Machine.ddInputBound
  split_ifs with h
  · exact le_trans (by norm_num) hB
  · have r₀ : (0 : ℝ) ≤ ((rd.rel : ℚ) : ℝ) * |x| := by
      rcases rd.rel_cases with h | h
      · rw [h]; simp
      · rw [h]; positivity
    have p := prod_nonneg b 33 (mul_nonneg (b.rnd_nonneg r₀) hs)
    have g := rnd_ge b (add_nonneg B₀ p)
    rw [U_val] at g; norm_num at g hB hη ⊢; linarith

/-- The unit's factor n/d and the bits `pi_arc_facts` gives it: d < n·2^Amp, d·2^Down < n·2^(Amp+1), n < d·2^(Down+1). -/
structure ArcUnit (Amp Down N D : ℕ) : Prop where
  n₀ : 0 < N
  d₀ : 0 < D
  n₁ : N < 2 ^ 53
  amp : D < N * 2 ^ Amp
  down : D * 2 ^ Down < N * 2 ^ (Amp + 1)
  up : N < D * 2 ^ (Down + 1)
  amp₁ : Amp ≤ 40

/-- **The double-double kernel in the unit** keeps its bound. -/
theorem piArcPair_result (b : Build) {v : DD ℝ} {bound θ : ℝ} (K : PairResult v bound θ) {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hN' : N < 2 ^ 53) (hD' : D < 2 ^ 53) : DdResult (piArcPairValue b v N D) (piArcPairBound b v bound N D) (θ * D / (N * π)) := by
  have N₁ : (N : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hN'.le
  have N₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have D₀ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have := pi_lt_d2; have := pi_pos
  rw [mul_div_assoc]
  refine ddScaled_result b K.ok K.least K.close (ddOverPi_rel b hD hD' hN hN') ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (N * π) ≤ 1 * (2 ^ 53 * 3.15) := by gcongr
    _ ≤ 1 * 2 ^ 60 := by norm_num
    _ ≤ _ := by gcongr

theorem mem_precisions_cap {W bits V : ℕ} (h : V ∈ precisions W bits) : V ≤ 4 * W ∨ V ≤ W + bits := by
  unfold precisions at h; split_ifs at h <;> simp at h <;> omega

/-- **The frame of the arcs into a unit with a factor of π**: a radian core and the kernels of both tiers, Niven's values, and
the radian gap. The tiers leave the calls where `pole` or `far` holds. -/
theorem piArc_frame {o : Out} {run : ℕ → Approx} {θ : ℝ} (R : ArcRun run θ) {half : Option ℚ}
    (hh : ∀ h, half = some h → θ = h * π) {Amp Down N D bits W : ℕ} (hu : ArcUnit Amp Down N D) (hb : bits ≤ 2048)
    (hW : 16 ≤ W) (hcap : 4 * W + Amp + Down + 4 ≤ 4096 ∧ W + bits + Amp + Down + 4 ≤ 4096)
    (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (gap : half = none → 1 / 2 ^ (bits + 2) ≤ |θ|)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (ho : dbl = true → o.Small) {v bound : Build → ℝ} {pole : Build → Prop}
    (K : dbl = true → ∀ b, ¬pole b → KernelResult (v b) (bound b) θ)
    {dd : Bool} {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin ∧ D < 2 ^ 53) {w : Build → Bool → DD ℝ}
    {wb : Build → Bool → ℝ} {far : Build → Prop} (K' : dd = true → ∀ b full, ¬far b → PairResult (w b full) (wb b full) θ)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (piArcCall run θ half Amp Down N D bits W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬pole b ∧ (b.fpDecide o (piArcFpValue b (v b) N D) (piArcFpBound b (v b) (bound b) N D)).bind
          (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬far b ∧ b.ddAnswer o false lo hi margin (piArcPairValue b (w b full) N D)
          (piArcPairBound b (w b full) (wb b full) N D) = some s))
    (b₁ b₂ : Build) :
    (piArcCall run θ half Amp Down N D bits W quick).result o fast b₁
      = (piArcCall run θ half Amp Down N D bits W quick).result o fast b₂ := by
  obtain ⟨c₁, c₂⟩ := hcap
  have core : ∀ V ∈ precisions W bits, CoreSpec (piArcCore run Amp Down N D V) (θ * D / (N * π)) (V + Down) :=
    fun V hV => piArcCore_spec R hu.n₀ hu.d₀ hu.amp hu.down hu.amp₁ (mem_precisions hW hV) (by
      rcases mem_precisions_cap hV with h | h <;> omega)
  refine pi_frame (c := piArcCall run θ half Amp Down N D bits W quick) (inRange := false) rfl
    (fun V hV => (core V hV).holds) (fun r h => ?_) hq (dbl := dbl) ho
    (value := fun b => piArcFpValue b (v b) N D) (bound := fun b => piArcFpBound b (v b) (bound b) N D)
    (pole := pole) (fun h b j np _ => piArc_kernel b (K h b np) hu.n₀ hu.d₀ hu.n₁)
    (fun h hz b j np hj => ?_) (fun h => (hdd h).1) (ddv := fun b full => piArcPairValue b (w b full) N D)
    (ddb := fun b full => piArcPairBound b (w b full) (wb b full) N D) (far := fun b _ => far b)
    (fun h b full np => ⟨piArcPair_result b (K' h b full np) hu.n₀ hu.d₀ hu.n₁ (hdd h).2, fun _ => ?_⟩) hf (by simp) b₁ b₂
  · simp only [piArcCall, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    change θ * D / (N * π) = ((a * D / N : ℚ) : ℝ)
    have N₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hu.n₀.ne'
    rw [hh a ha]; push_cast; field_simp
  · have hz' : half = none := by simpa [piArcCall] using hz
    exact pi_last (sh := Down) hW hb hf' core (piArc_gap hu.n₀ hu.d₀ hu.up (by omega) (gap hz')) b (ho h)
      (piArc_kernel b (K h b np) hu.n₀ hu.d₀ hu.n₁) hj
  · obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) hb
    have cs := core V hV
    exact pi_narrow rfl hV (by omega) hf' cs.holds cs.error
      (cs.width.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))))

/-! ## The four functions -/

/-- Tiers that leave no call. -/
theorem everywhere {A B C D : Prop} {F : Bool → Prop} (h : A ∨ (B ∧ C) ∨ (D ∧ ∃ full, F full)) :
    A ∨ (B ∧ ¬False ∧ C) ∨ (D ∧ ∃ full, ¬False ∧ F full) := by
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, full, h₂⟩
  · exact .inl h
  · exact .inr (.inl ⟨h₁, not_false, h₂⟩)
  · exact .inr (.inr ⟨h₁, full, not_false, h₂⟩)

theorem arcHalf_none (acos : Bool) {x : ℚ} (h : arcHalf acos x = none) : x ≠ 0 ∧ x ≠ 1 := by
  unfold arcHalf at h
  constructor <;> intro e <;> subst e <;> norm_num at h

/-- `ddArc_result` as the unit asks for it. -/
theorem ddArc_pair (b : Build) (size : DdAsinSize) (acos : Bool) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 1)
    {rd : DdReading} (hrd : rd.Fits x) (far : ¬ddAsinFar b x rd) (full : Bool) :
    PairResult (ddArcValue b acos x rd full) (ddArcBound b size x rd full) (arcFn acos x) := by
  have res := ddArc_result b size acos x₀ x₁ hrd far full
  obtain ⟨o, nX, -, -⟩ := ddRead_spec b hrd
  unfold ddAsinFar at far
  rw [not_not] at far
  have h₁ : |(b.ddRead (x : ℝ) rd).hi| < 1 ∨ (|(b.ddRead (x : ℝ) rd).hi| = 1 ∧ (b.ddRead (x : ℝ) rd).lo = 0) := by
    refine far.imp id (fun ⟨h, rel⟩ => ⟨h, ?_⟩)
    have ex : rd = .exact := by cases rd <;> simp_all [DdReading.rel]
    rw [ex]; rfl
  have X₁ : |(b.ddRead (x : ℝ) rd).hi| ≤ 1 := by rcases h₁ with h | ⟨h, -⟩ <;> linarith
  exact ⟨(ddArc_err b full acos o nX h₁ ((ddRead_range b hrd x₀ (x₁.trans (one_le_pow₀ (by norm_num)))).imp id (fun h => h.1))).1,
    ddInputBound_low b rd (asinSlope_facts b o.hi X₁).1 (le_trans (by norm_num) (size.ge full).2.2), res.close⟩

theorem ddAtan_pair (b : Build) (size : DdAtanSize) {x : ℚ} (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 380)
    {rd : DdReading} (hrd : rd.Fits x) (full : Bool) :
    PairResult (ddAtanValue b x rd full) (ddAtanBound b size x rd full) (arctan x) :=
  ⟨(ddAtan_err b full (ddRead_near b hrd).1 (ddRead_range b hrd x₀ x₁)).1,
    ddInputBound_low b rd zero_le_one (size.ge full).2.1, (ddAtan_result b size x₀ x₁ hrd full).close⟩

theorem ddAtan2_pair (b : Build) (size : DdAtanSize) {y x : ℚ} (y₀ : y = 0 ∨ 1 / 2 ^ 256 ≤ |(y : ℝ)|)
    (y₁ : |(y : ℝ)| ≤ 2 ^ 380) (x₀ : x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) (x₁ : |(x : ℝ)| ≤ 2 ^ 380) {ry rx : DdReading}
    (hy : ry.Fits y) (hx : rx.Fits x) (full : Bool) :
    PairResult (ddAtan2Value b y x ry rx full) (ddAtan2Bound b size ry rx full) (atan2R y x) := by
  refine ⟨(ddAtan2_err b full (ddRead_near b hy).1 (ddRead_near b hx).1 (ddRead_range b hy y₀ y₁) (ddRead_range b hx x₀ x₁)).1, ?_,
    (ddAtan2_result b size y₀ y₁ x₀ x₁ hy hx full).close⟩
  have rel : ∀ rd : DdReading, 0 ≤ ((rd.rel : ℚ) : ℝ) := fun rd => by rcases rd.rel_cases with h | h <;> rw [h] <;> positivity
  have g := (size.ge full).2.1
  have ry₀ := rel ry; have rx₀ := rel rx
  have h₀ : 0 ≤ size.Angle full + ((ry.rel + rx.rel : ℚ) : ℝ) := by push_cast; have : (0 : ℝ) < 1 / 2 ^ 120 := by positivity
                                                                    linarith
  have r := rnd_ge b h₀
  have hη := η_le_200
  unfold ddAtan2Bound
  push_cast at r h₀ ⊢
  rw [U_val] at r; norm_num at r g hη ⊢; linarith

/-- **asin (acos false) and acos (true) into a unit with a factor of π store the same result in every build**, for x in
[−1, 1] with x.den ≤ 2^bits (`input_bits`), the unit's n/d as `pi_arc_facts` takes it, and an output that holds every
angle (`fits`, where the fast tiers run, with the readings of the radian functions). -/
theorem piArcsin_determinism (acos : Bool) {o : Out} {x : ℚ} (x₁ : |(x : ℝ)| ≤ 1) {Amp Down N D bits W : ℕ}
    (hu : ArcUnit Amp Down N D) (hb : bits ≤ 2048) (hd : x.den ≤ 2 ^ bits) (hW : 16 ≤ W)
    (hcap : 4 * W + Amp + Down + 4 ≤ 4096 ∧ W + bits + Amp + Down + 4 ≤ 4096) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AsinSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdAsinSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ D < 2 ^ 53 ∧ ddRd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|))
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s
      → (∃ n, (piArcCall (arcsinCore acos x) (arcFn acos x) (arcHalf acos x) Amp Down N D bits W quick).tableEntry o n
          = some s)
      ∨ (dbl = true ∧ ¬asinPole rd (rd.double b x) ∧ (b.fpDecide o
          (piArcFpValue b (if acos then acosFpValue b size x rd else asinFpValue b size x rd) N D)
          (piArcFpBound b (if acos then acosFpValue b size x rd else asinFpValue b size x rd)
            (if acos then acosAttemptBound b size x rd else asinAttemptBound b size x rd) N D)).bind
          (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddAsinFar b x ddRd
        ∧ b.ddAnswer o false lo hi margin (piArcPairValue b (ddArcValue b acos x ddRd full) N D)
          (piArcPairBound b (ddArcValue b acos x ddRd full) (ddArcBound b ddSize x ddRd full) N D) = some s))
    (b₁ b₂ : Build) :
    (piArcCall (arcsinCore acos x) (arcFn acos x) (arcHalf acos x) Amp Down N D bits W quick).result o fast b₁
      = (piArcCall (arcsinCore acos x) (arcFn acos x) (arcHalf acos x) Amp Down N D bits W quick).result o fast b₂ := by
  refine piArc_frame (arcRun_arcsin acos x₁) (fun h e => arcHalf_spec acos e) hu hb hW hcap hf' (fun hz => ?_) hq
    (fun h => (hdbl h).1) (pole := fun b => asinPole rd (rd.double b x)) (fun h b np => ?_)
    (fun h => ⟨(hdd h).1, (hdd h).2.1⟩) (far := fun b => ddAsinFar b x ddRd)
    (fun h b full far => ddArc_pair b ddSize acos (hdd h).2.2.2 x₁ (hdd h).2.2.1 far full) hf b₁ b₂
  · obtain ⟨n₀, n₁⟩ := arcHalf_none acos hz
    unfold arcFn
    cases acos
    · exact arcsin_gap n₀ x₁ hd
    · exact arccos_gap n₁ x₁ hd
  · unfold arcFn
    cases acos
    · simpa using asin_result b size (hdbl h).2 x₁ np
    · simpa using acos_result b size (hdbl h).2 x₁ np

/-- **atan into a unit with a factor of π stores the same result in every build**, for x held as n/d with
x.den ≤ 2^bits, on the tiers of the radian function (`atan_determinism`). -/
theorem piAtan_determinism {o : Out} {x : ℚ} {n d : ℤ} (hx : (x : ℝ) = n / d) (d₀ : 0 < d) {Amp Down N D bits W : ℕ}
    (hu : ArcUnit Amp Down N D) (hb : bits ≤ 2048) (hd : x.den ≤ 2 ^ bits) (hW : 16 ≤ W)
    (hcap : 4 * W + Amp + Down + 4 ≤ 4096 ∧ W + bits + Amp + Down + 4 ≤ 4096) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AtanSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x)
    {dd : Bool} (ddSize : DdAtanSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ D < 2 ^ 53 ∧ ddRd.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|)
      ∧ |(x : ℝ)| ≤ 2 ^ 380) {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s
      → (∃ n', (piArcCall (atanCore n d) (arctan x) (atanHalf x) Amp Down N D bits W quick).tableEntry o n' = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (piArcFpValue b (atanFpValue b size x rd) N D)
          (piArcFpBound b (atanFpValue b size x rd) (atanFpBound b size x rd) N D)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o false lo hi margin (piArcPairValue b (ddAtanValue b x ddRd full) N D)
          (piArcPairBound b (ddAtanValue b x ddRd full) (ddAtanBound b ddSize x ddRd full) N D) = some s))
    (b₁ b₂ : Build) :
    (piArcCall (atanCore n d) (arctan x) (atanHalf x) Amp Down N D bits W quick).result o fast b₁
      = (piArcCall (atanCore n d) (arctan x) (atanHalf x) Amp Down N D bits W quick).result o fast b₂ := by
  have R : ArcRun (atanCore n d) (arctan x) := by rw [hx]; exact arcRun_atan d₀
  refine piArc_frame R (fun h e => atanHalf_spec e) hu hb hW hcap hf' (fun hz => ?_) hq
    (fun h => (hdbl h).1) (pole := fun _ => False) (fun h b _ => atan_result b size (hdbl h).2)
    (fun h => ⟨(hdd h).1, (hdd h).2.1⟩) (far := fun _ => False)
    (fun h b full _ => ddAtan_pair b ddSize (hdd h).2.2.2.1 (hdd h).2.2.2.2 (hdd h).2.2.1 full)
    (fun b s h => everywhere (hf b s h)) b₁ b₂
  refine arctan_gap (fun e => ?_) hd
  subst e; simp [atanHalf] at hz

/-- **atan2 into a unit with a factor of π stores the same result in every build**, for y and x held as yn/yd and
xn/xd with y.den ≤ 2^by and |x| ≤ 2^bx (by + bx: the deep step's bits), on the tiers of `atan2_determinism`. -/
theorem piAtan2_determinism {o : Out} {y x : ℚ} {yn yd xn xd : ℤ} (hy : (y : ℝ) = yn / yd) (hx : (x : ℝ) = xn / xd)
    (yd₀ : 0 < yd) (xd₀ : 0 < xd) {by' bx Amp Down N D bits W : ℕ} (hbits : by' + bx = bits)
    (hu : ArcUnit Amp Down N D) (hb : bits ≤ 2048) (hd : y.den ≤ 2 ^ by') (hm : |(x : ℝ)| ≤ 2 ^ bx) (hW : 16 ≤ W)
    (hcap : 4 * W + Amp + Down + 4 ≤ 4096 ∧ W + bits + Amp + Down + 4 ≤ 4096) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : AtanSize) {ry rx : Reading}
    (hdbl : dbl = true → o.Small ∧ ry.Fits y ∧ rx.Fits x ∧ (x = 0 ∨ 1 / 2 ^ 64 ≤ |(x : ℝ)|))
    {dd : Bool} (ddSize : DdAtanSize) {dy dx : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ D < 2 ^ 53 ∧ dy.Fits y ∧ dx.Fits x ∧ (y = 0 ∨ 1 / 2 ^ 256 ≤ |(y : ℝ)|)
      ∧ |(y : ℝ)| ≤ 2 ^ 380 ∧ (x = 0 ∨ 1 / 2 ^ 256 ≤ |(x : ℝ)|) ∧ |(x : ℝ)| ≤ 2 ^ 380)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s
      → (∃ n', (piArcCall (atan2Core yn yd xn xd) (atan2R y x) (atan2Half y x) Amp Down N D bits W quick).tableEntry o n'
          = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (piArcFpValue b (atan2FpValue b size y x ry rx) N D)
          (piArcFpBound b (atan2FpValue b size y x ry rx) (atan2FpBound b size y x ry rx) N D)).bind (o.finish false)
          = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o false lo hi margin (piArcPairValue b (ddAtan2Value b y x dy dx full) N D)
          (piArcPairBound b (ddAtan2Value b y x dy dx full) (ddAtan2Bound b ddSize dy dx full) N D) = some s))
    (b₁ b₂ : Build) :
    (piArcCall (atan2Core yn yd xn xd) (atan2R y x) (atan2Half y x) Amp Down N D bits W quick).result o fast b₁
      = (piArcCall (atan2Core yn yd xn xd) (atan2R y x) (atan2Half y x) Amp Down N D bits W quick).result o fast b₂ := by
  have R : ArcRun (atan2Core yn yd xn xd) (atan2R y x) := by rw [hy, hx]; exact arcRun_atan2 yd₀ xd₀
  refine piArc_frame R (fun h e => atan2Half_spec e) hu hb hW hcap hf' (fun hz => ?_) hq
    (fun h => (hdbl h).1) (pole := fun _ => False)
    (fun h b _ => atan2_result b size (hdbl h).2.1 (hdbl h).2.2.1 (hdbl h).2.2.2)
    (fun h => ⟨(hdd h).1, (hdd h).2.1⟩) (far := fun _ => False)
    (fun h b full _ => by
      obtain ⟨-, -, f₁, f₂, f₃, f₄, f₅, f₆⟩ := hdd h
      exact ddAtan2_pair b ddSize f₃ f₄ f₅ f₆ f₁ f₂ full) (fun b s h => everywhere (hf b s h)) b₁ b₂
  rw [← hbits]
  refine atan2_gap (fun ⟨e, _⟩ => ?_) hd hm
  subst e; simp [atan2Half] at hz

end Libq
