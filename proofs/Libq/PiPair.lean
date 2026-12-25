module

public import Libq.PiCore

/-!
# π as a pair of doubles, and the constants made of it

The double-double tier of the functions across π (`units/math.hpp`): π from the table, and the constants π/B, 1/(π·B) and
D/(N·π) that the code computes from it. Then a kernel's pair times such a constant, within the bound the code gives it.
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def ddPi : DD α := b.ofFixed (piQ 136) 136
/-- D/(N·π) for doubles N and D: `pi_arc_scale`, and with D = 1 the constant of `value_cast` to a unit without π. -/
def ddOverPi (D N : α) : DD α := b.ddDiv ⟨D, 0⟩ (b.ddMulOne b.ddPi N)
/-- `value_cast`'s double-double tier: the constant π/B or 1/(π·B), the value (j·A)·c, and its bound. -/
def piCastPairConst (up : Bool) (B : α) : DD α := if up then b.ddDiv b.ddPi ⟨B, 0⟩ else b.ddOverPi 1 B
def piCastPair (up : Bool) (ja B : α) : DD α := b.ddMulOne (b.piCastPairConst up B) ja
def piCastPairBound (v : α) : α := b.rnd (1 / 2 ^ 100 * |v|)
/-- `pi_arc_pair`'s value v·c and its bound `bound·c·(1 + 2^-50) + 2^-100·|y|`. -/
def ddScaledBound (bound c y : α) : α :=
  b.rnd (b.prod 111 (b.rnd (bound * c)) (1 + 1 / 2 ^ 50) + b.prod 112 (1 / 2 ^ 100) |y|)

end Machine

theorem ddPi_err (b : Build) : b.ddPi.Ok ∧ |b.ddPi.val - π| ≤ 6.4 / 2 ^ 106 ∧ 3.13 ≤ |b.ddPi.hi| ∧ |b.ddPi.hi| ≤ 3.16 := by
  have hU := U_val
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  obtain ⟨p₁, p₂⟩ := ofFixed_err b (piQ 136) (S := 136) (by norm_num)
  have pq : |(piQ 136 : ℝ) / 2 ^ 136 - π| ≤ 1 / 2 ^ 136 := by
    have h := piQ_err 136
    have e : (piQ 136 : ℝ) / 2 ^ 136 - π = ((piQ 136 : ℝ) - π * 2 ^ 136) / 2 ^ 136 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 136)]
    gcongr
  change b.ddPi.Ok at p₁
  change |b.ddPi.val - _| ≤ _ at p₂
  set P := b.ddPi
  have q₁ : |(piQ 136 : ℝ) / 2 ^ 136| ≤ 3.15 := by
    have := abs_sub_abs_le_abs_sub ((piQ 136 : ℝ) / 2 ^ 136) π
    rw [abs_of_pos pi_pos] at this
    have : (1 : ℝ) / 2 ^ 136 ≤ 1 / 2 ^ 20 := by norm_num
    linarith
  have P₁ : |P.val - π| ≤ 6.4 / 2 ^ 106 := by
    have t : |P.val - π| ≤ |P.val - (piQ 136 : ℝ) / 2 ^ 136| + |(piQ 136 : ℝ) / 2 ^ 136 - π| := by
      calc _ = |(P.val - (piQ 136 : ℝ) / 2 ^ 136) + ((piQ 136 : ℝ) / 2 ^ 136 - π)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have : (1 : ℝ) / 2 ^ 105 * |(piQ 136 : ℝ) / 2 ^ 136| ≤ 1 / 2 ^ 105 * 3.15 := by gcongr
    norm_num at *; linarith
  have Pv : |P.val| ≤ 3.15 ∧ 3.14 ≤ |P.val| := by
    have h₁ := abs_sub_abs_le_abs_sub P.val π
    have h₂ := abs_sub_abs_le_abs_sub π P.val
    rw [abs_sub_comm π] at h₂
    rw [abs_of_pos pi_pos] at h₁ h₂
    have : (6.4 : ℝ) / 2 ^ 106 ≤ 1 / 2 ^ 20 := by norm_num
    constructor <;> linarith
  have h₁ := p₁.hi_le
  have h₂ := p₁.val_le
  rw [hU] at h₁ h₂; obtain ⟨h₃, h₄⟩ := Pv
  have := abs_nonneg P.hi
  refine ⟨p₁, P₁, ?_, ?_⟩ <;> norm_num at h₁ h₂ ⊢ <;> linarith

theorem ddPi_rel (b : Build) : RelDD b.ddPi π 2.04 := by
  obtain ⟨h₁, h₂, -, -⟩ := ddPi_err b
  refine ⟨h₁, pi_pos, h₂.trans ?_⟩
  rw [UU_val]
  have := pi_gt_d4
  norm_num at this ⊢; linarith

namespace RelDD
variable {x z : DD ℝ} {y w k j : ℝ}

theorem of_double (h : IsDouble y) (h₀ : 0 < y) : RelDD ⟨y, 0⟩ y 0 := ⟨.of h, h₀, by simp [DD.val]⟩

theorem mulOne (b : Build) (h : RelDD x y k) (hk : k ≤ 1000) (hd : IsDouble w) (w₀ : 0 < w) (big : 1 / 2 ^ 250 ≤ y * w) :
    RelDD (b.ddMulOne x w) (y * w) (k + 3.02) := by
  have hη := η_pos
  obtain ⟨-, -, v₃, v₄⟩ := h.bounds hk
  have hy := h.pos
  obtain ⟨c₁, c₂⟩ := b.ddMulOne_err h.ok hd
  rw [abs_of_pos (by linarith : 0 < x.hi), abs_of_pos w₀] at c₂
  have U₀ : 0 < U * U := mul_pos U_pos U_pos
  have e₁ : 3.01 * (U * U) * (x.hi * w) ≤ 3.01 * (U * U) * (1.0000002 * y * w) := by gcongr
  have e₂ : |x.val * w - y * w| ≤ k * (U * U) * (y * w) := by
    rw [← sub_mul, abs_mul, abs_of_pos w₀]
    calc _ ≤ k * (U * U) * y * w := by gcongr; exact h.err
      _ = _ := by ring
  have e₃ : 4 * η ≤ 0.001 * (U * U) * (y * w) := by
    have h₁ : η ≤ 1e-12 * (U * U) * (y * w) := by
      have t : 1000 * η ≤ 1 / 2 ^ 500 := tiny_η
      have s : (1 : ℝ) / 2 ^ 500 ≤ 1e-12 * (1 / 2 ^ 106) * (1 / 2 ^ 250) := by
        rw [show (2 : ℝ) ^ 500 = 2 ^ 144 * (2 ^ 106 * 2 ^ 250) by rw [← pow_add, ← pow_add]]
        have : (1 : ℝ) / 2 ^ 144 ≤ 1e-12 := by norm_num
        calc (1 : ℝ) / (2 ^ 144 * (2 ^ 106 * 2 ^ 250)) = 1 / 2 ^ 144 * (1 / 2 ^ 106 * (1 / 2 ^ 250)) := by field_simp
          _ ≤ 1e-12 * (1 / 2 ^ 106 * (1 / 2 ^ 250)) := by gcongr
          _ = _ := by ring
      rw [UU_val]
      calc η ≤ 1000 * η := le_mul_of_one_le_left hη.le (by norm_num)
        _ ≤ 1e-12 * (1 / 2 ^ 106) * (1 / 2 ^ 250) := t.trans s
        _ ≤ _ := by gcongr
    have : 0 ≤ U * U * (y * w) := by positivity
    linarith
  refine ⟨c₁, by positivity, ?_⟩
  calc _ = |((b.ddMulOne x w).val - x.val * w) + (x.val * w - y * w)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      have : 0 ≤ U * U * (y * w) := by positivity
      linarith

theorem div (b : Build) (h : RelDD x y k) (h' : RelDD z w j) (hk : k ≤ 1000) (hj : j ≤ 1000)
    (y₀ : 1 / 2 ^ 250 ≤ y) (w₀ : 1 / 2 ^ 250 ≤ w) (w₁ : w ≤ 2 ^ 250) : RelDD (b.ddDiv x z) (y / w) (k + j + 21.6) := by
  have U₀ : 0 < U * U := mul_pos U_pos U_pos
  obtain ⟨v₁, v₂, v₃, v₄⟩ := h.bounds hk
  obtain ⟨u₁, u₂, u₃, u₄⟩ := h'.bounds hj
  have hy := h.pos; have hw := h'.pos
  have low : ∀ {t s : ℝ}, 1 / 2 ^ 250 ≤ t → 0.9999998 * t ≤ s → (2 : ℝ) ^ (-400 : ℤ) ≤ |s| := fun {t s} ht hs => by
    have h₁ : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 2 ^ 251 := by
      rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h₂ : (1 : ℝ) / 2 ^ 251 = 1 / 2 * (1 / 2 ^ 250) := by rw [show 251 = 250 + 1 by norm_num, pow_succ]; field_simp
    have h₃ : (0 : ℝ) < 1 / 2 ^ 250 := by positivity
    rw [h₂] at h₁
    exact h₁.trans (le_trans (by linarith) (le_abs_self _))
  have top : |z.hi| ≤ (2 : ℝ) ^ (400 : ℤ) := by
    rw [abs_of_pos (by linarith)]
    have h₁ : (2 : ℝ) ^ 251 ≤ 2 ^ (400 : ℤ) := by
      rw [show (400 : ℤ) = ((400 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h₂ : (2 : ℝ) ^ 251 = 2 * 2 ^ 250 := by rw [show 251 = 250 + 1 by norm_num, pow_succ]; ring
    have h₃ : z.hi ≤ 2 * 2 ^ 250 := by linarith
    exact (h₃.trans h₂.symm.le).trans h₁
  obtain ⟨c₁, c₂⟩ := b.ddDiv_err h.ok h'.ok (.inr (low y₀ v₃)) (low w₀ u₃) top
  rw [abs_of_pos (by linarith : 0 < x.hi)] at c₂
  have zv : 0 < z.val := by linarith
  set q := b.ddDiv x z
  -- against w: (q − y/w)·z = (q·z − x) + (x − y) − (y/w)·(z − w)
  have e : (q.val - y / w) * z.val = (q.val * z.val - x.val) + (x.val - y) - y / w * (z.val - w) := by field_simp; ring
  have r₀ : 0 < y / w := by positivity
  have s₁ : |y / w * (z.val - w)| ≤ j * (U * U) * y := by
    rw [abs_mul, abs_of_pos r₀]
    calc _ ≤ y / w * (j * (U * U) * w) := by gcongr; exact h'.err
      _ = _ := by field_simp
  have s₂ : 21.5 * (U * U) * x.hi ≤ 21.5 * (U * U) * (1.0000002 * y) := by gcongr
  have k₀ := h.nonneg; have j₀ := h'.nonneg
  have total : |(q.val - y / w) * z.val| ≤ (k + j + 21.51) * (U * U) * y := by
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have := h.err
    have : 0 ≤ U * U * y := by positivity
    linarith
  rw [abs_mul, abs_of_pos zv] at total
  refine ⟨c₁, r₀, ?_⟩
  refine le_of_mul_le_mul_right ?_ zv
  refine total.trans ?_
  have : (k + j + 21.51) * (U * U) * y ≤ (k + j + 21.6) * (U * U) * (y / w) * (0.99999999 * w) := by
    rw [show (k + j + 21.6) * (U * U) * (y / w) * (0.99999999 * w) = 0.99999999 * (k + j + 21.6) * (U * U * y) by field_simp,
      show (k + j + 21.51) * (U * U) * y = (k + j + 21.51) * (U * U * y) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact this.trans (mul_le_mul_of_nonneg_left u₁ (by positivity))

end RelDD

/-- A natural number below 2^53. -/
theorem isDouble_natCast {n : ℕ} (h : n < 2 ^ 53) : IsDouble (n : ℝ) := by
  have := isDouble_int (n := (n : ℤ)) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h.le)
  exact_mod_cast this

/-- D/(N·π) as the code computes it. -/
theorem ddOverPi_rel (b : Build) {D N : ℕ} (hD : 0 < D) (hD' : D < 2 ^ 53) (hN : 0 < N) (hN' : N < 2 ^ 53) :
    RelDD (b.ddOverPi (D : ℝ) N) (D / (N * π)) 26.7 := by
  have N₀ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have D₀ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have N₁ : (N : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hN'.le
  have π₁ := pi_gt_three; have π₂ := pi_lt_d2
  have t : (1 : ℝ) / 2 ^ 250 ≤ 1 := by norm_num
  have m := (ddPi_rel b).mulOne b (by norm_num) (isDouble_natCast hN') (by linarith) (by nlinarith)
  have q := (RelDD.of_double (isDouble_natCast hD') (by linarith)).div b m (by norm_num) (by norm_num) (by linarith) (by nlinarith)
    (by
      calc π * (N : ℝ) ≤ 3.15 * 2 ^ 53 := by gcongr
        _ ≤ _ := by norm_num)
  rw [mul_comm] at q
  exact q.mono (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **value_cast's double-double tier**: (j·A)·c within 2^-100·|v| of t·π^±1, t = j·A/B, for j·A an integer below 2^53 and
0 < B < 2^52. -/
theorem piCastPair_result (b : Build) (up : Bool) {ja : ℤ} {B : ℕ} (hja' : |ja| < 2 ^ 53) (hB : 0 < B) (hB' : B < 2 ^ 52) :
    DdResult (b.piCastPair up ja B) (b.piCastPairBound (b.piCastPair up ja B).hi) (piScaleValue up (ja / B)) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have B₀ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have B₁ : (B : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hB'.le
  have Bd : IsDouble (B : ℝ) := isDouble_natCast (hB'.trans (by norm_num))
  have π₁ := pi_gt_three; have π₂ := pi_lt_d2
  have t : (1 : ℝ) / 2 ^ 250 ≤ 1 := by norm_num
  -- the constant
  obtain ⟨ct, hc, c₀, ev⟩ : ∃ ct : ℝ, RelDD (b.piCastPairConst up (B : ℝ)) ct 26.7 ∧ 1 / 2 ^ 60 ≤ ct
      ∧ piScaleValue up ((ja : ℝ) / B) = ct * ja := by
    unfold Machine.piCastPairConst piScaleValue
    cases up
    · have h := ddOverPi_rel b (D := 1) (N := B) one_pos (by norm_num) hB (hB'.trans (by norm_num))
      refine ⟨1 / (B * π), by simpa using h, ?_, by simp only [Bool.false_eq_true, ite_false]; field_simp⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (B * π) ≤ 1 * (2 ^ 52 * 3.15) := by gcongr
        _ ≤ _ := by norm_num
    · have h := (ddPi_rel b).div b (RelDD.of_double Bd (by linarith)) (by norm_num) (by norm_num) (by linarith) (by linarith)
        (B₁.trans (by norm_num))
      refine ⟨π / B, by simpa using h.mono (by norm_num), ?_, by simp only [ite_true]; field_simp⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (B : ℝ) ≤ 1 * 2 ^ 52 := by gcongr
        _ ≤ _ := by nlinarith
  have jd : IsDouble (ja : ℝ) := isDouble_int hja'.le
  obtain ⟨m₁, m₂⟩ := b.ddMulOne_err hc.ok jd
  change (b.piCastPair up ja B).Ok at m₁
  change |(b.piCastPair up ja B).val - _| ≤ _ at m₂
  rw [ev]
  unfold Machine.piCastPairBound
  rcases eq_or_ne ja 0 with h0 | hja
  · -- 0 exactly
    have z := b.rnd_zero
    have v0 : b.piCastPair up ja B = ⟨0, 0⟩ := by
      rw [h0]; simp [Machine.piCastPair, Machine.ddMulOne, Machine.twoProd, Machine.fastTwoSum, Machine.prod, z]
    rw [v0, h0]
    refine ⟨.inl (.of (by simpa using isDouble_zero)), b.rnd_nonneg (by positivity), ?_⟩
    simp [DD.val, z]
  obtain ⟨u₁, u₂, u₃, u₄⟩ := hc.bounds (by norm_num)
  have ct₀ := hc.pos
  have j₁ : (1 : ℝ) ≤ |(ja : ℝ)| := by exact_mod_cast Int.one_le_abs hja
  set c := b.piCastPairConst up (B : ℝ)
  set v := b.piCastPair up ja B
  rw [abs_of_pos (by linarith : 0 < c.hi)] at m₂
  set Y := ct * |(ja : ℝ)| with hY
  have Y₁ : 1 / 2 ^ 60 ≤ Y := by rw [hY]; nlinarith
  have small : η ≤ 1e-6 * (U * U * Y) := by
    have t' : 1000 * η ≤ 1 / 2 ^ 254 :=
      tiny_η.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [UU_val]; norm_num at t' Y₁ ⊢; linarith
  have e₁ : 3.01 * (U * U) * (c.hi * |(ja : ℝ)|) ≤ 3.02 * (U * U * Y) := by
    calc _ ≤ 3.01 * (U * U) * (1.0000002 * ct * |(ja : ℝ)|) := by gcongr
      _ = 3.01 * 1.0000002 * (U * U * Y) := by rw [hY]; ring
      _ ≤ _ := by gcongr; norm_num
  have e₂ : |c.val * ja - ct * ja| ≤ 26.7 * (U * U * Y) := by
    rw [← sub_mul, abs_mul]
    calc _ ≤ 26.7 * (U * U) * ct * |(ja : ℝ)| := by gcongr; exact hc.err
      _ = _ := by rw [hY]; ring
  have P₀ : 0 ≤ U * U * Y := by positivity
  have total : |v.val - ct * ja| ≤ 29.8 * (U * U * Y) := by
    calc |v.val - ct * ja| = |(v.val - c.val * ja) + (c.val * ja - ct * ja)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have back : Y ≤ 1.0001 * |v.hi| := by
    have h₁ : |ct * ja| ≤ |v.val| + |v.val - ct * ja| := by
      calc |ct * ja| = |v.val - (v.val - ct * ja)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos ct₀] at h₁
    have h₂ := m₁.val_le
    rw [hU] at *; norm_num at *; linarith
  have r := rnd_ge b (by positivity : 0 ≤ 1 / 2 ^ 100 * |v.hi|)
  have e₃ : (1 / 2 ^ 100 : ℝ) * |v.hi| = 64 * (U * U * |v.hi|) := by rw [UU_val]; ring
  have back' : U * U * Y ≤ 1.0001 * (U * U * |v.hi|) := by
    calc _ ≤ U * U * (1.0001 * |v.hi|) := by gcongr
      _ = _ := by ring
  refine ⟨.inl m₁, b.rnd_nonneg (by positivity), total.trans ?_⟩
  rw [e₃] at r ⊢
  generalize U * U * |v.hi| = Z at *
  rw [hU] at r; norm_num at r ⊢; linarith

/-- **A kernel's pair times a constant**: v within its bound of θ, and c within 27·U² of ct > 0. -/
theorem ddScaled_result (b : Build) {v c : DD ℝ} {bound θ ct : ℝ} (hv : v.Ok) (b₀ : 1 / 2 ^ 130 ≤ bound)
    (hθ : |v.val - θ| ≤ 1.2 * bound) (hc : RelDD c ct 26.7) (c₀ : 1 / 2 ^ 60 ≤ ct) :
    DdResult (b.ddMul v c) (b.ddScaledBound bound c.hi (b.ddMul v c).hi) (θ * ct) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  obtain ⟨u₁, u₂, u₃, u₄⟩ := hc.bounds (by norm_num)
  have ct₀ := hc.pos
  have ch₀ : 0 < c.hi := by linarith
  have B₀ : 0 < bound := lt_of_lt_of_le (by positivity) b₀
  obtain ⟨m₁, m₂⟩ := b.ddMul_err hv hc.ok
  rw [abs_of_pos ch₀] at m₂
  set y := b.ddMul v c
  -- the size of the least doubles
  have small : η ≤ 1e-6 * (U * (bound * ct)) := by
    have t' : 1000 * η ≤ 1 / 2 ^ 254 :=
      tiny_η.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have r : (1 : ℝ) / 2 ^ 130 * (1 / 2 ^ 60) ≤ bound * ct := by gcongr
    rw [hU]; norm_num at t' r ⊢; linarith
  -- everything against v·ct and bound·ct
  have Vc : |v.hi| * c.hi ≤ 1.0000003 * (|θ| * ct + 1.2 * (bound * ct)) := by
    have h₁ : |v.val| ≤ |θ| + 1.2 * bound := by
      calc |v.val| = |θ + (v.val - θ)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have h₂ := hv.hi_le
    have h₃ : |v.hi| ≤ (1 + 2 * U) * (|θ| + 1.2 * bound) := h₂.trans (by gcongr)
    calc |v.hi| * c.hi ≤ (1 + 2 * U) * (|θ| + 1.2 * bound) * (1.0000002 * ct) := by gcongr
      _ = (1 + 2 * U) * 1.0000002 * (|θ| * ct + 1.2 * (bound * ct)) := by ring
      _ ≤ _ := by gcongr; rw [hU]; norm_num
  have t₁ : |v.val * c.val - θ * c.val| ≤ 1.2 * (bound * c.val) := by
    rw [← sub_mul, abs_mul, abs_of_pos (by linarith : 0 < c.val)]
    calc _ ≤ 1.2 * bound * c.val := by gcongr; linarith
      _ = _ := by ring
  have cl : c.val ≤ (1 + U) * c.hi := by
    have := hc.ok.val_le
    rw [abs_of_pos ch₀, abs_of_pos (by linarith : 0 < c.val)] at this; exact this
  have t₂ : |θ * c.val - θ * ct| ≤ 26.7 * (U * U) * (|θ| * ct) := by
    rw [← mul_sub, abs_mul]
    calc _ ≤ |θ| * (26.7 * (U * U) * ct) := by gcongr; exact hc.err
      _ = _ := by ring
  have total : |y.val - θ * ct| ≤ 8.03 * (U * U) * (|θ| * ct + 1.2 * (bound * ct)) + 8 * η + 1.2 * (bound * ((1 + U) * c.hi))
      + 26.7 * (U * U) * (|θ| * ct) := by
    calc |y.val - θ * ct| = |(y.val - v.val * c.val) + (v.val * c.val - θ * c.val) + (θ * c.val - θ * ct)| := by congr 1; ring
      _ ≤ _ := abs_add_three _ _ _
      _ ≤ (8.02 * (U * U) * (1.0000003 * (|θ| * ct + 1.2 * (bound * ct))) + 8 * η) + 1.2 * (bound * ((1 + U) * c.hi))
          + 26.7 * (U * U) * (|θ| * ct) := by
        have h₁ : 8.02 * (U * U) * (|v.hi| * c.hi) ≤ 8.02 * (U * U) * (1.0000003 * (|θ| * ct + 1.2 * (bound * ct))) := by gcongr
        have h₂ : 1.2 * (bound * c.val) ≤ 1.2 * (bound * ((1 + U) * c.hi)) := by gcongr
        linarith
      _ ≤ _ := by
        have : 0 ≤ U * U * (|θ| * ct + 1.2 * (bound * ct)) := by positivity
        linarith
  -- |θ|·ct by the product's high part
  have back : |θ| * ct ≤ 1.0001 * |y.hi| + 1.3 * (bound * ct) := by
    have h₁ : |θ * ct| ≤ |y.val| + |y.val - θ * ct| := by
      calc |θ * ct| = |y.val - (y.val - θ * ct)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos ct₀] at h₁
    have h₂ := m₁.val_le
    have h₃ : bound * c.hi ≤ 1.0000002 * (bound * ct) := by
      calc _ ≤ bound * (1.0000002 * ct) := by gcongr
        _ = _ := by ring
    have h₄ : 0 ≤ |θ| * ct := by positivity
    have h₅ : 0 ≤ bound * ct := by positivity
    rw [hU] at *; norm_num at *; linarith
  -- the code's bound from below
  have Bc₀ : 0 ≤ bound * c.hi := by positivity
  have q₀ := b.rnd_nonneg Bc₀
  have q₁ := rnd_ge b Bc₀
  set q := b.rnd (bound * c.hi)
  have K₀ : (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 := by norm_num
  have p₁ := prod_ge b 111 q₀ K₀
  have y₀ := abs_nonneg y.hi
  have p₂ := prod_ge b 112 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 100) y₀
  have p₁' : 0 ≤ b.prod 111 q (1 + 1 / 2 ^ 50) := prod_nonneg b 111 (mul_nonneg q₀ K₀)
  have p₂' : 0 ≤ b.prod 112 (1 / 2 ^ 100) |y.hi| := prod_nonneg b 112 (by positivity)
  have s₁ := rnd_ge b (add_nonneg p₁' p₂')
  have s₀ := b.rnd_nonneg (add_nonneg p₁' p₂')
  change 0 ≤ b.ddScaledBound bound c.hi y.hi at s₀
  change _ ≤ b.ddScaledBound bound c.hi y.hi at s₁
  set S := b.ddScaledBound bound c.hi y.hi
  have ctc : bound * ct ≤ 1.0000003 * (bound * c.hi) := by
    calc bound * ct ≤ bound * (1.0000003 * c.hi) := by gcongr; linarith
      _ = _ := by ring
  have e₁ : (1 / 2 ^ 100 : ℝ) * |y.hi| = 64 * (U * U * |y.hi|) := by rw [UU_val]; ring
  rw [e₁] at p₂
  have UY : 0 ≤ U * U * |y.hi| := by positivity
  have back' : U * U * (|θ| * ct) ≤ U * U * (1.0001 * |y.hi| + 1.3 * (bound * ct)) := by gcongr
  have low : bound * c.hi * (1 + 4.9 * U) + 63.9 * (U * U * |y.hi|) - 4 * η ≤ S := by
    generalize U * U * |y.hi| = Z at *
    generalize bound * c.hi = X at *
    rw [hU] at *; norm_num at *; nlinarith
  refine ⟨m₁, s₀, total.trans ?_⟩
  have Uc : U * U * (bound * ct) ≤ 1e-9 * (U * (bound * c.hi)) := by
    have : U * (bound * ct) ≤ U * (1.0000003 * (bound * c.hi)) := by gcongr
    have h : U * (U * (bound * ct)) ≤ 1e-10 * (U * (1.0000003 * (bound * c.hi))) :=
      mul_le_mul (by rw [hU]; norm_num) this (by positivity) (by norm_num)
    have : 0 ≤ U * (bound * c.hi) := by positivity
    linarith
  have Ub : U * (bound * ct) ≤ 1.0000003 * (U * (bound * c.hi)) := by
    calc _ ≤ U * (1.0000003 * (bound * c.hi)) := by gcongr
      _ = _ := by ring
  have X₀ : 0 ≤ U * (bound * c.hi) := by positivity
  have x₁ : bound * c.hi * (1 + 4.9 * U) = bound * c.hi + 4.9 * (U * (bound * c.hi)) := by ring
  have x₂ : 1.2 * (bound * ((1 + U) * c.hi)) = 1.2 * (bound * c.hi) + 1.2 * (U * (bound * c.hi)) := by ring
  rw [x₁] at low
  rw [x₂]
  linarith

end Libq
