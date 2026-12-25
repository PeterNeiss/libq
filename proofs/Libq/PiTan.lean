module

public import Libq.PiTrig
public import Libq.TanDD

/-!
# tan of an angle with a factor of π

`pi_tan`: the double tier reduces t = j·A/B half turns exactly as `pi_trig` does (k quarter turns, r within 3·U·|r| of the
reduced angle), then takes s/c for an even k and −c/s for an odd one from the radian tan's polynomials; its bound adds
2^-50·|t| for the reduction. The double-double tier takes the same quotient from the radian kernels' pairs. The integer path is `pi_tan_core`, exact where Niven's theorem allows: 0 and ±1. Over the
angle's grid the lattice keeps 2^-KMax from every pole (`pi_tan_facts`), so |tan| ≤ 2^(KMax-1) and cos is resolved.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `pi_tan_double` at k quarter turns and the rest rem: s/c, or −c/s for an odd k; where it answers `false` (the pole
sin r = 0 of an odd k); its bound `(TanRel + 2^-50)·|t| + tiny`. -/
def piTanDouble (NS NC : ℕ) (k rem : ℤ) (B : α) : α :=
  let r := b.piTrigR rem B
  let s := b.sinPoly NS r
  let c := b.cosPoly NC r
  if k % 2 = 1 then b.rnd (-c / s) else b.rnd (s / c)
def piTanPole (NS : ℕ) (k rem : ℤ) (B : α) : Prop := k % 2 = 1 ∧ b.sinPoly NS (b.piTrigR rem B) = 0
def piTanBound (Rel t : α) : α := b.rnd (b.prod 97 (b.rnd (Rel + 1 / 2 ^ 50)) |t| + 1 / 2 ^ 500)

end Machine

theorem piTanBound_ge (b : Build) {Rel t : ℝ} (hR : 0 ≤ Rel) :
    2 ^ (-500 : ℤ) ≤ b.piTanBound Rel t ∧ 0.999 * ((Rel + 1 / 2 ^ 50) * |t|) ≤ b.piTanBound Rel t := by
  have hU := U_val; have hη := η_pos
  have ηs : η ≤ 1e-12 * (U * U) := η_le_UU
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have X₀ : 0 ≤ Rel + 1 / 2 ^ 50 := by positivity
  have X₁ : 1 / 2 ^ 50 ≤ Rel + 1 / 2 ^ 50 := by linarith
  have c₁ := rnd_ge b X₀
  have c₂ := b.rnd_nonneg X₀
  unfold Machine.piTanBound
  rw [e]
  generalize Rel + 1 / 2 ^ 50 = X at *
  generalize b.rnd X = c at *
  have cX : 0.9999 * X ≤ c := by rw [hU] at c₁ ηs; norm_num at X₁ ηs ⊢; nlinarith
  have t₀ := abs_nonneg t
  have ct : 0.9999 * (X * |t|) ≤ c * |t| := by
    calc _ = (0.9999 * X) * |t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cX t₀
  have Xt : 0 ≤ X * |t| := mul_nonneg (by linarith) t₀
  have p₁ := prod_ge b 97 c₂ t₀
  have p₀ : 0 ≤ b.prod 97 c |t| := by
    unfold Machine.prod; split_ifs
    · exact mul_nonneg c₂ t₀
    · exact b.rnd_nonneg (mul_nonneg c₂ t₀)
  generalize b.prod 97 c |t| = P at *
  generalize c * |t| = C at *
  generalize X * |t| = Y at *
  have τ₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have s₁ := rnd_ge b (by linarith : 0 ≤ P + 2 ^ (-500 : ℤ))
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · generalize (2 : ℝ) ^ (-500 : ℤ) = τ at *
    rw [hU] at p₁ s₁
    nlinarith

set_option maxHeartbeats 4000000 in
/-- **tan on the double tier** of t = j·A/B half turns, for 0 < B < 2^52, where the code does not stop at a pole of its
quotient: within `pi_tan_double`'s bound, which is at least 2^-51·|tan|; the angle is no pole. -/
theorem piTan_kernel (b : Build) (size : TanSize) (ja : ℤ) {B : ℕ} (hB : 0 < B) (hB' : B < 2 ^ 52)
    (np : ¬b.piTanPole size.NS (piQuarter ja B).1 (piQuarter ja B).2 B) :
    cos (π * (ja / B)) ≠ 0
      ∧ KernelResult (b.piTanDouble size.NS size.NC (piQuarter ja B).1 (piQuarter ja B).2 B)
        (b.piTanBound size.Rel (b.piTanDouble size.NS size.NC (piQuarter ja B).1 (piQuarter ja B).2 B))
        (tan (π * (ja / B)))
      ∧ |tan (π * (ja / B))|
        ≤ 2 ^ 51 * b.piTanBound size.Rel (b.piTanDouble size.NS size.NC (piQuarter ja B).1 (piQuarter ja B).2 B) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  obtain ⟨e2, rb⟩ := piQuarter_spec ja hB
  obtain ⟨d, r₁⟩ := piTrigR_err b hB hB' rb
  set k := (piQuarter ja B).1
  set rem := (piQuarter ja B).2
  set r := b.piTrigR rem B with hr
  have B₀ : (0 : ℝ) < B := by exact_mod_cast hB
  set ρ := π * rem / (2 * B) with hρ
  have eY : π * (ja / B : ℝ) = ρ + k * (π / 2) := by
    have h2 : (2 * ja : ℝ) = k * B + rem := by exact_mod_cast e2
    have : (ja : ℝ) = (k * B + rem) / 2 := by linarith
    rw [this, hρ]; field_simp; ring
  -- the constants
  set α : ℝ := ((sinPolyErr size.NS / sinMin + u : ℚ) : ℝ) * 1.002 with hα
  set β : ℝ := ((cosPolyErr size.NC / cosMin : ℚ) : ℝ) with hβ
  have sm : (0.89 : ℚ) ≤ sinMin ∧ (0.7 : ℚ) ≤ cosMin := by constructor <;> decide +kernel
  have eS := sinPolyErr_le size.hS.1 size.hS.2
  have eC := cosPolyErr_le size.hC.1 size.hC.2
  have u₀ : (0 : ℚ) < u := by unfold u; norm_num
  have α₀ : 0 ≤ α := by
    have : (0 : ℚ) ≤ sinPolyErr size.NS / sinMin + u := by
      have := div_nonneg eS.1 (by linarith [sm.1] : (0 : ℚ) ≤ sinMin); linarith
    have : (0 : ℝ) ≤ ((sinPolyErr size.NS / sinMin + u : ℚ) : ℝ) := by exact_mod_cast this
    rw [hα]; linarith
  have β₀ : 0 ≤ β := by
    have : (0 : ℚ) ≤ cosPolyErr size.NC / cosMin := div_nonneg eC.1 (by linarith [sm.2])
    rw [hβ]; exact_mod_cast this
  have α₁ : α ≤ 0.0012 := by
    have : sinPolyErr size.NS / sinMin + u ≤ 0.0011 := by
      have : sinPolyErr size.NS / sinMin ≤ 0.0010999 := by
        rw [div_le_iff₀ (by linarith [sm.1])]; linarith [sm.1, eS.2]
      have : u ≤ 0.0000001 := by unfold u; norm_num
      linarith
    have : ((sinPolyErr size.NS / sinMin + u : ℚ) : ℝ) ≤ ((0.0011 : ℚ) : ℝ) := by exact_mod_cast this
    rw [hα]; norm_num at this ⊢; linarith
  have β₁ : β ≤ 0.0014 := by
    have : cosPolyErr size.NC / cosMin ≤ 0.0014 := by rw [div_le_iff₀ (by linarith [sm.2])]; linarith [sm.2, eC.2]
    have : ((cosPolyErr size.NC / cosMin : ℚ) : ℝ) ≤ ((0.0014 : ℚ) : ℝ) := by exact_mod_cast this
    rw [hβ]; norm_num at this ⊢; exact this
  have R : ((tanRel size.NS size.NC : ℚ) : ℝ) = α / 1.002 + β + 2.571 * U := by
    rw [tanRel, hα, hβ]; push_cast; rw [u_cast]; ring
  have s₁ := sinPoly_rel b size.hS r₁
  obtain ⟨c₁, c₂⟩ := cosPoly_rel b size.hC r₁
  rw [← hα] at s₁
  rw [← hβ] at c₁
  have slope := rest_slope r₁
  -- y is the angle whose tan the polynomials give
  set y : ℝ := r + k * (π / 2) with hy
  obtain ⟨q₁, q₂⟩ := tan_quadrant r k
  set t := b.piTanDouble size.NS size.NC k rem B with ht
  have value : cos y ≠ 0 ∧ |r| * (1 + tan y ^ 2) ≤ 1.5711 * |tan y|
      ∧ |t - tan y| ≤ 1.0103 * ((α + β) * |tan y|) + 1.003 * (U * |tan y|) + 4 * η := by
    have tv : t = if k % 2 = 1 then b.rnd (-b.cosPoly size.NC r / b.sinPoly size.NS r)
        else b.rnd (b.sinPoly size.NS r / b.cosPoly size.NC r) := rfl
    have pole : ¬(k % 2 = 1 ∧ b.sinPoly size.NS r = 0) := np
    set s := b.sinPoly size.NS r with hs
    set c := b.cosPoly size.NC r
    have Cp : |cos r| = cos r := abs_of_pos (by linarith)
    have c₀ : 0.69 ≤ |c| := by
      have h₁ : |cos r| ≤ |c| + |c - cos r| := by
        calc |cos r| = |c - (c - cos r)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have h₂ : β * |cos r| ≤ 0.0014 * |cos r| := by gcongr
      have h₃ := c₁
      rw [Cp] at h₁ h₂ h₃; linarith
    by_cases odd : k % 2 = 1
    · -- −c/s: s is not 0, so neither is rem, and |r| is at least 2^-52
      rw [ite_eq_left odd] at tv
      obtain ⟨T₁, T₂⟩ := q₁ odd
      have s₀ : s ≠ 0 := fun h => pole ⟨odd, h⟩
      have rem0 : rem ≠ 0 := by
        intro h
        apply s₀
        have r0 : r = 0 := by
          rw [hr, h]; unfold Machine.piTrigR; rw [Int.cast_zero, zero_mul, b.rnd_eq isDouble_zero]
        rw [hs, r0]; unfold Machine.sinPoly; rw [zero_mul, b.rnd_eq isDouble_zero]
      have r₀ : 1 / 2 ^ 52 ≤ |r| := by
        have n₁ : (1 : ℝ) ≤ |(rem : ℝ)| := by exact_mod_cast Int.one_le_abs rem0
        have B₁ : (B : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hB'.le
        have π₁ := pi_gt_three
        have ρ₁ : π / 2 ^ 53 ≤ |ρ| := by
          rw [hρ, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * B),
            div_le_div_iff₀ (by positivity) (by positivity)]
          calc π * (2 * B) ≤ π * 2 ^ 53 := by gcongr; linarith
            _ ≤ π * |(rem : ℝ)| * 2 ^ 53 := by
              have : π * 1 ≤ π * |(rem : ℝ)| := by gcongr
              nlinarith
        have : |ρ| ≤ |r| + |r - ρ| := by
          calc |ρ| = |r - (r - ρ)| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
        have : 3 * U * |r| ≤ 0.001 * |r| := by gcongr; rw [hU]; norm_num
        norm_num at ρ₁ ⊢; linarith
      have Sp : 0.89 / 2 ^ 52 ≤ |sin r| := by
        have k₂ := le_abs_sin r₁
        have M : (0.89 : ℝ) ≤ (sinMin : ℚ) := by
          have : ((0.89 : ℚ) : ℝ) ≤ (sinMin : ℚ) := by exact_mod_cast sm.1
          norm_num at this ⊢; exact this
        calc 0.89 / 2 ^ 52 = 0.89 * (1 / 2 ^ 52) := by ring
          _ ≤ (sinMin : ℚ) * |r| := by gcongr
          _ ≤ _ := k₂
      have S₀ : sin r ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) Sp)
      have s₂ : |s - sin r| ≤ (α + 1e-6 * U) * |sin r| := by
        have h₁ : η ≤ 1e-6 * U * (0.89 / 2 ^ 52) := by
          have := η_le_200; rw [hU]; norm_num at this ⊢; linarith
        have h₂ : 1e-6 * U * (0.89 / 2 ^ 52) ≤ 1e-6 * U * |sin r| := by gcongr
        linarith
      have e := b.rnd_err (-c / s)
      rw [← tv] at e
      set q := -c / s
      obtain ⟨-, d⟩ := quot_err (n := -c) (N := -cos r) (h := 0)
        (by rw [add_zero, abs_neg, ← neg_sub', abs_neg]; exact c₁) s₂ S₀ β₀
        (by have := U_pos; linarith) (by rw [hU]; norm_num; linarith) le_rfl
      rw [← T₁, zero_div, add_zero] at d
      set T := tan y
      refine ⟨T₂ S₀, ?_, ?_⟩
      · have : 1 + T ^ 2 = 1 / |sin r| ^ 2 := by
          rw [T₁, sq_abs]; field_simp; linarith [sin_sq_add_cos_sq r]
        have Ta : |T| = cos r / |sin r| := by rw [T₁, abs_div, abs_neg, Cp]
        rw [this, Ta]
        calc |r| * (1 / |sin r| ^ 2) ≤ 1.5711 * (|sin r| * cos r) * (1 / |sin r| ^ 2) := by gcongr
          _ = _ := by field_simp
      · have T₀ := abs_nonneg T
        have ab : (β + (α + 1e-6 * U)) * |T| ≤ 0.0027 * |T| := by gcongr; rw [hU]; norm_num; linarith
        have qT : |q| ≤ 1.0029 * |T| := by
          calc |q| = |T + (q - T)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
            _ ≤ _ := by linarith
        have Uq : U * |q| ≤ U * (1.0029 * |T|) := by have := U_pos; gcongr
        have UT : 0 ≤ U * |T| := mul_nonneg U_pos.le T₀
        have p : 0 ≤ (α + β) * |T| := by positivity
        calc |t - T| = |(t - q) + (q - T)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith
    · rw [ite_eq_right odd] at tv
      obtain ⟨T₁, T₂⟩ := q₂ odd
      have C₀ : cos r ≠ 0 := by linarith
      have e := b.rnd_err (s / c)
      rw [← tv] at e
      set q := s / c
      obtain ⟨-, d⟩ := quot_err s₁ c₁ C₀ α₀ β₀ (by linarith) hη.le
      rw [← T₁, Cp] at d
      set T := tan y
      have ηC : η / cos r ≤ 1.43 * η := by rw [div_le_iff₀ (by linarith)]; nlinarith
      refine ⟨T₂ C₀, ?_, ?_⟩
      · have : 1 + T ^ 2 = 1 / cos r ^ 2 := by
          rw [T₁]; field_simp; linarith [sin_sq_add_cos_sq r]
        have Ta : |T| = |sin r| / cos r := by rw [T₁, abs_div, Cp]
        rw [this, Ta]
        calc |r| * (1 / cos r ^ 2) ≤ 1.5711 * (|sin r| * cos r) * (1 / cos r ^ 2) := by gcongr
          _ = _ := by field_simp
      · have T₀ := abs_nonneg T
        have ab : (α + β) * |T| ≤ 0.0026 * |T| := by gcongr; linarith
        have qT : |q| ≤ 1.0027 * |T| + 1.5 * η := by
          calc |q| = |T + (q - T)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
            _ ≤ _ := by linarith
        have Uq : U * |q| ≤ U * (1.0027 * |T| + 1.5 * η) := by have := U_pos; gcongr
        have UT : 0 ≤ U * |T| := mul_nonneg U_pos.le T₀
        have Uη : U * η ≤ 0.001 * η := by gcongr; rw [hU]; norm_num
        have p : 0 ≤ (α + β) * |T| := by positivity
        calc |t - T| = |(t - q) + (q - T)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by linarith
  obtain ⟨cy, v₁, v₂⟩ := value
  set T := tan y
  have T₀ := abs_nonneg T
  have t₀ := abs_nonneg t
  have rT : |r| * |T| ≤ 1.5711 := by
    rcases T₀.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : |r| * |T| * |T| ≤ 1.5711 * |T| := by
        have : |r| * T ^ 2 = |r| * |T| * |T| := by rw [← sq_abs T]; ring
        linarith [abs_nonneg r]
      exact le_of_mul_le_mul_right this h
  have rr : |r| ≤ 0.79 := by rw [rTrig_val] at r₁; norm_num at r₁ ⊢; linarith
  -- the move from y to the true angle: the reduction's rounding
  set Y := π * (ja / B : ℝ) with hY
  have yY : |Y - y| ≤ 3 * U * |r| := by
    rw [eY, hy, show ρ + k * (π / 2) - (r + k * (π / 2)) = -(r - ρ) by ring, abs_neg]; exact d
  have small : |Y - y| * (1 + |T|) ≤ 1 / 256 := by
    have h₁ : |Y - y| * (1 + |T|) ≤ 3 * U * |r| * (1 + |T|) := by gcongr
    have h₂ : 3 * U * |r| * (1 + |T|) = 3 * U * (|r| + |r| * |T|) := by ring
    have h₃ : 3 * U * (|r| + |r| * |T|) ≤ 3 * U * (0.79 + 1.5711) := by gcongr
    have h₄ : 3 * U * (0.79 + 1.5711) ≤ 1 / 256 := by rw [hU]; norm_num
    linarith
  obtain ⟨cY, m⟩ := tan_move (x := y) (y := Y) cy small
  change |tan Y - T| ≤ 1.01 * (|Y - y| * (1 + T ^ 2)) at m
  have m₁ : |tan Y - T| ≤ 4.77 * (U * |T|) := by
    have h₁ : |Y - y| * (1 + T ^ 2) ≤ 3 * U * (|r| * (1 + T ^ 2)) := by
      calc _ ≤ 3 * U * |r| * (1 + T ^ 2) := by gcongr
        _ = _ := by ring
    have h₂ : 3 * U * (|r| * (1 + T ^ 2)) ≤ 3 * U * (1.5711 * |T|) := by gcongr
    have : 0 ≤ U * |T| := by positivity
    linarith
  -- the value against tan Y, by |t|
  have Tt : |T| ≤ 1.0027 * |t| + 5 * η := by
    have : |T| ≤ |t| + |t - T| := by
      calc |T| = |t - (t - T)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have : (α + β) * |T| ≤ 0.0026 * |T| := by gcongr; linarith
    have : U * |T| ≤ 0.00001 * |T| := by gcongr; rw [hU]; norm_num
    linarith
  have err : |t - tan Y| ≤ 1.0131 * ((α + β) * |t|) + 5.8 * (U * |t|) + 6 * η := by
    have ab : (α + β) * |T| ≤ 1.0027 * ((α + β) * |t|) + 0.0026 * (5 * η) := by
      calc (α + β) * |T| ≤ (α + β) * (1.0027 * |t| + 5 * η) := by gcongr
        _ = 1.0027 * ((α + β) * |t|) + (α + β) * (5 * η) := by ring
        _ ≤ _ := by gcongr; linarith
    have Ut : U * |T| ≤ 1.0027 * (U * |t|) + 0.001 * (5 * η) := by
      calc U * |T| ≤ U * (1.0027 * |t| + 5 * η) := by gcongr
        _ = 1.0027 * (U * |t|) + U * (5 * η) := by ring
        _ ≤ _ := by gcongr; rw [hU]; norm_num
    have p₁ : 0 ≤ (α + β) * |t| := by positivity
    have p₂ : 0 ≤ U * |t| := by positivity
    calc |t - tan Y| = |(t - T) - (tan Y - T)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  -- the bound
  have relU : ((tanRel size.NS size.NC : ℚ) : ℝ) ≤ 1.001 * size.Rel := size.hRel
  have R₀ : 0 ≤ size.Rel := by
    have : 0 ≤ ((tanRel size.NS size.NC : ℚ) : ℝ) := by rw [R]; positivity
    linarith
  obtain ⟨g₁, g₂⟩ := piTanBound_ge b (t := t) R₀
  set bd := b.piTanBound size.Rel t
  have ab : 0.997 * ((α + β) * |t|) ≤ size.Rel * |t| := by
    have : 0.997 * (α + β) ≤ size.Rel := by
      have : 0.998 * α ≤ α / 1.002 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
      have : (0 : ℝ) ≤ 2.571 * U := by positivity
      linarith
    calc _ = (0.997 * (α + β)) * |t| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this t₀
  have split : (size.Rel + 1 / 2 ^ 50) * |t| = size.Rel * |t| + 8 * (U * |t|) := by rw [hU]; ring
  rw [split] at g₂
  have p₂ : 0 ≤ U * |t| := by positivity
  have p₃ : 0 ≤ size.Rel * |t| := by positivity
  have ηb : 6 * η ≤ 0.01 * 2 ^ (-500 : ℤ) := by
    have := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-564 : ℤ) ≤ 2 ^ (-500 : ℤ))
    linarith
  refine ⟨cY, ⟨?_, g₁, ?_, ?_⟩, ?_⟩
  · rw [ht]; unfold Machine.piTanDouble; dsimp only; split_ifs <;> exact b.rnd_double _
  · linarith
  · linarith
  · -- |tan Y| ≤ |t| + 1.2·bd and 2^-50·|t| ≤ bd / 0.999
    have : |tan Y| ≤ |t| + |t - tan Y| := by
      calc |tan Y| = |t - (t - tan Y)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have h₁ : |t - tan Y| ≤ 1.2 * bd := by linarith
    have h₂ : U * |t| ≤ bd / 7.99 := by rw [le_div_iff₀ (by norm_num)]; linarith
    rw [hU] at h₂
    norm_num at h₂ ⊢
    have : 0 ≤ bd := le_trans (by positivity) g₁
    linarith

/-! ## The exact values -/

/-- `pi_tan_core::exact`: where 4t = 4·num/den is an integer q (mod 4) other than 2 (a pole, which no grid holds): 0, 1
or −1. -/
def piTanExact (num : ℤ) (den : ℕ) : Option ℚ :=
  if (4 * num) % den = 0 then
    let q := (4 * num / den) % 4
    if q = 2 then none else some (if q = 0 then 0 else if q = 1 then 1 else -1)
  else none

/-- **Niven's values**: where `pi_tan_core::exact` answers, it is the true value. -/
theorem piTanExact_spec {num : ℤ} {den : ℕ} (hd : 0 < den) {r : ℚ} (h : piTanExact num den = some r) :
    tan (π * (num / den)) = r := by
  unfold piTanExact at h
  by_cases h₁ : (4 * num) % den = 0
  swap
  · simp [h₁] at h
  simp only [h₁, ↓reduceIte] at h
  set M := 4 * num / den
  have hM : 4 * num = M * den := by
    rw [mul_comm M (den : ℤ)]; exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h₁)).symm
  have d₀ : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have t : π * (num / den : ℝ) = π * ((M % 4 : ℤ) : ℝ) / 4 + ((M / 4 : ℤ) : ℝ) * π := by
    have e₁ : (4 * num : ℝ) = M * den := by exact_mod_cast hM
    have e₂ : (M : ℝ) = ((M % 4 : ℤ) : ℝ) + 4 * ((M / 4 : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv M 4
      exact_mod_cast this.symm
    have : (num / den : ℝ) = M / 4 := by field_simp; linarith
    rw [this, e₂]; ring
  rw [t, tan_add_int_mul_pi]
  have : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
  rcases this with e | e | e | e <;> simp only [e] at h ⊢ <;> norm_num at h
  · rw [← h]; simp
  · rw [← h]; push_cast; rw [show π * 1 / 4 = π / 4 by ring, tan_pi_div_four]
  · rw [← h]; push_cast
    rw [show π * 3 / 4 = -(π / 4) + ((1 : ℤ) : ℝ) * π by push_cast; ring, tan_add_int_mul_pi, tan_neg, tan_pi_div_four]

/-- Where `exact` gives none, away from a pole, tan is not 0: a zero has t an integer, 4t ≡ 0 (mod 4). -/
theorem piTan_nz {num : ℤ} {den : ℕ} (hd : 0 < den) (hc : cos (π * (num / den)) ≠ 0) (h : piTanExact num den = none) :
    tan (π * (num / den)) ≠ 0 := by
  intro h0
  rw [tan_eq_sin_div_cos, div_eq_zero_iff] at h0
  obtain ⟨K, hK⟩ := Real.sin_eq_zero_iff.1 (h0.resolve_right hc)
  have d₀ : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have dz : (den : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (num : ℝ) / den = K := by
    apply mul_left_cancel₀ pi_pos.ne'; linarith
  have h4 : 4 * num = 4 * K * den := by
    have : (4 * num : ℝ) = 4 * K * den := by rw [div_eq_iff d₀] at e; linarith
    exact_mod_cast this
  have hdiv : (4 * num) % den = 0 := by rw [h4]; exact Int.mul_emod_left _ _
  have hM : 4 * num / den = 4 * K := by rw [h4]; exact Int.mul_ediv_cancel _ dz
  unfold piTanExact at h
  have q : 4 * K % 4 = 0 := by omega
  simp [hdiv, hM, q] at h

/-! ## The grid keeps away from the poles -/

/-- **Far from the poles**: t at least 2^-KMax from every odd multiple of ½ keeps |cos πt| ≥ 2^(1-KMax) (Jordan), so
|tan πt| ≤ 2^(KMax-1). -/
theorem piTan_far {KMax : ℕ} {t : ℝ} (h : ∀ m : ℤ, 1 / 2 ^ KMax ≤ |t - (m + 1 / 2)|) :
    2 / 2 ^ KMax ≤ |cos (π * t)| ∧ 2 * |tan (π * t)| ≤ 2 ^ KMax := by
  set K := _root_.round (t + 1 / 2)
  have g := sin_pi_gap (u := t + 1 / 2) (K := K) (abs_sub_round (t + 1 / 2))
  rw [show π * (t + 1 / 2) = π * t + π / 2 by ring, sin_add_pi_div_two] at g
  have d := h (K - 1)
  rw [show t - (((K - 1 : ℤ) : ℝ) + 1 / 2) = t + 1 / 2 - K by push_cast; ring] at d
  have c₁ : 2 / 2 ^ KMax ≤ |cos (π * t)| := by
    calc 2 / 2 ^ KMax = 2 * (1 / 2 ^ KMax) := by ring
      _ ≤ 2 * |t + 1 / 2 - K| := by gcongr
      _ ≤ _ := g
  refine ⟨c₁, ?_⟩
  have P₀ : (0 : ℝ) < 2 ^ KMax := by positivity
  have c₀ : 0 < |cos (π * t)| := lt_of_lt_of_le (by positivity) c₁
  have c₂ : 2 ≤ 2 ^ KMax * |cos (π * t)| := by
    rw [div_le_iff₀ P₀] at c₁; linarith
  rw [tan_eq_sin_div_cos, abs_div, ← mul_div_assoc, div_le_iff₀ c₀]
  have := abs_sin_le_one (π * t)
  linarith

/-- **`pi_tan_core`** within its error at every precision, where the lattice keeps 2^-KMax from the poles: cos is
resolved, and no stand-in is taken. -/
theorem piTan_spec {KMax : ℕ} {num : ℤ} {den : ℕ} (hd : 0 < den)
    (hp : ∀ m : ℤ, 1 / 2 ^ KMax ≤ |(num / den : ℝ) - (m + 1 / 2)|) {W : ℕ} (hW : 16 ≤ W) :
    (piTanCore KMax num den W).Holds (tan (π * (num / den))) ∧ (piTanCore KMax num den W).error ≠ 2 ^ 64 - 1
      ∧ 2 * ((piTanCore KMax num den W).error : ℝ) * 2 ^ (-(piTanCore KMax num den W).scale)
        ≤ 51 * (1 + |tan (π * (num / den))|) ^ 2 * 2 ^ (-((W + KMax + 14 : ℕ) : ℤ)) := by
  obtain ⟨c₁, t₁⟩ := piTan_far hp
  have P₀ : (0 : ℝ) < 2 ^ KMax := by positivity
  rcases piTanCore_spec KMax hd hW with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
  · exfalso
    have h₁ : (2 : ℝ) / 2 ^ KMax * 2 ^ (W + KMax + 14) ≤ 40 := by
      calc (2 : ℝ) / 2 ^ KMax * 2 ^ (W + KMax + 14) ≤ |cos (π * (num / den : ℝ))| * 2 ^ (W + KMax + 14) := by gcongr
        _ ≤ 40 := h
    have e : (2 : ℝ) / 2 ^ KMax * 2 ^ (W + KMax + 14) = 2 * 2 ^ W * 2 ^ 14 := by rw [pow_add, pow_add]; field_simp
    have : (2 : ℝ) ^ 16 ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
    rw [e] at h₁; norm_num at h₁ this; linarith
  · exfalso; have := le_abs_self (tan (π * (num / den : ℝ))); linarith
  · exfalso; have := neg_abs_le (tan (π * (num / den : ℝ))); linarith
  · exact h

/-! ## The values' distance from 0 -/

/-- A value that is not 0 is at least 2/den from it, as sin is. -/
theorem piTan_gap {num : ℤ} {den near : ℕ} (hd : 0 < den) (hden : den ≤ 2 ^ near) (hc : cos (π * (num / den)) ≠ 0)
    (h : tan (π * (num / den)) ≠ 0) : 2 / 2 ^ near ≤ |tan (π * (num / den))| := by
  have hs : sin (π * (num / den)) ≠ 0 := fun h0 => h (by rw [tan_eq_sin_div_cos, h0, zero_div])
  have g := sin_pi_rat hd hs
  have d₀ : (0 : ℝ) < den := by exact_mod_cast hd
  have st : |sin (π * (num / den))| ≤ |tan (π * (num / den))| := by
    rw [tan_eq_sin_div_cos, abs_div, le_div_iff₀ (abs_pos.2 hc)]
    have := abs_cos_le_one (π * (num / den : ℝ))
    nlinarith [abs_nonneg (sin (π * (num / den : ℝ)))]
  calc (2 : ℝ) / 2 ^ near ≤ 2 / den := by gcongr; exact_mod_cast hden
    _ ≤ _ := g.trans st

/-- **The last precision decides** where the double tier does: past 1 by the 2^-50·|t| of its bound, as the core's error
grows as tan² and tan as 2^KMax; below 1 by `decides_of_kernel`. -/
theorem piTan_last {o : Out} {KMax : ℕ} {num : ℤ} {den near W : ℕ} (hd : 0 < den) (hden : den ≤ 2 ^ near)
    (hnb : near ≤ 2048) (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    (hp : ∀ m : ℤ, 1 / 2 ^ KMax ≤ |(num / den : ℝ) - (m + 1 / 2)|) (nz : tan (π * (num / den)) ≠ 0) (b : Build)
    (ho : o.Small) {v bound : ℝ} (K : KernelResult v bound (tan (π * (num / den))))
    (wide : |tan (π * (num / den))| ≤ 2 ^ 51 * bound) {j : ℤ} (hj : b.fpDecide o v bound = some j) :
    ∃ V ∈ precisions W near, (o.decide (piTanCore KMax num den V)).isSome := by
  have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
  obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) hnb
  obtain ⟨hh, ne, w⟩ := piTan_spec hd hp (W := V) (by omega)
  obtain ⟨c₁, t₁⟩ := piTan_far hp
  have c₀ : cos (π * (num / den : ℝ)) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) c₁)
  have gap := piTan_gap hd hden c₀ nz
  refine ⟨V, hV, ?_⟩
  set y := tan (π * (num / den : ℝ))
  set g := 2 * ((piTanCore KMax num den V).error : ℝ) * 2 ^ (-(piTanCore KMax num den V).scale) with hg
  have e : (2 : ℝ) ^ (-((V + KMax + 14 : ℕ) : ℤ)) = 1 / (2 ^ V * 2 ^ KMax * 2 ^ 14) := by
    rw [zpow_neg, zpow_natCast, pow_add, pow_add, one_div]
  rw [e] at w
  have P₁ : (1 : ℝ) ≤ 2 ^ KMax := one_le_pow₀ (by norm_num)
  have y₀ := abs_nonneg y
  rcases le_total 1 |y| with big | small
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := K
    refine decide_of_fp b ho k₁ k₂ k₃ k₄ hj hh ne ?_
    have V₀ : (2 : ℝ) ^ 64 ≤ 2 ^ V := pow_le_pow_right₀ (by norm_num) (by omega)
    have sq : (1 + |y|) ^ 2 ≤ 2 * |y| * 2 ^ KMax := by nlinarith
    have g₁ : g ≤ 102 * |y| / (2 ^ V * 2 ^ 14) := by
      calc g ≤ 51 * (1 + |y|) ^ 2 * (1 / (2 ^ V * 2 ^ KMax * 2 ^ 14)) := w
        _ ≤ 51 * (2 * |y| * 2 ^ KMax) * (1 / (2 ^ V * 2 ^ KMax * 2 ^ 14)) := by gcongr
        _ = 102 * |y| / (2 ^ V * 2 ^ 14) := by field_simp; ring
    have g₂ : 102 * |y| / (2 ^ V * 2 ^ 14) ≤ 102 * |y| / (2 ^ 64 * 2 ^ 14) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    have g₃ : 102 * |y| / (2 ^ 64 * 2 ^ 14) ≤ 0.05 * (|y| / 2 ^ 51) := by
      rw [show 102 * |y| / (2 ^ 64 * 2 ^ 14) = 102 / 2 ^ 78 * |y| by ring,
        show 0.05 * (|y| / 2 ^ 51) = 0.05 / 2 ^ 51 * |y| by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) y₀
    have g₄ : |y| / 2 ^ 51 ≤ bound := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have sq : (1 + |y|) ^ 2 ≤ 4 := by nlinarith
    have g₁ : g ≤ 204 * (1 / 2 ^ (V + 14)) := by
      have : 1 / (2 ^ V * 2 ^ KMax * 2 ^ 14) ≤ (1 : ℝ) / 2 ^ (V + 14) := by
        rw [pow_add]; gcongr; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) V]
      calc g ≤ 51 * (1 + |y|) ^ 2 * (1 / (2 ^ V * 2 ^ KMax * 2 ^ 14)) := w
        _ ≤ 51 * 4 * (1 / 2 ^ (V + 14)) := by gcongr
        _ = _ := by ring
    refine decides_of_kernel b ho K hj hh ne ?_ ?_
    · have e₂ : (1 : ℝ) / 2 ^ (V + 14) * 2 ^ ((W : ℤ) - 9) ≤ 2 ^ (-71 : ℤ) := by
        rw [one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      calc g * o.factor ≤ 204 * (1 / 2 ^ (V + 14)) * 2 ^ ((W : ℤ) - 9) := by gcongr
        _ = 204 * ((1 / 2 ^ (V + 14)) * 2 ^ ((W : ℤ) - 9)) := by ring
        _ ≤ 204 * 2 ^ (-71 : ℤ) := by gcongr
        _ ≤ _ := by norm_num
    · calc g ≤ 204 * (1 / 2 ^ (V + 14)) := g₁
        _ ≤ 204 * (1 / 2 ^ (near + 30)) := mul_le_mul_of_nonneg_left (pow_le_pow' (by omega)) (by norm_num)
        _ < 2 / 2 ^ near := by rw [pow_add]; field_simp; norm_num
        _ ≤ _ := gap

/-! ## The double-double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `pi_tan_pair`: tan of the reduced angle's pair, or −cot by a set's sin and cos, and its bound. -/
def piTanPair (full : Bool) (k rem : ℤ) (B : α) : DD α :=
  let r := b.piTrigPairR rem B
  if k % 2 = 1 then b.ddDiv (ddNeg (b.ddSinCos full true r)) (b.ddSinCos full false r)
  else b.ddDiv (b.ddSinCos full false r) (b.ddSinCos full true r)
def piTanPairBound (Abs Red : α) (rem : ℤ) (B t : α) : α :=
  let r := b.piTrigPairR rem B
  b.ddInputBound (.ratio 0 1) (b.ddTanBound (b.ddTrigBound Abs Red r.hi) t) r.hi (b.tanSlope 50 t)
/-- Where the code has no bound: at a pole of the quotient, or past 2^-32 (`ddTanFar`). -/
def piTanPairFar (full : Bool) (Abs Red : α) (k rem : ℤ) (B : α) : Prop :=
  let r := b.piTrigPairR rem B
  (b.ddSinCos full (k % 2 ≠ 1) r).hi = 0
    ∨ 1 / 2 ^ 32 < b.ddTanReach (b.ddTrigBound Abs Red r.hi) (b.piTanPair full k rem B).hi

end Machine

/-- **The tier's result keeps its bound** wherever the code has one. -/
theorem piTanPair_result (b : Build) (size : DdTrigSize) (ja : ℤ) {B : ℕ} (hB : 0 < B) (hB' : B < 2 ^ 52) (full : Bool)
    (near : ¬b.piTanPairFar full (size.Abs full) size.Red (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ)) :
    DdResult (b.piTanPair full (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
        (b.piTanPairBound (size.Abs full) size.Red (piQuarter ja B).2 (B : ℝ)
          (b.piTanPair full (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ)).hi) (tan (π * (ja / B)))
      ∧ cos (π * (ja / B)) ≠ 0 ∧ 1 + |tan (π * (ja / B))| ≤ 2 ^ 67 := by
  obtain ⟨e2, rb⟩ := piQuarter_spec ja hB
  obtain ⟨r₁, r₂, r₃⟩ := piTrigPairR_err b hB hB' rb
  set k := (piQuarter ja B).1
  set rem := (piQuarter ja B).2
  have B₀ : (0 : ℝ) < B := by exact_mod_cast hB
  have angle : π * (ja / B) = π * rem / (2 * B) + k * (π / 2) := by
    have h2 : (2 * ja : ℝ) = k * B + rem := by exact_mod_cast e2
    have : (ja : ℝ) = (k * B + rem) / 2 := by linarith
    rw [this]; field_simp; ring
  unfold Machine.piTanPairFar at near
  unfold Machine.piTanPairBound
  unfold Machine.piTanPair at near ⊢
  dsimp only at near ⊢
  push Not at near
  obtain ⟨c₀, reach⟩ := near
  set r := b.piTrigPairR rem (B : ℝ)
  set ρ := π * rem / (2 * B)
  have rel : ((DdReading.rel (.ratio 0 1) : ℚ) : ℝ) = 1 / 2 ^ 100 := by norm_num [DdReading.rel]
  have X₁ : |r.hi| ≤ 2 ^ 20 + 1 := by linarith
  obtain ⟨s₁, s₂⟩ := ddSinCos_err b full false r₁ X₁
  obtain ⟨k₁, k₂⟩ := ddSinCos_err b full true r₁ X₁
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, add_zero, one_mul, sin_add_pi_div_two] at s₂ k₂
  rw [angle]
  by_cases h : k % 2 = 1
  · -- an odd number of quarter turns: tan(y + π/2) = −cot y
    simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at c₀ reach ⊢
    obtain ⟨m, hm⟩ : ∃ m : ℤ, k = 2 * m - 1 := ⟨(k + 1) / 2, by omega⟩
    have shift : ρ + k * (π / 2) = ρ - π / 2 + m * π := by rw [hm]; push_cast; ring
    have nv : (Machine.ddNeg (b.ddSinCos full true r)).val = -(b.ddSinCos full true r).val := by unfold DD.val Machine.ddNeg; ring
    have res := ddTan_of b size (X := r) (y := r.val - π / 2) (z := ρ - π / 2) full X₁ k₁.neg s₁
      (by rw [nv, sin_sub_pi_div_two, show ∀ a c : ℝ, -a - -c = -(a - c) from fun a c => by ring, abs_neg]; exact k₂)
      (by rw [cos_sub_pi_div_two]; exact s₂) c₀ reach (rd := .ratio 0 1)
      (by rw [rel, show r.val - π / 2 - (ρ - π / 2) = r.val - ρ by ring]; exact r₂)
    rw [shift, tan_add_int_mul_pi, cos_add_int_mul_pi]
    refine ⟨res.1, mul_ne_zero (zpow_ne_zero _ (by norm_num)) res.2.1, res.2.2⟩
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true] at c₀ reach ⊢
    obtain ⟨m, hm⟩ : ∃ m : ℤ, k = 2 * m := ⟨k / 2, by omega⟩
    have shift : ρ + k * (π / 2) = ρ + m * π := by rw [hm]; push_cast; ring
    have res := ddTan_of b size (X := r) (y := r.val) (z := ρ) full X₁ s₁ k₁ s₂ k₂ c₀ reach (rd := .ratio 0 1)
      (by rw [rel]; exact r₂)
    rw [shift, tan_add_int_mul_pi, cos_add_int_mul_pi]
    refine ⟨res.1, mul_ne_zero (zpow_ne_zero _ (by norm_num)) res.2.1, res.2.2⟩

/-- The last precision resolves what the double-double tier decides, where the deep step adds 128 bits. -/
theorem piTan_narrow {o : Out} {KMax : ℕ} {num : ℤ} {den near W : ℕ} (hd : 0 < den) (hnb : near ≤ 2048) (hn : 128 ≤ near)
    (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9)) (hp : ∀ m : ℤ, 1 / 2 ^ KMax ≤ |(num / den : ℝ) - (m + 1 / 2)|)
    (small : 1 + |tan (π * (num / den))| ≤ 2 ^ 67) : ∃ V ∈ precisions W near,
      (piTanCore KMax num den V).Holds (tan (π * (num / den))) ∧ (piTanCore KMax num den V).error ≠ 2 ^ 64 - 1
        ∧ 2 * ((piTanCore KMax num den V).error : ℝ) * 2 ^ (-(piTanCore KMax num den V).scale) * o.factor ≤ U / 2 := by
  have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
  obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) hnb
  obtain ⟨hh, ne, w⟩ := piTan_spec hd hp (W := V) (by omega)
  obtain ⟨-, t₁⟩ := piTan_far hp
  refine ⟨V, hV, hh, ne, ?_⟩
  set y := tan (π * (num / den : ℝ))
  have y₀ := abs_nonneg y
  have P₁ : (1 : ℝ) ≤ 2 ^ KMax := one_le_pow₀ (by norm_num)
  -- (1 + |t|)² ≤ 2^67·2^(KMax + 1), as |t| ≤ 2^(KMax − 1)
  have sq : (1 + |y|) ^ 2 ≤ 2 ^ 67 * (2 * 2 ^ KMax) := by
    rw [sq]; exact mul_le_mul small (by linarith) (by linarith) (by positivity)
  have e : (2 : ℝ) ^ KMax * 2 ^ (-((V + KMax + 14 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) ≤ 2 ^ (-151 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  calc _ ≤ 51 * (1 + |y|) ^ 2 * 2 ^ (-((V + KMax + 14 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := mul_le_mul w hf' f₀ (by positivity)
    _ ≤ 51 * (2 ^ 67 * (2 * 2 ^ KMax)) * 2 ^ (-((V + KMax + 14 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
    _ = 102 * 2 ^ 67 * (2 ^ KMax * 2 ^ (-((V + KMax + 14 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9)) := by ring
    _ ≤ 102 * 2 ^ 67 * 2 ^ (-151 : ℤ) := by gcongr
    _ ≤ _ := by rw [U_val]; norm_num

/-! ## The call -/

/-- The call tan of t = num/den half turns (the input as held times the unit's factor). -/
noncomputable def piTanCall (KMax : ℕ) (num : ℤ) (den near W : ℕ) (quick : ℕ → Quick) : Call where
  y := tan (π * (num / den))
  exact := piTanExact num den
  steps := steps (piTanCore KMax num den) quick (precisions W near)

noncomputable def piTanFpValue (b : Build) (size : TanSize) (ja : ℤ) (B : ℕ) : ℝ :=
  b.piTanDouble size.NS size.NC (piQuarter ja B).1 (piQuarter ja B).2 B
noncomputable def piTanFpBound (b : Build) (size : TanSize) (ja : ℤ) (B : ℕ) : ℝ :=
  b.piTanBound size.Rel (piTanFpValue b size ja B)

/-- **tan of an angle with a factor of π stores the same result in every build**, for t = num/den with den ≤ 2^near
(`input_bits` and the factor's bits, and at least 128: the deep step) at least 2^-KMax from every pole (`pi_tan_facts::kmax`).
The fast tiers read t as j·A/B with 0 < B < 2^52 and |j·A| < 2^52 (`pi_scaled::ints`); they leave a pole of their quotient
to the integer path, and the double-double one a call where its bound is infinite. -/
theorem piTan_determinism {o : Out} {num : ℤ} {den : ℕ} (hd : 0 < den) {near KMax W : ℕ} (hden : den ≤ 2 ^ near)
    (hnb : near ≤ 2048) (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    (hp : ∀ m : ℤ, 1 / 2 ^ KMax ≤ |(num / den : ℝ) - (m + 1 / 2)|)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl dd : Bool} (size : TanSize) (ddSize : DdTrigSize) {ja : ℤ} {B : ℕ}
    (hints : dbl = true ∨ dd = true → (ja : ℝ) / B = num / den ∧ |ja| < 2 ^ 52 ∧ 0 < B ∧ B < 2 ^ 52)
    (hdbl : dbl = true → o.Small) {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin ∧ 128 ≤ near)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (piTanCall KMax num den near W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬b.piTanPole size.NS (piQuarter ja B).1 (piQuarter ja B).2 B
        ∧ (b.fpDecide o (piTanFpValue b size ja B) (piTanFpBound b size ja B)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬b.piTanPairFar full (ddSize.Abs full) ddSize.Red (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ)
        ∧ b.ddAnswer o false lo hi margin (b.piTanPair full (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
          (b.piTanPairBound (ddSize.Abs full) ddSize.Red (piQuarter ja B).2 (B : ℝ)
            (b.piTanPair full (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ)).hi) = some s))
    (b₁ b₂ : Build) :
    (piTanCall KMax num den near W quick).result o fast b₁ = (piTanCall KMax num den near W quick).result o fast b₂ := by
  have kern : dbl = true → ∀ b : Build, ¬b.piTanPole size.NS (piQuarter ja B).1 (piQuarter ja B).2 B →
      KernelResult (piTanFpValue b size ja B) (piTanFpBound b size ja B) (tan (π * (num / den)))
        ∧ |tan (π * (num / den))| ≤ 2 ^ 51 * piTanFpBound b size ja B := fun h b np => by
    obtain ⟨hr, -, hB, hB'⟩ := hints (.inl h)
    obtain ⟨-, k, w⟩ := piTan_kernel b size ja hB hB' np
    rw [← hr]; exact ⟨k, w⟩
  refine pi_frame (c := piTanCall KMax num den near W quick) (inRange := false) rfl
    (fun V hV => (piTan_spec hd hp (mem_precisions hW hV)).1) (fun r h => piTanExact_spec hd h) hq (dbl := dbl)
    hdbl (value := fun b => piTanFpValue b size ja B) (bound := fun b => piTanFpBound b size ja B)
    (pole := fun b => b.piTanPole size.NS (piQuarter ja B).1 (piQuarter ja B).2 B)
    (fun h b j np _ => (kern h b np).1) (fun h hz b j np hj => ?_) (fun h => (hdd h).1)
    (ddv := fun b full => b.piTanPair full (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
    (ddb := fun b full => b.piTanPairBound (ddSize.Abs full) ddSize.Red (piQuarter ja B).2 (B : ℝ)
      (b.piTanPair full (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ)).hi)
    (far := fun b full => b.piTanPairFar full (ddSize.Abs full) ddSize.Red (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
    (fun h b full np => ?_) hf (by simp) b₁ b₂
  rotate_left
  · obtain ⟨hr, -, hB, hB'⟩ := hints (.inr h)
    obtain ⟨k, -, small⟩ := piTanPair_result b ddSize ja hB hB' full np
    rw [hr] at k small
    obtain ⟨V, hV, h₁, h₂, h₃⟩ := piTan_narrow hd hnb (hdd h).2 hW hf' hp small
    exact ⟨k, fun _ => ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, .inr ⟨h₁, h₂, h₃⟩⟩⟩
  have c₀ : cos (π * (num / den : ℝ)) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) (piTan_far hp).1)
  obtain ⟨k, w⟩ := kern h b np
  exact piTan_last hd hden hnb hW hf' hp (piTan_nz hd c₀ hz) b (hdbl h) k w hj

end Libq
