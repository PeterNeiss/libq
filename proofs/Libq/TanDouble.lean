module

public import Libq.Tan

/-!
# tan of the double tier

`trig_k::tan` and `fp_attempt_tan` (include/q/math/detail/fp.hpp, tiers.hpp): the quotient of the sin and cos polynomials.
Next to a pole its bound says nothing, but there no result decides.
-/

@[expose] public section

namespace Libq
open Real

/-! ## What a decision says about the bound -/

theorem round_err (m : Mode) (x : ℝ) : |x - round m x| ≤ 1 := by
  have h₁ := round_mono m (Int.floor_le x)
  have h₂ := round_mono m (Int.lt_floor_add_one x).le
  have h₃ := round_int m (⌊x⌋ + 1)
  push_cast at h₃
  rw [round_int] at h₁; rw [h₃] at h₂
  have h₁ : ((⌊x⌋ : ℤ) : ℝ) ≤ round m x := by exact_mod_cast h₁
  have h₂ : (round m x : ℝ) ≤ ⌊x⌋ + 1 := by exact_mod_cast h₂
  rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

/-- A bound that decides is below 0.8 of a notch: the whole interval around the value rounds to one index. -/
theorem fpDecide_bound (b : Build) {o : Out} (h : o.Small) {v bound : ℝ} (hv : IsDouble v) (hb : 2 ^ (-500 : ℤ) ≤ bound)
    (hr : U * |v| ≤ bound) {j : ℤ} (hj : b.fpDecide o v bound = some j) : bound * o.factor ≤ 0.8 := by
  have b₀ : 0 < bound := lt_of_lt_of_le (by positivity) hb
  have e₁ := b.fpDecide_sound h hv hb hr (y := v - 5 / 4 * bound) (by rw [sub_sub_cancel, abs_of_pos (by positivity)]) hj
  have e₂ := b.fpDecide_sound h hv hb hr (y := v + 5 / 4 * bound)
    (by rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]) hj
  have r₁ := abs_le.1 (round_err o.mode (o.index (v - 5 / 4 * bound)))
  have r₂ := abs_le.1 (round_err o.mode (o.index (v + 5 / 4 * bound)))
  rw [← e₁] at r₁; rw [← e₂] at r₂
  rw [o.index_eq] at r₁ r₂
  linarith [r₁.1, r₂.2]

/-! ## The double kernel -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `trig_k::tan`: s/c, or −c/s in an odd quadrant; and where it answers `false`. -/
def tan (NS NC : ℕ) (x : α) : α :=
  let s := b.sinPoly NS (b.reduced x)
  let c := b.cosPoly NC (b.reduced x)
  if b.quarter x % 2 = 1 then b.rnd (-c / s) else b.rnd (s / c)
def tanPole (NS : ℕ) (x : α) : Prop := b.quarter x % 2 = 1 ∧ b.sinPoly NS (b.reduced x) = 0

/-- Its bound, `TanRel·|t| + (1 + t²)·AbsX·max(1, |x|) + tiny`, and the slope 1 + t². -/
def tanBound (Rel AbsX t x : α) : α :=
  b.rnd (b.rnd (b.prod 44 Rel |t| + b.prod 45 (b.rnd (b.rnd (1 + b.prod 46 t t) * AbsX)) (max 1 |x|)) + 1 / 2 ^ 500)
def tanSlope (n : ℕ) (t : α) : α := b.rnd (1 + b.prod n t t)
end Machine

/-- `trig_k::TanRel`, before `up`. -/
def tanRel (NS NC : ℕ) : ℚ := sinPolyErr NS / sinMin + u + cosPolyErr NC / cosMin + u + 1571 / 1000 * u

/-- A quotient of two values with relative errors. -/
theorem quot_err {n d N D α β h : ℝ} (hn : |n - N| ≤ α * |N| + h) (hd : |d - D| ≤ β * |D|) (D₀ : D ≠ 0) (α₀ : 0 ≤ α)
    (β₀ : 0 ≤ β) (β₁ : β ≤ 1 / 100) (h₀ : 0 ≤ h) :
    d ≠ 0 ∧ |n / d - N / D| ≤ 1.0102 * ((α + β) * |N / D| + h / |D|) := by
  have Dp := abs_pos.2 D₀
  have dD : 0.99 * |D| ≤ |d| := by
    have : |D| ≤ |d| + |d - D| := by
      calc |D| = |d - (d - D)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    nlinarith
  have dp : 0 < |d| := by linarith
  have d₀ := abs_pos.1 dp
  refine ⟨d₀, ?_⟩
  have e : n / d - N / D = ((n - N) * D - N * (d - D)) / (d * D) := by field_simp; ring
  have q : |N / D| * |D| = |N| := by rw [abs_div]; field_simp
  rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
  calc |(n - N) * D - N * (d - D)| ≤ (α * |N| + h) * |D| + |N| * (β * |D|) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]; gcongr
    _ = ((α + β) * |N / D| + h / |D|) * |D| * |D| := by rw [← q]; field_simp; ring
    _ ≤ 1.0102 * ((α + β) * |N / D| + h / |D|) * (|d| * |D|) := by
      have p : 0 ≤ (α + β) * |N / D| + h / |D| := by positivity
      have : |D| ≤ 1.0102 * |d| := by linarith
      calc _ = ((α + β) * |N / D| + h / |D|) * |D| * |D| := rfl
        _ ≤ ((α + β) * |N / D| + h / |D|) * (1.0102 * |d|) * |D| := by gcongr
        _ = _ := by ring

/-- What the reduced argument's own rounding moves tan by, relatively: `|r| ≤ 1.5711·sin r·cos r`. -/
theorem rest_slope {r : ℝ} (hr : |r| ≤ rTrig) : |r| ≤ 1.5711 * (|sin r| * cos r) := by
  have pos : ∀ r : ℝ, 0 ≤ r → r ≤ rTrig → r ≤ 1.5711 * (sin r * cos r) := fun r h₀ h => by
    rw [rTrig_val] at h
    have π₁ := pi_gt_d6; have π₂ := pi_lt_d6
    have two : sin (2 * r) = 2 * (sin r * cos r) := by rw [sin_two_mul]; ring
    rcases le_total (2 * r) (π / 2) with c | c
    · have j := mul_le_sin (by linarith : 0 ≤ 2 * r) c
      rw [two] at j
      have : 2 / π * (2 * r) * π = 4 * r := by field_simp; ring
      nlinarith
    · have j := mul_le_sin (by linarith : 0 ≤ π - 2 * r) (by linarith)
      rw [sin_pi_sub, two] at j
      have : 2 / π * (π - 2 * r) * π = 2 * (π - 2 * r) := by field_simp
      nlinarith
  rcases abs_cases r with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e] at hr ⊢
    have s : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi h (by rw [rTrig_val] at hr; linarith [pi_gt_three])
    rw [abs_of_nonneg s]; exact pos r h hr
  · rw [e] at hr ⊢
    have s : 0 ≤ sin (-r) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [rTrig_val] at hr; linarith [pi_gt_three])
    have := pos (-r) (by linarith) hr
    rw [sin_neg] at s this; rw [cos_neg] at this
    rw [abs_of_nonpos (by linarith)]; exact this

/-- tan by quadrants. -/
theorem tan_quadrant (r : ℝ) (k : ℤ) :
    (k % 2 = 1 → tan (r + k * (π / 2)) = -cos r / sin r ∧ (sin r ≠ 0 → cos (r + k * (π / 2)) ≠ 0))
    ∧ (¬k % 2 = 1 → tan (r + k * (π / 2)) = sin r / cos r ∧ (cos r ≠ 0 → cos (r + k * (π / 2)) ≠ 0)) := by
  have s := sin_quadrant r k
  have c := sin_quadrant r (k + 1)
  have e : r + ((k + 1 : ℤ) : ℝ) * (π / 2) = r + k * (π / 2) + π / 2 := by push_cast; ring
  rw [e, sin_add_pi_div_two] at c
  have h₁ := Int.emod_nonneg k (by norm_num : (4 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 4)
  have q : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  have p : k % 2 = k % 4 % 2 := by omega
  rw [q] at c
  rw [tan_eq_sin_div_cos, s, c, p]
  generalize k % 4 = m at *
  interval_cases m <;> norm_num [neg_div, div_neg]

/-- The polynomials as relative errors: of sin r up to the least double, of cos r. -/
theorem sinPoly_rel (b : Build) {N : ℕ} (h : 3 ≤ N ∧ N ≤ 9) {r : ℝ} (hr : |r| ≤ rTrig) :
    |b.sinPoly N r - sin r| ≤ ((sinPolyErr N / sinMin + u : ℚ) : ℝ) * 1.002 * |sin r| + η := by
  have k₁ := sinPoly_err b (by omega) h.2 hr
  have k₂ := le_abs_sin hr
  have k₃ := sinPolyErr_le h.1 h.2
  have m₁ : (0.89 : ℚ) ≤ sinMin := by decide +kernel
  have E₀ : (0 : ℝ) ≤ (sinPolyErr N : ℚ) := by exact_mod_cast k₃.1
  have E₁ : ((sinPolyErr N : ℚ) : ℝ) ≤ 1 / 1024 := by
    have := (Rat.cast_le (K := ℝ)).2 k₃.2
    norm_num at this ⊢; exact this
  have M : (0.89 : ℝ) ≤ (sinMin : ℚ) := by
    have : ((0.89 : ℚ) : ℝ) ≤ (sinMin : ℚ) := by exact_mod_cast m₁
    norm_num at this ⊢; exact this
  have e : ((sinPolyErr N / sinMin + u : ℚ) : ℝ) = (sinPolyErr N : ℚ) / (sinMin : ℚ) + U := by push_cast; rw [u_cast]
  rw [e]
  unfold Machine.sinPoly
  generalize b.horner b.sinCoef (b.rnd (r * r)) N 0 = H at *
  have k₄ := b.rnd_err (r * H)
  set X := ((sinPolyErr N : ℚ) : ℝ) / (sinMin : ℚ) with hX
  have X₀ : 0 ≤ X := by positivity
  have X₁ : X ≤ 0.0011 := by rw [hX, div_le_iff₀ (by linarith)]; linarith
  have k₅ : |r| * ((sinPolyErr N : ℚ) : ℝ) ≤ X * |sin r| := by
    calc |r| * ((sinPolyErr N : ℚ) : ℝ) = X * ((sinMin : ℚ) * |r|) := by rw [hX]; field_simp
      _ ≤ _ := by gcongr
  have k₆ : |r * H| ≤ (1 + X) * |sin r| := by
    calc |r * H| = |sin r + (r * H - sin r)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have U₀ := U_pos
  have k₇ : U * |r * H| ≤ U * ((1 + X) * |sin r|) := by gcongr
  have k₈ : X * (U * |sin r|) ≤ 0.0011 * (U * |sin r|) := by gcongr
  have k₉ : 0 ≤ X * |sin r| := by positivity
  have k₁₀ : 0 ≤ U * |sin r| := by positivity
  calc |b.rnd (r * H) - sin r| = |(b.rnd (r * H) - r * H) + (r * H - sin r)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem cosPoly_rel (b : Build) {N : ℕ} (h : 3 ≤ N ∧ N ≤ 10) {r : ℝ} (hr : |r| ≤ rTrig) :
    |b.cosPoly N r - cos r| ≤ ((cosPolyErr N / cosMin : ℚ) : ℝ) * |cos r| ∧ 0.7 ≤ cos r := by
  have k₁ := cosPoly_err b (by omega) h.2 hr
  have k₂ := le_cos hr
  have k₃ := cosPolyErr_le h.1 h.2
  have m₁ : (0.7 : ℚ) ≤ cosMin := by decide +kernel
  have E₀ : (0 : ℝ) ≤ (cosPolyErr N : ℚ) := by exact_mod_cast k₃.1
  have M : (0.7 : ℝ) ≤ (cosMin : ℚ) := by
    have : ((0.7 : ℚ) : ℝ) ≤ (cosMin : ℚ) := by exact_mod_cast m₁
    norm_num at this ⊢; exact this
  refine ⟨k₁.trans ?_, by linarith⟩
  rw [abs_of_pos (by linarith)]
  push_cast
  calc ((cosPolyErr N : ℚ) : ℝ) = (cosPolyErr N : ℚ) / (cosMin : ℚ) * (cosMin : ℚ) := by field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- **The kernel**: within its bound of tan, away from a pole (`near`), which a decision guarantees. -/
theorem tan_err (b : Build) {NS NC : ℕ} (hS : 3 ≤ NS ∧ NS ≤ 9) (hC : 3 ≤ NC ∧ NC ≤ 10) {x : ℝ} (hx : IsDouble x)
    (hx' : |x| ≤ 2 ^ 20 + 1) (np : ¬b.tanPole NS x)
    (near : 1.2 * 2 ^ (-109 : ℤ) * max 1 |x| * |b.tan NS NC x| ≤ 1 / 4096) :
    Real.cos x ≠ 0 ∧ |b.tan NS NC x - Real.tan x| ≤ 1.03 * (((tanRel NS NC : ℚ) : ℝ) * |b.tan NS NC x|
      + (1 + b.tan NS NC x ^ 2) * (1.2 * 2 ^ (-109 : ℤ) * max 1 |x|)) := by
  obtain ⟨r₁, r₂, r₃⟩ := reduced_err b hx hx'
  set r := b.reduced x with hr
  set k := b.quarter x with hk
  set A : ℝ := 1.2 * 2 ^ (-109 : ℤ) * max 1 |x| with hA
  have hη := η_pos
  have hU := U_val
  have mx := le_max_left 1 |x|
  have A₁ : 1.2 * 2 ^ (-109 : ℤ) ≤ A := by rw [hA]; exact le_mul_of_one_le_right (by positivity) mx
  have A₂ : A ≤ 1 / 2 ^ 80 := by
    rw [hA]
    have : max 1 |x| ≤ 2 ^ 20 + 1 := max_le (by norm_num) hx'
    calc _ ≤ 1.2 * 2 ^ (-109 : ℤ) * ((2 : ℝ) ^ 20 + 1) := by gcongr
      _ ≤ _ := by norm_num
  have A₀ : 0 < A := lt_of_lt_of_le (by positivity) A₁
  have ηA : η * 2 ^ 200 ≤ A := by
    have h₁ : η * 2 ^ 200 ≤ 1.2 * 2 ^ (-109 : ℤ) := by
      unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      calc (2 : ℝ) ^ (-1075 + ((200 : ℕ) : ℤ)) ≤ 2 ^ (-109 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := by linarith [(by positivity : (0 : ℝ) < 2 ^ (-109 : ℤ))]
    exact h₁.trans A₁
  -- the constants
  set α : ℝ := ((sinPolyErr NS / sinMin + u : ℚ) : ℝ) * 1.002 with hα
  set β : ℝ := ((cosPolyErr NC / cosMin : ℚ) : ℝ) with hβ
  have sm : (0.89 : ℚ) ≤ sinMin ∧ (0.7 : ℚ) ≤ cosMin := by constructor <;> decide +kernel
  have eS := sinPolyErr_le hS.1 hS.2
  have eC := cosPolyErr_le hC.1 hC.2
  have u₀ : (0 : ℚ) < u := by unfold u; norm_num
  have α₀ : 0 ≤ α := by
    have : (0 : ℚ) ≤ sinPolyErr NS / sinMin + u := by have := div_nonneg eS.1 (by linarith [sm.1] : (0 : ℚ) ≤ sinMin); linarith
    have : (0 : ℝ) ≤ ((sinPolyErr NS / sinMin + u : ℚ) : ℝ) := by exact_mod_cast this
    rw [hα]; linarith
  have β₀ : 0 ≤ β := by
    have : (0 : ℚ) ≤ cosPolyErr NC / cosMin := div_nonneg eC.1 (by linarith [sm.2])
    rw [hβ]; exact_mod_cast this
  have α₁ : α ≤ 0.0012 := by
    have : sinPolyErr NS / sinMin + u ≤ 0.0011 := by
      have : sinPolyErr NS / sinMin ≤ 0.0010999 := by rw [div_le_iff₀ (by linarith [sm.1])]; linarith [sm.1, eS.2]
      have : u ≤ 0.0000001 := by unfold u; norm_num
      linarith
    have : ((sinPolyErr NS / sinMin + u : ℚ) : ℝ) ≤ ((0.0011 : ℚ) : ℝ) := by exact_mod_cast this
    rw [hα]; norm_num at this ⊢; linarith
  have β₁ : β ≤ 0.0014 := by
    have : cosPolyErr NC / cosMin ≤ 0.0014 := by rw [div_le_iff₀ (by linarith [sm.2])]; linarith [sm.2, eC.2]
    have : ((cosPolyErr NC / cosMin : ℚ) : ℝ) ≤ ((0.0014 : ℚ) : ℝ) := by exact_mod_cast this
    rw [hβ]; norm_num at this ⊢; exact this
  have R : ((tanRel NS NC : ℚ) : ℝ) = α / 1.002 + β + 2.571 * U := by
    rw [tanRel, hα, hβ]; push_cast; rw [u_cast]; ring
  have s₁ := sinPoly_rel b hS r₁
  obtain ⟨c₁, c₂⟩ := cosPoly_rel b hC r₁
  rw [← hα] at s₁
  rw [← hβ] at c₁
  have slope := rest_slope r₁
  -- y is the argument whose tan the polynomials give
  set y : ℝ := r + k * (π / 2) with hy
  have xy : x - y = -(r - (x - k * (π / 2))) := by rw [hy]; ring
  have δ : |x - y| ≤ 1.0001 * U * |r| + A + 2 * η := by rw [xy, abs_neg]; exact r₃
  obtain ⟨q₁, q₂⟩ := tan_quadrant r k
  -- the value against tan y, and the argument's own rounding there
  set t := b.tan NS NC x with ht
  have value : Real.cos y ≠ 0 ∧ |r| * (1 + Real.tan y ^ 2) ≤ 1.5711 * |Real.tan y|
      ∧ |t - Real.tan y| ≤ 1.0103 * ((α + β) * |Real.tan y|) + 1.003 * (U * |Real.tan y|) + 4 * η := by
    have tv : t = if k % 2 = 1 then b.rnd (-b.cosPoly NC r / b.sinPoly NS r) else b.rnd (b.sinPoly NS r / b.cosPoly NC r) := rfl
    have pole : ¬(k % 2 = 1 ∧ b.sinPoly NS r = 0) := np
    set s := b.sinPoly NS r
    set c := b.cosPoly NC r
    have Cp : |cos r| = cos r := abs_of_pos (by linarith)
    have c₀ : 0.69 ≤ |c| := by
      have h₁ : |cos r| ≤ |c| + |c - cos r| := by
        calc |cos r| = |c - (c - cos r)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have h₂ : β * |cos r| ≤ 0.0014 * |cos r| := by gcongr
      have h₃ := c₁
      rw [Cp] at h₁ h₂ h₃; linarith
    by_cases odd : k % 2 = 1
    · -- −c/s: s is not near 0, as the quotient is not near the bound's limit
      rw [ite_eq_left odd] at tv
      obtain ⟨T₁, T₂⟩ := q₁ odd
      have s₀ : s ≠ 0 := fun h => pole ⟨odd, h⟩
      have qs : |-c / s| * |s| = |c| := by rw [abs_div, abs_neg]; field_simp
      have e := b.rnd_err (-c / s)
      rw [← tv] at e
      set q := -c / s
      have qt : |q| ≤ 1.001 * |t| + 2 * η := by
        have : |q| ≤ |t| + |t - q| := by
          calc |q| = |t - (t - q)| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
        rw [hU] at e; linarith [abs_nonneg t]
      have big : 600 * A ≤ |s| := by
        have h₁ : A * |q| ≤ 0.001 := by
          have : A * |q| ≤ A * (1.001 * |t| + 2 * η) := by gcongr
          have : A * η ≤ 1 * η := by gcongr; exact A₂.trans (by norm_num)
          have : η ≤ 1e-9 := by have := η_le_200; norm_num at this ⊢; linarith
          linarith
        have : 0.69 * A ≤ 0.001 * |s| := by
          calc 0.69 * A ≤ |c| * A := by gcongr
            _ = A * |q| * |s| := by rw [← qs]; ring
            _ ≤ _ := by gcongr
        linarith
      have ηs : η * 2 ^ 200 ≤ |s| := ηA.trans (by linarith)
      have S₁ : |s| ≤ 1.01 * |sin r| := by
        have h₁ : |s| ≤ |sin r| + |s - sin r| := by
          calc |s| = |sin r + (s - sin r)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        have : α * |sin r| ≤ 0.0012 * |sin r| := by gcongr
        norm_num at ηs; linarith
      have Sp : 0 < |sin r| := by have := abs_pos.2 s₀; linarith
      have S₀ := abs_pos.1 Sp
      have s₂ : |s - sin r| ≤ (α + 1e-6 * U) * |sin r| := by
        have : η ≤ 1e-6 * U * |sin r| := by rw [hU]; norm_num at ηs ⊢; linarith
        linarith
      obtain ⟨-, d⟩ := quot_err (n := -c) (N := -cos r) (h := 0) (by rw [add_zero, abs_neg, ← neg_sub', abs_neg]; exact c₁) s₂ S₀ β₀
        (by have := U_pos; linarith) (by rw [hU]; norm_num; linarith) le_rfl
      rw [← T₁, zero_div, add_zero] at d
      set T := Real.tan y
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
      set T := Real.tan y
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
  set T := Real.tan y
  have T₀ := abs_nonneg T
  have t₀ := abs_nonneg t
  have UT : 0 ≤ U * |T| := mul_nonneg U_pos.le T₀
  have abT : (α + β) * |T| ≤ 0.0026 * |T| := by gcongr; linarith
  have U₁ : U * |T| ≤ 0.00001 * |T| := by gcongr; rw [hU]; norm_num
  have Tt : |T| ≤ 1.0027 * |t| + 5 * η := by
    have : |T| ≤ |t| + |t - T| := by
      calc |T| = |t - (t - T)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith
  -- the argument's error is small against the distance to a pole
  have rT : |r| * |T| ≤ 1.5711 := by
    rcases T₀.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : |r| * |T| * |T| ≤ 1.5711 * |T| := by
        have : |r| * T ^ 2 = |r| * |T| * |T| := by rw [← sq_abs T]; ring
        linarith [abs_nonneg r]
      exact le_of_mul_le_mul_right this h
  have rr : |r| ≤ 0.79 := by rw [rTrig_val] at r₁; norm_num at r₁ ⊢; linarith
  have η₁ : η ≤ 1e-9 * A := by norm_num at ηA ⊢; linarith
  have AT : A * |T| ≤ 1.0028 / 4096 := by
    have h₁ : A * |T| ≤ A * (1.0027 * |t| + 5 * η) := by gcongr
    have h₂ : A * η ≤ A * 1e-9 := by gcongr; exact η₁.trans (by have := A₂.trans (by norm_num : (1 : ℝ) / 2 ^ 80 ≤ 1); linarith)
    have h₃ : A ≤ 1e-9 := A₂.trans (by norm_num)
    have h₄ : A * |t| ≤ 1 / 4096 := near
    norm_num at *; linarith
  have small : |x - y| * (1 + |T|) ≤ 1 / 256 := by
    have h₁ : |x - y| * (1 + |T|) ≤ (1.0001 * U * |r| + A + 2 * η) * (1 + |T|) := by gcongr
    have h₂ : η * |T| ≤ 1e-9 * (A * |T|) := by
      calc η * |T| ≤ 1e-9 * A * |T| := by gcongr
        _ = _ := by ring
    have h₃ : U * (|r| * |T|) ≤ U * 1.5711 := by have := U_pos; gcongr
    have h₄ : U * |r| ≤ U * 0.79 := by have := U_pos; gcongr
    have h₅ : A ≤ 1e-9 := A₂.trans (by norm_num)
    rw [hU] at h₁ h₃ h₄
    norm_num at *; linarith
  obtain ⟨cx, m⟩ := tan_move (x := y) (y := x) cy small
  refine ⟨cx, ?_⟩
  change |Real.tan x - T| ≤ 1.01 * (|x - y| * (1 + T ^ 2)) at m
  have T2 : 1 + T ^ 2 ≤ 1.0056 * (1 + t ^ 2) := by
    rw [← sq_abs T, ← sq_abs t]
    have h₁ : |T| ^ 2 ≤ (1.0027 * |t| + 5 * η) ^ 2 := by gcongr
    have h₂ : η ≤ 1e-9 := η₁.trans (by have := A₂.trans (by norm_num : (1 : ℝ) / 2 ^ 80 ≤ 1); linarith)
    nlinarith
  have m₁ : |x - y| * (1 + T ^ 2) ≤ 1.0001 * 1.5711 * (U * |T|) + 1.001 * (A * (1 + T ^ 2)) := by
    have p : 0 ≤ 1 + T ^ 2 := by positivity
    have h₁ : |x - y| * (1 + T ^ 2) ≤ (1.0001 * U * |r| + A + 2 * η) * (1 + T ^ 2) := by gcongr
    have h₂ : U * (|r| * (1 + T ^ 2)) ≤ U * (1.5711 * |T|) := by have := U_pos; gcongr
    have h₃ : η * (1 + T ^ 2) ≤ 1e-9 * A * (1 + T ^ 2) := by gcongr
    have h₄ : 0 ≤ A * (1 + T ^ 2) := by positivity
    linarith
  have m₂ : A * (1 + T ^ 2) ≤ 1.0056 * ((1 + t ^ 2) * A) := by
    calc _ ≤ A * (1.0056 * (1 + t ^ 2)) := by gcongr
      _ = _ := by ring
  have At : A ≤ (1 + t ^ 2) * A := le_mul_of_one_le_left A₀.le (by nlinarith [sq_nonneg t])
  have ab : (α + β) * |T| ≤ 1.0027 * ((α + β) * |t|) + η := by
    calc (α + β) * |T| ≤ (α + β) * (1.0027 * |t| + 5 * η) := by gcongr
      _ = 1.0027 * ((α + β) * |t|) + (α + β) * (5 * η) := by ring
      _ ≤ 1.0027 * ((α + β) * |t|) + 0.0026 * (5 * η) := by gcongr; linarith
      _ ≤ _ := by linarith
  have Ut : U * |T| ≤ 1.0027 * (U * |t|) + η := by
    calc U * |T| ≤ U * (1.0027 * |t| + 5 * η) := by have := U_pos; gcongr
      _ = 1.0027 * (U * |t|) + U * (5 * η) := by ring
      _ ≤ 1.0027 * (U * |t|) + 0.001 * (5 * η) := by gcongr; rw [hU]; norm_num
      _ ≤ _ := by linarith
  have split : 0.998 * (α * |t|) + β * |t| + 2.571 * (U * |t|) ≤ ((tanRel NS NC : ℚ) : ℝ) * |t| := by
    have : 0.998 * α ≤ α / 1.002 := by rw [le_div_iff₀ (by norm_num)]; linarith
    calc _ = (0.998 * α + β + 2.571 * U) * |t| := by ring
      _ ≤ _ := by rw [R]; gcongr
  have p₁ : 0 ≤ α * |t| := by positivity
  have p₂ : 0 ≤ β * |t| := by positivity
  have p₃ : 0 ≤ U * |t| := mul_nonneg U_pos.le t₀
  calc |t - Real.tan x| = |(t - T) - (Real.tan x - T)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by
      have : (α + β) * |t| = α * |t| + β * |t| := by ring
      rw [this] at ab
      generalize ((tanRel NS NC : ℚ) : ℝ) * |t| = r' at *
      generalize (α + β) * |T| = P at *
      generalize U * |T| = V at *
      generalize |x - y| * (1 + T ^ 2) = M at *
      generalize A * (1 + T ^ 2) = W at *
      generalize (1 + t ^ 2) * A = Q at *
      generalize α * |t| = a at *
      generalize β * |t| = c at *
      generalize U * |t| = d at *
      linarith only [v₂, m, m₁, m₂, At, ab, Ut, p₁, p₂, p₃, η₁, A₀, split]

/-! ## The double tier -/

theorem tanSlope_bounds (b : Build) (n : ℕ) (t : ℝ) :
    0.9999 * (1 + t ^ 2) ≤ b.tanSlope n t ∧ b.tanSlope n t ≤ 1.0001 * (1 + t ^ 2) := by
  have hU := U_val
  have hη : η ≤ 1e-9 := by have := η_le_200; norm_num at this ⊢; linarith
  have tt : 0 ≤ t * t := mul_self_nonneg t
  have e := abs_le.1 (b.prod_err n t t)
  rw [abs_of_nonneg tt] at e
  have p₀ : 0 ≤ b.prod n t t := by
    unfold Machine.prod; split_ifs
    · exact tt
    · exact b.rnd_nonneg tt
  have r := abs_le.1 (b.rnd_err (1 + b.prod n t t))
  rw [abs_of_nonneg (by linarith)] at r
  unfold Machine.tanSlope
  rw [hU] at e r
  norm_num at hη
  constructor <;> nlinarith [e.1, e.2, r.1, r.2]

/-- The code's bound, as it is rounded, against its formula. -/
theorem tanBound_ge (b : Build) {Rel AbsX t x : ℝ} (hR : 0 ≤ Rel) (hA : 2 ^ (-109 : ℤ) ≤ AbsX) :
    2 ^ (-500 : ℤ) ≤ b.tanBound Rel AbsX t x
      ∧ 0.99 * (Rel * |t| + (1 + t ^ 2) * (AbsX * max 1 |x|)) ≤ b.tanBound Rel AbsX t x := by
  have hU := U_val
  have hη := η_pos
  have A₀ : 0 < AbsX := lt_of_lt_of_le (by positivity) hA
  have ηA : η ≤ 1e-9 * AbsX := by
    have h₁ := η_le_200
    have : (2 : ℝ) ^ (-109 : ℤ) = 1 / 2 ^ 109 := by norm_num
    rw [this] at hA
    norm_num at h₁ hA ⊢; linarith
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have m₁ : (1 : ℝ) ≤ max 1 |x| := le_max_left _ _
  obtain ⟨s₁, -⟩ := tanSlope_bounds b 46 t
  have T₁ : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have p₁ := prod_ge b 44 hR (abs_nonneg t)
  have s₀ : 0 ≤ b.tanSlope 46 t := by linarith
  have q₁ := rnd_ge b (x := b.tanSlope 46 t * AbsX) (by positivity)
  set q := b.rnd (b.tanSlope 46 t * AbsX) with hq
  have q₂ : 0.9998 * ((1 + t ^ 2) * AbsX) ≤ q := by
    have h₁ : 0.9999 * (1 + t ^ 2) * AbsX ≤ b.tanSlope 46 t * AbsX := by gcongr
    have h₂ : 1 * AbsX ≤ (1 + t ^ 2) * AbsX := by gcongr
    rw [hU] at q₁; norm_num at ηA; linarith
  have q₀ : 0 ≤ q := b.rnd_nonneg (by positivity)
  have m₀ : 0 ≤ max 1 |x| := by linarith
  have p₂ := prod_ge b 45 q₀ m₀
  have p₃ : 0.9997 * ((1 + t ^ 2) * (AbsX * max 1 |x|)) ≤ b.prod 45 q (max 1 |x|) := by
    have h₁ : 0.9998 * ((1 + t ^ 2) * AbsX) * max 1 |x| ≤ q * max 1 |x| := by gcongr
    have h₂ : 1 * (AbsX * 1) ≤ (1 + t ^ 2) * (AbsX * max 1 |x|) := by gcongr
    rw [hU] at p₂; norm_num at ηA; linarith
  have R₀ : 0 ≤ Rel * |t| := by positivity
  have P₀ : 0 ≤ (1 + t ^ 2) * (AbsX * max 1 |x|) := by positivity
  have n₁ : 0 ≤ b.prod 44 Rel |t| := by
    unfold Machine.prod; split_ifs
    · exact R₀
    · exact b.rnd_nonneg R₀
  change 2 ^ (-500 : ℤ) ≤ b.rnd (b.rnd (b.prod 44 Rel |t| + b.prod 45 q (max 1 |x|)) + 1 / 2 ^ 500) ∧ _
    ≤ b.rnd (b.rnd (b.prod 44 Rel |t| + b.prod 45 q (max 1 |x|)) + 1 / 2 ^ 500)
  rw [e]
  have h₂ : 1 * (AbsX * 1) ≤ (1 + t ^ 2) * (AbsX * max 1 |x|) := by gcongr
  generalize b.prod 44 Rel |t| = P at *
  generalize b.prod 45 q (max 1 |x|) = Q at *
  have sum₀ : 0 ≤ P + Q := by linarith
  have r₁ := rnd_ge b sum₀
  have r₀ := b.rnd_nonneg sum₀
  generalize b.rnd (P + Q) = S at *
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have r₂ := rnd_ge b (by linarith : 0 ≤ S + 2 ^ (-500 : ℤ))
    generalize (2 : ℝ) ^ (-500 : ℤ) = τ at *
    generalize (1 + t ^ 2) * (AbsX * max 1 |x|) = X at *
    generalize Rel * |t| = Y at *
    rw [hU] at *; norm_num at ηA; linarith

/-- The polynomial sizes and the constants of `trig_k` at the output's target. -/
structure TanSize where
  NS : ℕ
  NC : ℕ
  Rel : ℝ
  AbsX : ℝ
  hS : 3 ≤ NS ∧ NS ≤ 9
  hC : 3 ≤ NC ∧ NC ≤ 10
  hRel : ((tanRel NS NC : ℚ) : ℝ) ≤ 1.001 * Rel
  hAbsX : 1.2 * 2 ^ (-109 : ℤ) ≤ AbsX

/-- `fp_attempt_tan`: the value and its bound. -/
noncomputable def tanValue (b : Build) (size : TanSize) (x : ℚ) (rd : Reading) : ℝ := b.tan size.NS size.NC (rd.double b x)
noncomputable def tanAttemptBound (b : Build) (size : TanSize) (x : ℚ) (rd : Reading) : ℝ :=
  let t := tanValue b size x rd
  b.fpInputBound rd (b.tanBound size.Rel size.AbsX t (rd.double b x)) (rd.double b x) (b.tanSlope 47 t)

theorem sq_sum_le (a c : ℝ) : (1 + (a + c)) ^ 2 ≤ 3 * (1 + a ^ 2 + c ^ 2) := by
  linarith only [sq_nonneg (1 - a), sq_nonneg (1 - c), sq_nonneg (a - c)]

/-- The input's part of the bound, for an input that is no double exactly. -/
theorem fpInputBound_input (b : Build) {rd : Reading} (h : rd ≠ .exact) {B x slope : ℝ} (s₀ : 0 ≤ slope)
    (hη : 3 * η * (1 + slope) ≤ 0.001 * B) : 0.99 * (1 / 2 ^ 50 * |x| * slope) ≤ b.fpInputBound rd B x slope := by
  cases rd with
  | exact => exact absurd rfl h
  | index p q j =>
    change _ ≤ b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope)
    have hU := U_val
    have hη₀ := η_pos
    have ηs : 0 ≤ η * slope := by positivity
    set Y := 1 / 2 ^ 50 * |x|
    have Y₀ : 0 ≤ Y := by positivity
    have r₀ : 0 ≤ b.rnd Y := b.rnd_nonneg Y₀
    have a₁ := rnd_ge b Y₀
    have a₂ := prod_ge b 12 r₀ s₀
    have a₃ : (Y * (1 - U) - η) * slope ≤ b.rnd Y * slope := by gcongr
    have Ys : 0 ≤ Y * slope := by positivity
    have Q₀ : 0 ≤ b.prod 12 (b.rnd Y) slope := by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    have a₄ := rnd_ge b (by linarith : 0 ≤ B + b.prod 12 (b.rnd Y) slope)
    rw [hU] at a₂ a₃ a₄; linarith

theorem fpInputBound_ge (b : Build) (rd : Reading) {B x slope : ℝ} (hB : IsDouble B) (s₀ : 0 ≤ slope) :
    B ≤ b.fpInputBound rd B x slope := by
  cases rd with
  | exact => exact le_rfl
  | index p q j =>
    change B ≤ b.rnd (B + b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope)
    have r₀ : 0 ≤ b.rnd (1 / 2 ^ 50 * |x|) := b.rnd_nonneg (by positivity)
    have Q₀ : 0 ≤ b.prod 12 (b.rnd (1 / 2 ^ 50 * |x|)) slope := by
      unfold Machine.prod; split_ifs
      · positivity
      · exact b.rnd_nonneg (by positivity)
    calc B = b.rnd B := (b.rnd_eq hB).symm
      _ ≤ _ := b.rnd_mono (by linarith)

set_option maxHeartbeats 1000000 in
/-- **The double tier's result keeps its bound where it decides.** An input that is no double exactly needs a notch of at
most 1 (`near_pole_ok`). -/
theorem tan_double (b : Build) (size : TanSize) {o : Out} (ho : o.Small) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {rd : Reading}
    (hrd : rd.Fits x) (fine : rd = .exact ∨ o.p ≤ o.q) (np : ¬b.tanPole size.NS (rd.double b x)) {j : ℤ}
    (hj : b.fpDecide o (tanValue b size x rd) (tanAttemptBound b size x rd) = some j) :
    KernelResult (tanValue b size x rd) (tanAttemptBound b size x rd) (Real.tan x) ∧ Real.cos x ≠ 0
      ∧ (1 + |Real.tan x|) ^ 2 ≤ 2 ^ 112 * tanAttemptBound b size x rd ∧ 1 + |Real.tan x| ≤ 2 ^ 88 := by
  have hU := U_val
  have hη := η_pos
  -- the double that the tier reads
  have read : IsDouble (rd.double b x) ∧ |rd.double b x| ≤ 2 ^ 20 + 1
      ∧ |rd.double b x - x| ≤ 1 / 2 ^ 50 * |rd.double b x| := by
    cases rd with
    | exact =>
      refine ⟨hrd, ?_, ?_⟩
      · change |(x : ℝ)| ≤ _; linarith
      · change |(x : ℝ) - x| ≤ _; rw [sub_self, abs_zero]; positivity
    | index p q j =>
      obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
      have near := inputDouble_err b p₀ q₀ q₁ j
      have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
      rw [← e'] at near
      refine ⟨b.rnd_double _, ?_, near⟩
      change |b.inputDouble p q j| ≤ _
      have : |b.inputDouble p q j| ≤ |(x : ℝ)| + |b.inputDouble p q j - x| := by
        calc _ = |(x : ℝ) + (b.inputDouble p q j - x)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      linarith
  obtain ⟨X₁, X₂, X₃⟩ := read
  unfold tanAttemptBound at hj ⊢
  unfold tanValue at hj ⊢
  dsimp only at hj ⊢
  set X := rd.double b x with hX
  set t := b.tan size.NS size.NC X with ht
  have td : IsDouble t := by rw [ht]; unfold Machine.tan; dsimp only; split_ifs <;> exact b.rnd_double _
  have t₀ := abs_nonneg t
  have T₁ : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have relU : 2.5 * U ≤ size.Rel := by
    have h₁ : (2571 / 1000 * u : ℚ) ≤ tanRel size.NS size.NC := by
      have sm : (0 : ℚ) ≤ sinMin ∧ (0 : ℚ) ≤ cosMin := by constructor <;> decide +kernel
      have := div_nonneg (sinPolyErr_le size.hS.1 size.hS.2).1 sm.1
      have := div_nonneg (cosPolyErr_le size.hC.1 size.hC.2).1 sm.2
      have : (0 : ℚ) < u := by unfold u; norm_num
      unfold tanRel; linarith
    have h₂ : ((2571 / 1000 * u : ℚ) : ℝ) ≤ ((tanRel size.NS size.NC : ℚ) : ℝ) := by exact_mod_cast h₁
    rw [Rat.cast_mul, u_cast] at h₂
    have := U_pos; have := size.hRel
    push_cast at h₂; linarith
  have R₀ : 0 ≤ size.Rel := le_trans (by have := U_pos; positivity) relU
  have p₀ : (0 : ℝ) < 2 ^ (-109 : ℤ) := by positivity
  have hAbs := size.hAbsX
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 ^ (-109 : ℤ) := ⟨_, rfl⟩
  have ε₁ : ε = 1 / 649037107316853453566312041152512 := by rw [hε]; norm_num
  rw [← hε] at p₀ hAbs
  have A₁ : ε ≤ size.AbsX := by linarith
  have Ab₀ : 0 ≤ size.AbsX := p₀.le.trans A₁
  have P₀ : 0 ≤ (1 + t ^ 2) * (size.AbsX * max 1 |X|) := by positivity
  obtain ⟨b₁, b₂⟩ := tanBound_ge b (t := t) (x := X) R₀ (hε ▸ A₁)
  have Bd : IsDouble (b.tanBound size.Rel size.AbsX t X) := b.rnd_double _
  set B := b.tanBound size.Rel size.AbsX t X
  have B₀ : 0 < B := lt_of_lt_of_le (by positivity) b₁
  obtain ⟨s₁, s₂⟩ := tanSlope_bounds b 47 t
  set slope := b.tanSlope 47 t
  have s₀ : 0 ≤ slope := by linarith
  have up := fpInputBound_ge b rd (x := X) Bd s₀
  set B' := b.fpInputBound rd B X slope with hB'
  have mx : (1 : ℝ) ≤ max 1 |X| := le_max_left _ _
  have mX : max 1 |X| ≤ 2 ^ 20 + 1 := max_le (by norm_num) X₂
  have Rt : 0 ≤ size.Rel * |t| := by positivity
  have Ut : U * |t| ≤ B := by
    have : 2.5 * (U * |t|) ≤ size.Rel * |t| := by rw [← mul_assoc]; gcongr
    have := mul_nonneg U_pos.le t₀
    linarith
  -- what the decision says
  have d := fpDecide_bound b ho td (b₁.trans up) (Ut.trans up) hj
  have q₁ : (1 : ℝ) ≤ o.q := by exact_mod_cast o.hq
  have p₁ : (0 : ℝ) < o.p := by exact_mod_cast o.hp
  have B'₀ : 0 ≤ B' := B₀.le.trans up
  have top : B' ≤ 2 ^ 64 := by
    have h₁ : (o.p : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ho.p_lt.le
    unfold Out.factor at d
    rw [← mul_div_assoc, div_le_iff₀ p₁] at d
    nlinarith
  have one : o.p ≤ o.q → B' ≤ 0.8 := fun h => by
    have h : (o.p : ℝ) ≤ o.q := by exact_mod_cast h
    unfold Out.factor at d
    rw [← mul_div_assoc, div_le_iff₀ p₁] at d
    have : B' * o.p ≤ 0.8 * o.p := by
      calc _ ≤ B' * o.q := by gcongr
        _ ≤ _ := d
    exact le_of_mul_le_mul_right this p₁
  set A : ℝ := 1.2 * ε * max 1 |X| with hA
  have A₀ : 0 < A := by rw [hA]; positivity
  have AB : (1 + t ^ 2) * A ≤ (1 + t ^ 2) * (size.AbsX * max 1 |X|) := by rw [hA]; gcongr
  have A₂ : A ≤ 1.21 * 2 ^ 20 * ε := by
    rw [hA]
    calc _ ≤ 1.2 * ε * ((2 : ℝ) ^ 20 + 1) := by gcongr
      _ ≤ _ := by norm_num; linarith
  have near : A * |t| ≤ 1 / 4096 := by
    have h₁ : A * t ^ 2 ≤ 1.02 * 2 ^ 64 := by linarith
    have h₂ : (A * |t|) ^ 2 ≤ (1 / 4096 : ℝ) ^ 2 := by
      calc (A * |t|) ^ 2 = A * (A * t ^ 2) := by rw [mul_pow, sq_abs]; ring
        _ ≤ (1.21 * 2 ^ 20 * ε) * (1.02 * 2 ^ 64) := by gcongr
        _ ≤ _ := by rw [ε₁]; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h₂
  obtain ⟨cX, k⟩ := tan_err b size.hS size.hC X₁ X₂ np (by rw [← hε]; exact near)
  rw [← hε] at k
  change |t - Real.tan X| ≤ 1.03 * (((tanRel size.NS size.NC : ℚ) : ℝ) * |t| + (1 + t ^ 2) * A) at k
  have k' : |t - Real.tan X| ≤ 1.05 * B := by
    have h₁ : ((tanRel size.NS size.NC : ℚ) : ℝ) * |t| ≤ 1.001 * size.Rel * |t| := by gcongr; exact size.hRel
    refine k.trans ?_
    linarith
  have TX : |Real.tan X| ≤ |t| + 1.05 * B := by
    calc _ = |t - (t - Real.tan X)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have ηT : 1e9 * (η * (1 + t ^ 2)) ≤ 1.02 * B := by
    have h₁ := η_le_200
    have h₃ : ε * (1 + t ^ 2) ≤ 1.02 * B := by
      have : (1 + t ^ 2) * (ε * 1) ≤ (1 + t ^ 2) * (size.AbsX * max 1 |X|) := by gcongr
      linarith
    have h₄ : 1e9 * η ≤ ε := by rw [ε₁]; norm_num at h₁ ⊢; linarith
    have h₅ : 1e9 * η * (1 + t ^ 2) ≤ ε * (1 + t ^ 2) := by gcongr
    linarith
  have ηs : η * slope ≤ 1.0001 * (η * (1 + t ^ 2)) := by
    calc _ ≤ η * (1.0001 * (1 + t ^ 2)) := by gcongr
      _ = _ := by ring
  have η1 : η * 1 ≤ η * (1 + t ^ 2) := by gcongr
  have move : Real.cos x ≠ 0 ∧ |Real.tan X - Real.tan x| ≤ 1.1 * (1 / 2 ^ 50 * |X| * slope) + 0.005 * B := by
      by_cases exact : rd = .exact
      · have : X = x := by rw [hX, exact]; rfl
        rw [this] at cX ⊢
        rw [sub_self, abs_zero]; exact ⟨cX, by positivity⟩
      · have small := one (fine.resolve_left exact)
        have part := fpInputBound_input b exact (B := B) (x := X) s₀ (by norm_num at ηT ⊢; linarith)
        set Y := 1 / 2 ^ 50 * |X| with hY
        have Y₀ : 0 ≤ Y := by positivity
        have Y₁ : Y ≤ 1 / 2 ^ 29 := by
          calc Y ≤ 1 / 2 ^ 50 * ((2 : ℝ) ^ 20 + 1) := by rw [hY]; gcongr
            _ ≤ _ := by norm_num
        have Ys : Y * (1 + t ^ 2) ≤ 1.001 * (Y * slope) := by
          calc _ ≤ Y * (1.001 * slope) := by gcongr; linarith
            _ = _ := by ring
        have Yt : Y * t ^ 2 ≤ 0.9 := by linarith
        have Ya : Y * |t| ≤ 1 / 2 ^ 14 := by
          have h₂ : (Y * |t|) ^ 2 ≤ (1 / 2 ^ 14 : ℝ) ^ 2 := by
            calc (Y * |t|) ^ 2 = Y * (Y * t ^ 2) := by rw [mul_pow, sq_abs]; ring
              _ ≤ 1 / 2 ^ 29 * 0.9 := by gcongr
              _ ≤ _ := by norm_num
          exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h₂
        have B₁ : B ≤ 0.8 := up.trans small
        have xX : |(x : ℝ) - X| ≤ Y := by rw [abs_sub_comm]; exact X₃
        have YT : Y * |Real.tan X| ≤ Y * (|t| + 1.05 * B) := by gcongr
        have YB : Y * B ≤ 1 / 2 ^ 29 * 0.8 := by gcongr
        obtain ⟨cx, m⟩ := tan_move (x := X) (y := x) cX (by
          calc _ ≤ Y * (1 + |Real.tan X|) := by gcongr
            _ ≤ _ := by norm_num at *; linarith)
        have sq : Real.tan X ^ 2 ≤ t ^ 2 + 2.1 * B * |t| + 1.11 * (B * B) := by
          rw [← sq_abs (Real.tan X), ← sq_abs t]
          calc _ ≤ (|t| + 1.05 * B) ^ 2 := by gcongr
            _ ≤ _ := by nlinarith
        have m₁ : |(x : ℝ) - X| * (1 + Real.tan X ^ 2) ≤ Y * (1 + (t ^ 2 + 2.1 * B * |t| + 1.11 * (B * B))) := by gcongr
        have m₂ : Y * (1 + (t ^ 2 + 2.1 * B * |t| + 1.11 * (B * B)))
            = Y * (1 + t ^ 2) + 2.1 * (B * (Y * |t|)) + 1.11 * (B * (Y * B)) := by ring
        have m₃ : B * (Y * |t|) ≤ B * (1 / 2 ^ 14) := by gcongr
        have m₄ : B * (Y * B) ≤ B * (1 / 2 ^ 29 * 0.8) := by gcongr
        refine ⟨cx, ?_⟩
        rw [abs_sub_comm]
        rw [m₂] at m₁
        generalize |Real.tan ↑x - Real.tan X| = D at *
        generalize |(x : ℝ) - X| * (1 + Real.tan X ^ 2) = M at *
        have Ys₀ : 0 ≤ Y * slope := by positivity
        norm_num at m₃ m₄ ⊢
        linarith
  have result : KernelResult t B' (Real.tan x) :=
    fp_result b (f := Real.tan) hrd td Bd b₁ Ut s₀ (by norm_num at ηT ⊢; linarith) (by linarith) (fun _ => move.2)
  refine ⟨result, move.1, ?_⟩
  -- 1 + tan² against the bound
  obtain ⟨-, -, -, c⟩ := result
  have Tx : |Real.tan x| ≤ |t| + 1.2 * B' := by
    calc _ = |t - (t - Real.tan x)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have h₁ : (1 + |Real.tan x|) ^ 2 ≤ 3 * (1 + t ^ 2) + 4.5 * (B' * B') := by
    calc _ ≤ (1 + (|t| + 1.2 * B')) ^ 2 := by gcongr
      _ ≤ 3 * (1 + |t| ^ 2 + (1.2 * B') ^ 2) := sq_sum_le _ _
      _ ≤ _ := by rw [sq_abs]; linarith only [mul_self_nonneg B']
  have h₂ : B' * B' ≤ 2 ^ 64 * B' := by gcongr
  have h₃ : 1 + t ^ 2 ≤ 1.02 * 2 ^ 109 * B' := by
    have : (1 + t ^ 2) * (ε * 1) ≤ (1 + t ^ 2) * (size.AbsX * max 1 |X|) := by gcongr
    have : (1 + t ^ 2) * (ε * 1) ≤ 1.02 * B' := by linarith
    rw [ε₁] at this
    norm_num at this ⊢; linarith
  have h₄ : (1 + |Real.tan x|) ^ 2 ≤ 2 ^ 112 * B' := by norm_num at h₂ h₃ ⊢; linarith
  refine ⟨h₄, (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 ?_⟩
  refine h₄.trans ?_
  calc _ ≤ (2 : ℝ) ^ 112 * 2 ^ 64 := by gcongr
    _ = _ := by norm_num

end Libq
