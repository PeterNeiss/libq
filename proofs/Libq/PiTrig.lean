module

public import Libq.PiCall
public import Libq.SinCos

/-!
# sin and cos of an angle with a factor of π

`pi_trig`: the double tier reduces t = j·A/B half turns exactly in int64, k quarter turns and the rest rem
(|rem| ≤ B/2), and takes r = rem·fl(π/(2B)) within 2.4·U of the reduced angle; its bound adds 2^-50·|r| for that.
The double-double tier takes the same reduction and r as a pair, within 2^-100·|r|, into the radian kernels.
The integer path is `pi_trig_core`, exact where Niven's theorem allows: 0, ±½, ±1.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The double tier -/

/-- `pi_scaled::reduce`: k = the quarter turns of 2·j·A/B, rounded to the nearest from the truncated quotient, and the
rest. -/
def piQuarter (ja : ℤ) (B : ℕ) : ℤ × ℤ :=
  let k := (2 * ja).tdiv B
  let rem := 2 * ja - k * B
  if (B : ℤ) < 2 * rem then (k + 1, rem - B) else if 2 * rem < -(B : ℤ) then (k - 1, rem + B) else (k, rem)

theorem piQuarter_spec (ja : ℤ) {B : ℕ} (hB : 0 < B) :
    2 * ja = (piQuarter ja B).1 * B + (piQuarter ja B).2 ∧ 2 * |(piQuarter ja B).2| ≤ B := by
  have e := Int.tmod_add_tdiv_mul (2 * ja) B
  have h₁ := Int.tmod_lt_of_pos (2 * ja) (show (0 : ℤ) < B by exact_mod_cast hB)
  have h₂ := Int.lt_tmod_of_pos (2 * ja) (show (0 : ℤ) < B by exact_mod_cast hB)
  have key : ∀ x : ℤ, -(B : ℤ) ≤ 2 * x → 2 * x ≤ B → 2 * |x| ≤ B := fun x h₁ h₂ => by
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  unfold piQuarter
  dsimp only
  split_ifs <;> exact ⟨by linarith, key _ (by omega) (by omega)⟩

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- r = rem·fl(π/(2B)), the double tier's sin or cos at k quarter turns and r, and its bound
`Rel·|v| + 2^-50·|r| + tiny`. -/
def piTrigR (rem : ℤ) (B : α) : α := b.rnd (rem * b.rnd ((piDouble : α) / (2 * B)))
def piTrigDouble (NS NC : ℕ) (cosine : Bool) (k rem : ℤ) (B : α) : α :=
  let r := b.piTrigR rem B
  let q := (k + if cosine then 1 else 0) % 4
  let p := if q % 2 = 1 then b.cosPoly NC r else b.sinPoly NS r
  if 2 ≤ q then -p else p
def piTrigBound (Rel v r : α) : α := b.rnd (b.rnd (b.prod 10 Rel |v| + b.prod 11 (1 / 2 ^ 50) |r|) + 1 / 2 ^ 500)

/-- The double-double tier: r = rem·(π/(2B)) as a pair, the radian kernel at r, and its bound with 2^-100·|r| for r. -/
def ddPi : DD α := b.ofFixed (piQ 136) 136
def piTrigPairR (rem : ℤ) (B : α) : DD α := b.ddMulOne (b.ddDiv b.ddPi ⟨2 * B, 0⟩) rem
def piTrigPair (full cosine : Bool) (k rem : ℤ) (B : α) : DD α :=
  let r := b.piTrigPairR rem B
  let q := (k + if cosine then 1 else 0) % 4
  let v := if full then b.fullTrig (q % 2 = 1) r else b.leanTrig (q % 2 = 1) r
  if 2 ≤ q then ddNeg v else v
def piTrigPairBound (Abs Red : α) (rem : ℤ) (B : α) : α :=
  let r := b.piTrigPairR rem B
  b.ddInputBound (.ratio 0 1) (b.ddTrigBound Abs Red r.hi) r.hi 1

end Machine

theorem piTrigBound_ge (b : Build) {Rel v r : ℝ} (hR : 0 ≤ Rel) :
    2 ^ (-500 : ℤ) ≤ b.piTrigBound Rel v r
      ∧ 0.99 * (Rel * |v| + 1 / 2 ^ 50 * |r| + 2 ^ (-500 : ℤ)) ≤ b.piTrigBound Rel v r := by
  have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) :=
    Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e : (1 / 2 ^ 500 : ℝ) = 2 ^ (-500 : ℤ) := by rw [zpow_neg, one_div]; rfl
  have h₁ : 0 ≤ Rel * |v| := by positivity
  have h₂ : 0 ≤ 1 / 2 ^ 50 * |r| := by positivity
  have nn : ∀ n (y z : ℝ), 0 ≤ y * z → 0 ≤ b.prod n y z := fun n y z h => by
    unfold Machine.prod; split_ifs
    · exact h
    · exact b.rnd_nonneg h
  have p₁ := (abs_le.1 (b.prod_err 10 Rel |v|)).1
  have p₂ := (abs_le.1 (b.prod_err 11 (1 / 2 ^ 50) |r|)).1
  have p₃ := nn 10 _ _ h₁
  have p₄ := nn 11 _ _ h₂
  unfold Machine.piTrigBound
  rw [e]
  rw [abs_of_nonneg h₁] at p₁
  rw [abs_of_nonneg h₂] at p₂
  generalize b.prod 10 Rel |v| = P at *
  generalize b.prod 11 (1 / 2 ^ 50) |r| = P' at *
  have s₀ := b.rnd_nonneg (add_nonneg p₃ p₄)
  have s₁ := (abs_le.1 (b.rnd_err (P + P'))).1
  rw [abs_of_nonneg (add_nonneg p₃ p₄)] at s₁
  generalize b.rnd (P + P') = S at *
  have t₀ : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  constructor
  · calc (2 : ℝ) ^ (-500 : ℤ) = b.rnd (2 ^ (-500 : ℤ)) := (b.rnd_eq (isDouble_zpow (by norm_num))).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · have s₂ := (abs_le.1 (b.rnd_err (S + 2 ^ (-500 : ℤ)))).1
    rw [abs_of_nonneg (by linarith)] at s₂
    rw [U_val] at *
    linarith

/-- sin's polynomial at r against sin ρ, for ρ within 3·U·|r| of r: its error relative to the value, and the move. -/
theorem piSin_case (b : Build) {N : ℕ} (hN : 3 ≤ N ∧ N ≤ 9) {Rel : ℝ}
    (hR : ((sinPolyErr N / sinMin : ℚ) : ℝ) ≤ 1.001 * Rel) {r ρ : ℝ} (r₁ : |r| ≤ rTrig) (hd : |r - ρ| ≤ 3 * U * |r|) :
    |b.sinPoly N r - sin ρ| ≤ 1.02 * (Rel * |b.sinPoly N r| + 1 / 2 ^ 50 * |r| + 2 ^ (-500 : ℤ)) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have p₁ := sinPoly_err b (by omega) hN.2 r₁
  have p₂ := le_abs_sin r₁
  obtain ⟨e₀, e₁⟩ := sinPolyErr_le hN.1 hN.2
  have e₀' : (0 : ℝ) ≤ ((sinPolyErr N : ℚ) : ℝ) := by exact_mod_cast e₀
  have e₁' : ((sinPolyErr N : ℚ) : ℝ) ≤ 1 / 1024 := by
    have : ((sinPolyErr N : ℚ) : ℝ) ≤ ((1 / 1024 : ℚ) : ℝ) := Rat.cast_le.2 e₁
    norm_num at this ⊢; exact this
  have hm : ((sinMin : ℚ) : ℝ) = 1 - (102944 / 131072) ^ 2 / 6 := by rw [sinMin]; push_cast; rw [zTrig_val]
  push_cast at hR
  unfold Machine.sinPoly
  set w := r * b.horner b.sinCoef (b.rnd (r * r)) N 0
  set v := b.rnd w
  set ep := ((sinPolyErr N : ℚ) : ℝ)
  set mn := ((sinMin : ℚ) : ℝ)
  have mn₀ : 0.897 ≤ mn := by rw [hm]; norm_num
  have v₁ := b.rnd_err w
  have sr := abs_sin_le_abs (x := r)
  have s₁ := abs_sin_sub_sin_le r ρ
  have A₀ := abs_nonneg r
  -- |w| ≤ (1 + ep)·|r|, and |r| from |v|
  have w₁ : |w| ≤ 1.001 * |r| := by
    have : |w| ≤ |sin r| + |w - sin r| := by
      calc |w| = |sin r + (w - sin r)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have : |r| * ep ≤ |r| * (1 / 1024) := by gcongr
    linarith
  have lower : (mn - 0.0011) * |r| ≤ |v| + η := by
    have : |sin r| ≤ |v| + |v - w| + |w - sin r| := by
      calc |sin r| = |v - (v - w) - (w - sin r)| := by congr 1; ring
        _ ≤ |v - (v - w)| + |w - sin r| := abs_sub _ _
        _ ≤ |v| + |v - w| + |w - sin r| := by gcongr; exact abs_sub _ _
    have : |r| * ep ≤ |r| * (1 / 1024) := by gcongr
    have : U * |w| ≤ U * (1.001 * |r|) := by gcongr
    rw [hU] at *; nlinarith
  have rv : |r| ≤ 1.0013 / mn * (|v| + η) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have epr : ep * |r| ≤ 1.0013 * (ep / mn) * (|v| + η) := by
    calc ep * |r| ≤ ep * (1.0013 / mn * (|v| + η)) := by gcongr
      _ = _ := by ring
  have epm : ep / mn ≤ 1 / 800 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  calc |v - sin ρ| = |(v - w) + (w - sin r) + (sin r - sin ρ)| := by congr 1; ring
    _ ≤ |v - w| + |w - sin r| + |sin r - sin ρ| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (U * (1.001 * |r|) + η) + |r| * ep + 3 * U * |r| := by
        have : U * |w| ≤ U * (1.001 * |r|) := by gcongr
        linarith
    _ ≤ _ := by
        have : 1.0013 * (ep / mn) * (|v| + η) ≤ 1.0013 * (1.001 * Rel) * |v| + 1.0013 * (1 / 800) * η := by
          have : 0 ≤ |v| := abs_nonneg _
          nlinarith
        rw [hU] at *
        nlinarith

/-- cos's polynomial at r against cos ρ, for ρ within 3·U·|r| of r. -/
theorem piCos_case (b : Build) {N : ℕ} (hN : 3 ≤ N ∧ N ≤ 10) {Rel : ℝ}
    (hR : ((cosPolyErr N / cosMin : ℚ) : ℝ) ≤ 1.001 * Rel) {r ρ : ℝ} (r₁ : |r| ≤ rTrig) (hd : |r - ρ| ≤ 3 * U * |r|) :
    |b.cosPoly N r - cos ρ| ≤ 1.02 * (Rel * |b.cosPoly N r| + 1 / 2 ^ 50 * |r| + 2 ^ (-500 : ℤ)) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  obtain ⟨c₁, c₂⟩ := cosPoly_rel b hN r₁
  set e := ((cosPolyErr N / cosMin : ℚ) : ℝ)
  have e₀ : 0 ≤ e := by
    have : (0 : ℚ) ≤ cosPolyErr N / cosMin := by
      have := (cosPolyErr_le hN.1 hN.2).1
      have : (0 : ℚ) < cosMin := by decide +kernel
      positivity
    show (0 : ℝ) ≤ ((cosPolyErr N / cosMin : ℚ) : ℝ)
    exact_mod_cast this
  have e₁ : e ≤ 1 / 600 := by
    have : cosPolyErr N / cosMin ≤ 1 / 600 := by
      have h₁ := (cosPolyErr_le hN.1 hN.2).2
      have h₂ : (7 / 10 : ℚ) ≤ cosMin := by decide +kernel
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h : ((cosPolyErr N / cosMin : ℚ) : ℝ) ≤ ((1 / 600 : ℚ) : ℝ) := Rat.cast_le.2 this
    rw [show ((1 / 600 : ℚ) : ℝ) = 1 / 600 by norm_num] at h
    exact h
  set v := b.cosPoly N r
  have cr : 0 ≤ cos r := by linarith
  have vv : |cos r| ≤ |v| + |v - cos r| := by
    calc |cos r| = |v - (v - cos r)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have k : |v - cos r| ≤ 1.002 * e * |v| := by
    have : |v - cos r| ≤ e * (|v| + |v - cos r|) := c₁.trans (by gcongr)
    have : (1 - e) * |v - cos r| ≤ e * |v| := by linarith
    have : |v - cos r| ≤ e * |v| / (1 - e) := by rw [le_div_iff₀ (by linarith)]; linarith
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ e * |v| := by positivity
    nlinarith
  have s₁ := abs_cos_sub_cos_le r ρ
  calc |v - cos ρ| = |(v - cos r) + (cos r - cos ρ)| := by congr 1; ring
    _ ≤ |v - cos r| + |cos r - cos ρ| := abs_add_le _ _
    _ ≤ 1.002 * e * |v| + 3 * U * |r| := by linarith
    _ ≤ _ := by
        have t : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
        have : 1.002 * e * |v| ≤ 1.002 * (1.001 * Rel) * |v| := by gcongr
        have R₀ : 0 ≤ Rel := by linarith
        have : 0 ≤ Rel * |v| := mul_nonneg R₀ (abs_nonneg v)
        rw [hU] at *; nlinarith [abs_nonneg r, abs_nonneg v]

/-- r = rem·fl(π/(2B)) against the reduced angle π·rem/(2B): within 3·U·|r|, and |r| ≤ r_trig. -/
theorem piTrigR_err (b : Build) {rem : ℤ} {B : ℕ} (hB : 0 < B) (hB' : B < 2 ^ 52) (hr : 2 * |rem| ≤ B) :
    |b.piTrigR rem B - π * rem / (2 * B)| ≤ 3 * U * |b.piTrigR rem B| ∧ |b.piTrigR rem B| ≤ rTrig := by
  have hU := U_val; have U₀ := U_pos; have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  have B₀ : (0 : ℝ) < B := by exact_mod_cast hB
  have B₁ : (B : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hB'.le
  have rB : 2 * |(rem : ℝ)| ≤ B := by exact_mod_cast hr
  have hR := rTrig_val
  rcases eq_or_ne rem 0 with rfl | hn
  · have : b.piTrigR 0 B = 0 := by unfold Machine.piTrigR; rw [Int.cast_zero, zero_mul, b.rnd_eq isDouble_zero]
    rw [this]; simp [hR]; norm_num
  have low : ∀ {z : ℝ}, 1 / 2 ^ 54 ≤ z → 2 ^ (-900 : ℤ) ≤ z := fun {z} h => by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 54 := by
      rw [show (-900 : ℤ) = -((900 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  have n₁ : (1 : ℝ) ≤ |(rem : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have P : Rel ((piDouble : ℚ) : ℝ) π 0.36 := ⟨pi_pos, by
    have := piDouble_near
    have : 1.104 * U ≤ 0.36 * U * π := by nlinarith
    linarith⟩
  have B2 : Rel (2 * (B : ℝ)) (2 * B) 0 := Rel.refl (by positivity)
  have c := (P.div B2 (by norm_num) (by norm_num)).rnd b (by norm_num)
    (low (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith))
  have m := ((Rel.refl (by positivity : (0 : ℝ) < |(rem : ℝ)|)).mul c (by norm_num) (by norm_num)).rnd b (by norm_num)
    (low (by
      have : (1 : ℝ) / 2 ^ 54 ≤ π / (2 * B) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      nlinarith))
  have sgn : |b.piTrigR rem B - π * rem / (2 * B)|
        = |b.rnd (|(rem : ℝ)| * b.rnd (((piDouble : ℚ) : ℝ) / (2 * B))) - |(rem : ℝ)| * (π / (2 * B))|
      ∧ |b.piTrigR rem B| = |b.rnd (|(rem : ℝ)| * b.rnd (((piDouble : ℚ) : ℝ) / (2 * B)))| := by
    unfold Machine.piTrigR
    have e : π * rem / (2 * B) = rem * (π / (2 * B)) := by ring
    rw [e]
    rcases le_or_gt 0 (rem : ℝ) with h | h
    · rw [abs_of_nonneg h]; exact ⟨rfl, rfl⟩
    · have e₁ : (rem : ℝ) * b.rnd (((piDouble : ℚ) : ℝ) / (2 * B))
          = -(|(rem : ℝ)| * b.rnd (((piDouble : ℚ) : ℝ) / (2 * B))) := by rw [abs_of_neg h]; ring
      have e₂ : (rem : ℝ) * (π / (2 * B)) = -(|(rem : ℝ)| * (π / (2 * B))) := by rw [abs_of_neg h]; ring
      rw [e₁, b.rnd_neg, e₂]
      constructor
      · rw [show ∀ a c : ℝ, -a - -c = -(a - c) from fun a c => by ring, abs_neg]
      · rw [abs_neg]
  obtain ⟨s₁, s₂⟩ := sgn
  set w := b.rnd (|(rem : ℝ)| * b.rnd (((piDouble : ℚ) : ℝ) / (2 * B)))
  set Y := |(rem : ℝ)| * (π / (2 * B)) with hY
  have Y₁ : Y ≤ π / 4 := by
    rw [hY, show π / 4 = B / 2 * (π / (2 * B)) by field_simp; ring]
    gcongr; linarith
  have E := m.err
  have Y₀ := m.pos
  obtain ⟨w₁, w₂⟩ := m.bounds (by norm_num)
  have wp : 0 < w := lt_of_lt_of_le (by positivity) w₁
  rw [s₁, s₂, abs_of_pos wp]
  constructor
  · calc |w - Y| ≤ (0 + (0.36 + 0 + 0.002 + 1.001) + 0.001 + 1.001) * U * Y := E
      _ ≤ 3 * U * w := by
          have : 2.4 * U * Y ≤ 2.4 * U * (w / 0.9999999) := by
            gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
          rw [hU] at *; norm_num at *; nlinarith
  · rw [hR]; nlinarith

theorem cosPoly_double (b : Build) {N : ℕ} (hN : 2 ≤ N) (r : ℝ) : IsDouble (b.cosPoly N r) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  unfold Machine.cosPoly; rw [Machine.horner]; exact b.rnd_double _

set_option maxHeartbeats 2000000 in
/-- **sin and cos on the double tier** of t = j·A/B half turns, for 0 < B < 2^52: within `pi_trig_double`'s bound. -/
theorem piTrig_kernel (b : Build) (size : TrigSize) (cosine : Bool) (ja : ℤ) {B : ℕ} (hB : 0 < B) (hB' : B < 2 ^ 52) :
    KernelResult (b.piTrigDouble size.NS size.NC cosine (piQuarter ja B).1 (piQuarter ja B).2 B)
      (b.piTrigBound size.Rel (b.piTrigDouble size.NS size.NC cosine (piQuarter ja B).1 (piQuarter ja B).2 B)
        (b.piTrigR (piQuarter ja B).2 B)) (piTrigValue cosine (ja / B)) := by
  have hU := U_val; have U₀ := U_pos
  obtain ⟨e2, rb⟩ := piQuarter_spec ja hB
  obtain ⟨d, r₁⟩ := piTrigR_err b hB hB' rb
  set k := (piQuarter ja B).1
  set rem := (piQuarter ja B).2
  set r := b.piTrigR rem B
  have B₀ : (0 : ℝ) < B := by exact_mod_cast hB
  set n : ℤ := k + if cosine then 1 else 0 with hn
  have ey : piTrigValue cosine (ja / B) = sin (π * rem / (2 * B) + n * (π / 2)) := by
    unfold piTrigValue
    have h2 : (2 * ja : ℝ) = k * B + rem := by exact_mod_cast e2
    congr 1
    rw [hn]; push_cast
    have : (ja : ℝ) = (k * B + rem) / 2 := by linarith
    rw [this]; field_simp; ring
  -- what the code's Rel covers
  have nn : ∀ q : ℚ, 0 ≤ q → (0 : ℝ) ≤ q := fun q h => by exact_mod_cast h
  have u₀ : (0 : ℚ) ≤ u := by unfold u; norm_num
  have smin : (0 : ℚ) < sinMin := by decide +kernel
  have cmin : (0 : ℚ) < cosMin := by decide +kernel
  have zt : (0 : ℚ) ≤ zTrig := by unfold zTrig; positivity
  have hRs : ((sinPolyErr size.NS / sinMin : ℚ) : ℝ) ≤ 1.001 * size.Rel := by
    refine le_trans ?_ size.hRel
    have : sinPolyErr size.NS / sinMin ≤ trigRel size.NS size.NC := by
      refine le_trans ?_ (le_max_left _ _)
      have : 0 ≤ u / sinMin := by positivity
      linarith
    exact_mod_cast this
  have hRc : ((cosPolyErr size.NC / cosMin : ℚ) : ℝ) ≤ 1.001 * size.Rel := by
    refine le_trans ?_ size.hRel
    have : cosPolyErr size.NC / cosMin ≤ trigRel size.NS size.NC := by
      refine le_trans ?_ (le_max_right _ _)
      have : 0 ≤ u * zTrig / cosMin := by positivity
      linarith
    exact_mod_cast this
  have Rmin : 2 * U ≤ 1.001 * size.Rel := by
    refine le_trans ?_ size.hRel
    have : (2 : ℚ) * u ≤ trigRel size.NS size.NC := by
      refine le_trans ?_ (le_max_left _ _)
      have e₀ := (sinPolyErr_le size.hS.1 size.hS.2).1
      have : u ≤ u / sinMin := by
        rw [le_div_iff₀ smin]
        have : sinMin ≤ 1 := by decide +kernel
        nlinarith
      have : 0 ≤ sinPolyErr size.NS / sinMin := by positivity
      linarith
    have := Rat.cast_le (K := ℝ) |>.2 this
    push_cast at this; rw [u_cast] at this; exact this
  have sc := piSin_case b size.hS hRs r₁ d
  have cc := piCos_case b size.hC hRc r₁ d
  have R₀ : 0 ≤ size.Rel := by linarith
  -- the quadrant
  have key : ∀ (p Y : ℝ), IsDouble p → |p - Y| ≤ 1.02 * (size.Rel * |p| + 1 / 2 ^ 50 * |r| + 2 ^ (-500 : ℤ)) →
      ∀ c : Prop, [Decidable c] → KernelResult (if c then -p else p) (b.piTrigBound size.Rel (if c then -p else p) r)
        (if c then -Y else Y) := fun p Y hp e c _ => by
    have av : |if c then -p else p| = |p| := by split_ifs <;> simp
    have dv : |(if c then -p else p) - (if c then -Y else Y)| = |p - Y| := by
      split_ifs
      · rw [show -p - -Y = -(p - Y) by ring, abs_neg]
      · rfl
    obtain ⟨g₁, g₂⟩ := piTrigBound_ge b (v := if c then -p else p) (r := r) R₀
    rw [av] at g₂
    refine ⟨by split_ifs; exacts [hp.neg, hp], g₁, ?_, ?_⟩
    · rw [av]
      have : 0 ≤ 1 / 2 ^ 50 * |r| + 2 ^ (-500 : ℤ) := by positivity
      nlinarith [abs_nonneg p]
    · rw [dv]
      have : 0 ≤ size.Rel * |p| + 1 / 2 ^ 50 * |r| + 2 ^ (-500 : ℤ) := by positivity
      linarith
  rw [ey, sin_quadrant]
  unfold Machine.piTrigDouble
  dsimp only
  rw [← hn]
  by_cases h₁ : n % 4 % 2 = 1
  · simp only [h₁, ↓reduceIte]
    exact key _ _ (cosPoly_double b (by have := size.hC.1; omega) r) cc (2 ≤ n % 4)
  · simp only [h₁, ↓reduceIte]
    exact key _ _ (b.rnd_double _) sc (2 ≤ n % 4)

/-! ## The double-double tier -/

theorem isDouble_two_mul_nat {B : ℕ} (h : B < 2 ^ 52) : IsDouble (2 * (B : ℝ)) := by
  have := short_double (k := B) (m := 1) (e := 1) (by
    rw [abs_one, mul_one, Nat.abs_cast]; exact_mod_cast (h.le.trans (by norm_num))) (by norm_num)
  convert this using 1; norm_num; ring

/-- r as a pair, against the reduced angle π·rem/(2B): within 2^-100·|r| and a few least doubles, and |r| ≤ 1. -/
theorem piTrigPairR_err (b : Build) {rem : ℤ} {B : ℕ} (hB : 0 < B) (hB' : B < 2 ^ 52) (hr : 2 * |rem| ≤ B) :
    (b.piTrigPairR rem B).Ok ∧ |(b.piTrigPairR rem B).val - π * rem / (2 * B)| ≤ 1 / 2 ^ 100 * |(b.piTrigPairR rem B).hi| + 8 * η
      ∧ |(b.piTrigPairR rem B).hi| ≤ 1 := by
  have hU := U_val; have hη := η_pos; have hη' := η_le_200
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  have B₀ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have B₁ : (B : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hB'.le
  have rB : 2 * |(rem : ℝ)| ≤ B := by exact_mod_cast hr
  have R₀ := abs_nonneg (rem : ℝ)
  -- π as a pair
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
  have Ph : |P.hi| ≤ 3.16 ∧ 3.13 ≤ |P.hi| := by
    have h₁ := p₁.hi_le
    have h₂ := p₁.val_le
    rw [hU] at h₁ h₂; obtain ⟨h₃, h₄⟩ := Pv
    have := abs_nonneg P.hi
    constructor <;> [skip; skip] <;> norm_num at h₁ h₂ ⊢ <;> linarith
  -- π/(2B)
  have B2 : IsDouble (2 * (B : ℝ)) := isDouble_two_mul_nat hB'
  have yo : (⟨2 * (B : ℝ), 0⟩ : DD ℝ).Ok := .of B2
  have big : ∀ {z : ℝ}, 1 ≤ z → (2 : ℝ) ^ (-400 : ℤ) ≤ z := fun h =>
    (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans h
  obtain ⟨c₁, c₂⟩ := b.ddDiv_err p₁ yo (.inr (big (by linarith [Ph.2])))
    (by dsimp only; rw [abs_of_pos (by linarith)]; exact big (by linarith))
    (by
      dsimp only; rw [abs_of_pos (by linarith)]
      calc 2 * (B : ℝ) ≤ 2 ^ (53 : ℤ) := by norm_num; linarith
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  set c := b.ddDiv P ⟨2 * (B : ℝ), 0⟩
  have yv : (⟨2 * (B : ℝ), 0⟩ : DD ℝ).val = 2 * B := by simp [DD.val]
  rw [yv, hU] at c₂
  -- the scaled product: s = c·(2B) is π, and rem/(2B) at most 1/4
  set τ : ℝ := (rem : ℝ) / (2 * B) with hτ
  have τ₁ : |τ| ≤ 1 / 4 := by
    rw [hτ, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * B), div_le_iff₀ (by linarith)]; linarith
  have T₀ := abs_nonneg τ
  have remτ : (rem : ℝ) = τ * (2 * B) := by rw [hτ]; field_simp
  have cv : |c.val * (2 * B) - π| ≤ 75 / 2 ^ 106 := by
    have t : |c.val * (2 * B) - π| ≤ |c.val * (2 * B) - P.val| + |P.val - π| := by
      calc _ = |(c.val * (2 * B) - P.val) + (P.val - π)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have : 21.5 * (1 / 2 ^ 53 * (1 / 2 ^ 53)) * |P.hi| ≤ 21.5 * (1 / 2 ^ 53 * (1 / 2 ^ 53)) * 3.16 := by gcongr; exact Ph.1
    norm_num at *; linarith
  have ch : |c.hi| * (2 * B) ≤ 3.2 := by
    have h₁ := c₁.hi_le
    have h₂ : |c.val| * (2 * B) = |c.val * (2 * B)| := by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * B)]
    have h₃ := abs_sub_abs_le_abs_sub (c.val * (2 * B)) π
    rw [abs_of_pos pi_pos] at h₃
    have h₄ : |c.hi| * (2 * B) ≤ (1 + 2 * U) * |c.val| * (2 * B) := by
      gcongr
    have : (75 : ℝ) / 2 ^ 106 ≤ 1 / 2 ^ 20 := by norm_num
    have h₅ : |c.val| * (2 * B) ≤ 3.1417 := by rw [h₂]; linarith
    have h₆ : 0 ≤ |c.val| * (2 * B) := by positivity
    calc _ ≤ _ := h₄
      _ = (1 + 2 * U) * (|c.val| * (2 * B)) := by ring
      _ ≤ _ := by rw [hU]; norm_num at *; linarith
  -- the product with rem
  have rd : IsDouble (rem : ℝ) := by
    have := short_double (k := rem) (m := 1) (e := 0) (by
      rw [abs_one, mul_one]; have : (B : ℤ) < 2 ^ 52 := by exact_mod_cast hB'
      norm_num; omega) (by norm_num)
    simpa using this
  obtain ⟨r₁, r₂⟩ := b.ddMulOne_err c₁ rd
  change (b.piTrigPairR rem B).Ok at r₁
  change |(b.piTrigPairR rem B).val - _| ≤ _ at r₂
  set r := b.piTrigPairR rem B
  have e₁ : |c.hi| * |(rem : ℝ)| ≤ 3.2 * |τ| := by
    rw [remτ, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * B)]
    calc _ = |c.hi| * (2 * B) * |τ| := by ring
      _ ≤ _ := by gcongr
  have e₂ : |c.val * rem - π * rem / (2 * B)| ≤ 75 / 2 ^ 106 * |τ| := by
    have : c.val * rem - π * rem / (2 * B) = (c.val * (2 * B) - π) * τ := by rw [remτ]; field_simp
    rw [this, abs_mul]; gcongr
  have e₃ : |r.val - π * rem / (2 * B)| ≤ 85 / 2 ^ 106 * |τ| + 4 * η := by
    have t : |r.val - π * rem / (2 * B)| ≤ |r.val - c.val * rem| + |c.val * rem - π * rem / (2 * B)| := by
      calc _ = |(r.val - c.val * rem) + (c.val * rem - π * rem / (2 * B))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [UU_val] at r₂
    generalize |c.hi| * |(rem : ℝ)| = z at e₁ r₂
    linarith
  have ρ : |π * rem / (2 * B)| = π * |τ| := by
    rw [show π * rem / (2 * B) = π * τ by rw [hτ]; ring, abs_mul, abs_of_pos pi_pos]
  have v₁ := abs_sub_abs_le_abs_sub r.val (π * rem / (2 * B))
  have v₂ := abs_sub_abs_le_abs_sub (π * rem / (2 * B)) r.val
  rw [abs_sub_comm (π * rem / (2 * B)), ρ] at v₂
  rw [ρ] at v₁
  have h₁ := r₁.hi_le
  have h₂ := r₁.val_le
  have πτ : 3.14 * |τ| ≤ π * |τ| ∧ π * |τ| ≤ 3.15 * |τ| := by constructor <;> gcongr <;> linarith
  refine ⟨r₁, ?_, ?_⟩
  · rw [hU] at h₂; norm_num at *; linarith
  · rw [hU] at h₁; norm_num at *; linarith

theorem piTrigPair_result (b : Build) (size : DdTrigSize) (cosine : Bool) (ja : ℤ) {B : ℕ} (hB : 0 < B) (hB' : B < 2 ^ 52)
    (full : Bool) :
    DdResult (b.piTrigPair full cosine (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
      (b.piTrigPairBound (size.Abs full) size.Red (piQuarter ja B).2 (B : ℝ)) (piTrigValue cosine (ja / B)) := by
  have hU := U_val; have hη := η_pos; have hη' := η_le_200
  obtain ⟨e2, rb⟩ := piQuarter_spec ja hB
  obtain ⟨r₁, r₂, r₃⟩ := piTrigPairR_err b hB hB' rb
  set k := (piQuarter ja B).1
  set rem := (piQuarter ja B).2
  have B₀ : (0 : ℝ) < B := by exact_mod_cast hB
  set n : ℤ := k + if cosine then 1 else 0 with hn
  have ey : piTrigValue cosine (ja / B) = sin (π * rem / (2 * B) + n * (π / 2)) := by
    unfold piTrigValue
    have h2 : (2 * ja : ℝ) = k * B + rem := by exact_mod_cast e2
    congr 1
    rw [hn]; push_cast
    have : (ja : ℝ) = (k * B + rem) / 2 := by linarith
    rw [this]; field_simp; ring
  unfold Machine.piTrigPair Machine.piTrigPairBound
  dsimp only
  rw [← hn, ey, sin_quadrant]
  set r := b.piTrigPairR rem (B : ℝ)
  set ρ := π * rem / (2 * B)
  set odd : Bool := decide (n % 4 % 2 = 1) with hodd
  have M₁ := le_max_left 1 |r.hi|
  set M := max 1 |r.hi| with hM
  obtain ⟨s₁, s₂, s₃⟩ := (⟨size.hLean, size.hFull, size.hRed⟩ : _ ∧ _ ∧ _)
  have R₀ : 0 ≤ size.Red := le_trans (by positivity) s₃
  have A₀ : 0 ≤ size.Abs full := by cases full <;> [exact le_trans (by norm_num) s₁; exact le_trans (by positivity) s₂]
  have small : |r.hi| ≤ 2 ^ 20 + 1 := by linarith
  -- the kernel at r
  have kernel : (if full then b.fullTrig odd r else b.leanTrig odd r).Ok
      ∧ |(if full then b.fullTrig odd r else b.leanTrig odd r).val - sin (r.val + (if odd then 1 else 0) * (π / 2))|
        ≤ size.Abs full + size.Red * M := by
    have red : 3.02 / 2 ^ 106 * M ≤ size.Red * M := by gcongr
    cases full
    · obtain ⟨k₁, k₂⟩ := leanTrig_err b odd r₁ small
      exact ⟨k₁, k₂.trans (add_le_add s₁ red)⟩
    · obtain ⟨k₁, k₂⟩ := fullTrig_err b odd r₁ small
      exact ⟨k₁, k₂.trans (add_le_add s₂ red)⟩
  obtain ⟨k₁, k₂⟩ := kernel
  set v := if full then b.fullTrig odd r else b.leanTrig odd r
  -- the bound as the code rounds it
  have RM : 3.02 / 2 ^ 106 * 1 ≤ size.Red * M := mul_le_mul s₃ M₁ zero_le_one R₀
  have bound : 0.999 * (size.Abs full + size.Red * M) + 990 * η ≤ b.ddTrigBound (size.Abs full) size.Red r.hi :=
    ddTrigBound_ge b A₀ s₃
  have total := ddInputBound_ge b (.ratio 0 1) (x := r.hi) (slope := 1) zero_le_one
    (bound := b.ddTrigBound (size.Abs full) size.Red r.hi) (by norm_num at hη' RM ⊢; linarith)
  have rel : ((DdReading.rel (.ratio 0 1) : ℚ) : ℝ) = 1 / 2 ^ 100 := by norm_num [DdReading.rel]
  rw [mul_one, rel] at total
  set A := b.ddInputBound (.ratio 0 1) (b.ddTrigBound (size.Abs full) size.Red r.hi) r.hi 1
  have q₀ : 0 ≤ 1 / 2 ^ 100 * |r.hi| := by positivity
  have move : |sin (r.val + (if odd then 1 else 0) * (π / 2)) - sin (ρ + (if odd then 1 else 0) * (π / 2))| ≤ |r.val - ρ| := by
    convert abs_sin_sub_sin_le (r.val + (if odd then 1 else 0) * (π / 2)) (ρ + (if odd then 1 else 0) * (π / 2)) using 2; ring
  have close : |v.val - sin (ρ + (if odd then 1 else 0) * (π / 2))| ≤ 1.2 * A := by
    calc _ = |(v.val - sin (r.val + (if odd then 1 else 0) * (π / 2)))
          + (sin (r.val + (if odd then 1 else 0) * (π / 2)) - sin (ρ + (if odd then 1 else 0) * (π / 2)))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have quarter : sin (ρ + (if odd then 1 else 0) * (π / 2)) = if n % 4 % 2 = 1 then cos ρ else sin ρ := by
    by_cases h : n % 4 % 2 = 1
    · rw [show odd = true from hodd.trans (decide_eq_true h), ite_eq_left h, ite_eq_left rfl, one_mul, sin_add_pi_div_two]
    · rw [show odd = false from hodd.trans (decide_eq_false h), ite_eq_right h, ite_eq_right (by simp), zero_mul, add_zero]
  rw [quarter] at close
  have A₁ : 0 ≤ A := by linarith
  generalize (if n % 4 % 2 = 1 then cos ρ else sin ρ) = Y at close ⊢
  split_ifs with h₂
  · refine ⟨k₁.neg, A₁, ?_⟩
    have nv : (Machine.ddNeg v).val = -v.val := by unfold DD.val Machine.ddNeg; ring
    rw [nv, show ∀ a c : ℝ, -a - -c = -(a - c) from fun a c => by ring, abs_neg]
    exact close
  · exact ⟨k₁, A₁, close⟩

/-! ## The exact values -/

/-- `twice_sin`, `twice_cos`: 2·sin and 2·cos at m·30°, 3 for the irrational ±√3. -/
def twiceSin : List ℤ := [0, 1, 3, 2, 3, 1, 0, -1, 3, -2, 3, -1]
def twiceCos : List ℤ := [2, 3, 1, 0, -1, 3, -2, 3, -1, 0, 1, 3]

/-- `pi_trig_core::exact`: where 6t = 6·num/den is an integer m (mod 12) and the table's value is rational. -/
def piTrigExact (cosine : Bool) (num : ℤ) (den : ℕ) : Option ℚ :=
  if (6 * num) % den = 0 then
    let v := (if cosine then twiceCos else twiceSin).getD ((6 * num / den) % 12).toNat 0
    if v = 3 then none else some (v / 2)
  else none

theorem twiceCos_shift : ∀ m < 12, twiceCos.getD m 0 = twiceSin.getD ((m + 3) % 12) 0 := by decide

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem sin_sixth (m : ℕ) (m₁ : m < 12) (h : twiceSin.getD m 0 ≠ 3) :
    sin (π * (m : ℝ) / 6) = (twiceSin.getD m 0 : ℝ) / 2 := by
  have s6 := sin_pi_div_six
  interval_cases m <;> simp only [twiceSin, List.getD_cons_succ, List.getD_cons_zero] at h ⊢ <;> (try norm_num at h) <;>
    push_cast <;>
    first
    | (rw [show π * 0 / 6 = 0 by ring, sin_zero] <;> norm_num)
    | (rw [show π * 1 / 6 = π / 6 by ring, s6] <;> norm_num)
    | (rw [show π * 3 / 6 = π / 2 by ring, sin_pi_div_two] <;> norm_num)
    | (rw [show π * 5 / 6 = π - π / 6 by ring, sin_pi_sub, s6] <;> norm_num)
    | (rw [show π * 6 / 6 = π by ring, sin_pi] <;> norm_num)
    | (rw [show π * 7 / 6 = π / 6 + π by ring, sin_add_pi, s6] <;> norm_num)
    | (rw [show π * 9 / 6 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two] <;> norm_num)
    | (rw [show π * 11 / 6 = -(π / 6) + 2 * π by ring, sin_add_two_pi, sin_neg, s6] <;> norm_num)

/-- sin(π·M/6) from the table, where it is rational. -/
theorem sin_mul_pi_div_six (M : ℤ) (h : twiceSin.getD (M % 12).toNat 0 ≠ 3) :
    sin (π * M / 6) = (twiceSin.getD (M % 12).toNat 0 : ℝ) / 2 := by
  have hm₀ : 0 ≤ M % 12 := Int.emod_nonneg M (by norm_num)
  have hm₁ : M % 12 < 12 := Int.emod_lt_of_pos M (by norm_num)
  have e : π * M / 6 = π * ((M % 12).toNat : ℝ) / 6 + ((M / 12 : ℤ) : ℝ) * (2 * π) := by
    have : (M : ℝ) = ((M % 12).toNat : ℝ) + 12 * ((M / 12 : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv M 12
      have t : (((M % 12).toNat : ℤ) : ℝ) = ((M % 12 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hm₀]
      push_cast at t ⊢; rw [t]; exact_mod_cast this.symm
    rw [this]; ring
  rw [e, sin_add_int_mul_two_pi]
  exact sin_sixth _ (by omega) h

/-- **Niven's values**: where `pi_trig_core::exact` answers, it is the true value. -/
theorem piTrigExact_spec (cosine : Bool) {num : ℤ} {den : ℕ} (hd : 0 < den) {r : ℚ}
    (h : piTrigExact cosine num den = some r) : piTrigValue cosine (num / den) = r := by
  unfold piTrigExact at h
  by_cases h₁ : (6 * num) % den = 0
  swap
  · simp [h₁] at h
  simp only [h₁, ↓reduceIte] at h
  set M := 6 * num / den
  by_cases h₂ : (if cosine then twiceCos else twiceSin).getD (M % 12).toNat 0 = 3
  · simp only [h₂, ↓reduceIte, reduceCtorEq] at h
  simp only [h₂, ↓reduceIte, Option.some.injEq] at h
  subst h
  have hM : 6 * num = M * den := by
    rw [mul_comm M (den : ℤ)]; exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h₁)).symm
  have d₀ : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have t : (num / den : ℝ) = M / 6 := by
    have : (6 * num : ℝ) = M * den := by exact_mod_cast hM
    field_simp; linarith
  unfold piTrigValue
  rw [t]
  have m₀ : 0 ≤ M % 12 := Int.emod_nonneg M (by norm_num)
  have m₁ : M % 12 < 12 := Int.emod_lt_of_pos M (by norm_num)
  cases cosine
  · simp only [Bool.false_eq_true, ite_false, zero_mul, add_zero] at h₂ ⊢
    rw [show π * (M / 6 : ℝ) = π * M / 6 by ring, sin_mul_pi_div_six M h₂]; push_cast; ring
  · simp only [ite_true, one_mul] at h₂ ⊢
    have sh := twiceCos_shift (M % 12).toNat (by omega)
    have e₃ : ((M % 12).toNat + 3) % 12 = ((M + 3) % 12).toNat := by omega
    rw [sh, e₃] at h₂ ⊢
    rw [show π * (M / 6 : ℝ) + π / 2 = π * ((M + 3 : ℤ) : ℝ) / 6 by push_cast; ring, sin_mul_pi_div_six (M + 3) h₂]
    push_cast; ring

/-! ## The values' distance from 0 -/

/-- Jordan: |sin(π·u)| ≥ 2·|u − K| for an integer K within ½ of u. -/
theorem sin_pi_gap {u : ℝ} {K : ℤ} (h : |u - K| ≤ 1 / 2) : 2 * |u - K| ≤ |sin (π * u)| := by
  have π₀ := pi_pos
  have e : π * u = π * (u - K) + K * π := by ring
  rw [e, sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  set x := π * (u - K)
  have x₁ : |x| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos π₀]; nlinarith [abs_nonneg (u - K)]
  have k : 2 / π * |x| ≤ |sin x| := by
    rcases le_total 0 x with h₀ | h₀
    · rw [abs_of_nonneg h₀] at x₁ ⊢
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith))]
      exact mul_le_sin h₀ x₁
    · rw [abs_of_nonpos h₀] at x₁ ⊢
      have s₀ : 0 ≤ sin (-x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have := mul_le_sin (x := -x) (by linarith) x₁
      rw [sin_neg] at s₀ this
      rw [abs_of_nonpos (by linarith)]; linarith
  have : |x| = π * |u - K| := by rw [abs_mul, abs_of_pos π₀]
  rw [this] at k
  have : 2 / π * (π * |u - K|) = 2 * |u - K| := by field_simp
  linarith

/-- sin(π·u) for u = N/D: 0, or at least 2/D. -/
theorem sin_pi_rat {N : ℤ} {D : ℕ} (hD : 0 < D) (h : sin (π * (N / D)) ≠ 0) : 2 / D ≤ |sin (π * (N / D))| := by
  have D₀ : (0 : ℝ) < D := by exact_mod_cast hD
  set K := nearDiv N D
  have n := nearDiv_err N hD
  rw [abs_sub_comm] at n
  have g := sin_pi_gap (u := N / D) (K := K) n
  have ne : N - K * D ≠ 0 := by
    intro h0
    apply h
    have : (N / D : ℝ) = K := by
      have : (N : ℝ) = K * D := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    rw [this, mul_comm, ← sin_int_mul_pi K]
  have d : 1 / (D : ℝ) ≤ |(N / D : ℝ) - K| := by
    have : (N / D : ℝ) - K = (N - K * D : ℤ) / D := by push_cast; field_simp
    rw [this, abs_div, abs_of_pos D₀, div_le_div_iff_of_pos_right D₀]
    exact_mod_cast Int.one_le_abs ne
  calc 2 / (D : ℝ) = 2 * (1 / D) := by ring
    _ ≤ 2 * |(N / D : ℝ) - K| := by gcongr
    _ ≤ _ := g

/-- Where `exact` gives none, the value is not 0: a zero of sin(π·t + c·π/2) has 6t ≡ 0, 6 or 3, 9 (mod 12). -/
theorem piTrig_nz (cosine : Bool) {num : ℤ} {den : ℕ} (hd : 0 < den) (h : piTrigExact cosine num den = none) :
    piTrigValue cosine (num / den) ≠ 0 := by
  intro h0
  unfold piTrigValue at h0
  obtain ⟨K, hK⟩ := Real.sin_eq_zero_iff.1 h0
  have d₀ : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have dz : (den : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have π₀ := pi_pos
  set c : ℤ := if cosine then 1 else 0 with hc
  have cv : (if cosine then (1 : ℝ) else 0) = c := by rw [hc]; split_ifs <;> simp
  rw [cv] at hK
  have h6 : 6 * num = (6 * K - 3 * c) * den := by
    have : (num : ℝ) / den = K - c / 2 := by
      have : (K : ℝ) * π - c * (π / 2) = π * (num / den) := by linarith
      field_simp at this ⊢; nlinarith
    have : (6 * num : ℝ) = (6 * K - 3 * c) * den := by field_simp at this; linarith
    exact_mod_cast this
  have hdiv : (6 * num) % den = 0 := by rw [h6]; exact Int.mul_emod_left _ _
  have hM : 6 * num / den = 6 * K - 3 * c := by rw [h6]; exact Int.mul_ediv_cancel _ dz
  unfold piTrigExact at h
  simp only [hdiv, ↓reduceIte, hM] at h
  have hv : (if cosine then twiceCos else twiceSin).getD ((6 * K - 3 * c) % 12).toNat 0 = 0 := by
    cases cosine
    · have : c = 0 := by rw [hc]; rfl
      rw [this]
      have : (6 * K - 3 * 0) % 12 = 0 ∨ (6 * K - 3 * 0) % 12 = 6 := by omega
      rcases this with e | e <;> rw [e] <;> rfl
    · have : c = 1 := by rw [hc]; rfl
      rw [this]
      have : (6 * K - 3 * 1) % 12 = 3 ∨ (6 * K - 3 * 1) % 12 = 9 := by omega
      rcases this with e | e <;> rw [e] <;> rfl
  simp only [hv] at h
  norm_num at h

/-- A value that is not 0 is at least 1/den from it. -/
theorem piTrig_gap (cosine : Bool) {num : ℤ} {den near : ℕ} (hd : 0 < den) (hden : den ≤ 2 ^ near)
    (h : piTrigValue cosine (num / den) ≠ 0) : 1 / 2 ^ near ≤ |piTrigValue cosine (num / den)| := by
  have d₀ : (0 : ℝ) < den := by exact_mod_cast hd
  set c : ℤ := if cosine then 1 else 0 with hc
  have e : piTrigValue cosine (num / den) = sin (π * ((2 * num + c * den : ℤ) / (2 * den : ℕ))) := by
    unfold piTrigValue; congr 1; rw [hc]; split_ifs <;> push_cast <;> field_simp
  rw [e] at h ⊢
  have g := sin_pi_rat (by omega) h
  push_cast at g
  calc (1 : ℝ) / 2 ^ near ≤ 1 / den := one_div_le_one_div_of_le d₀ (by exact_mod_cast hden)
    _ = 2 / (2 * den) := by field_simp
    _ ≤ _ := by push_cast; exact g

/-! ## The call -/

/-- The call sin (cosine false) or cos (true) of t = num/den half turns, the input as held times the unit's factor. -/
noncomputable def piTrigCall (cosine : Bool) (num : ℤ) (den near W : ℕ) (quick : ℕ → Quick) : Call where
  y := piTrigValue cosine (num / den)
  exact := (piTrigExact cosine num den).map (fun r => r)
  steps := steps (piTrigCore cosine num den) quick (precisions W (2 * near - 16))

noncomputable def piTrigFpValue (b : Build) (size : TrigSize) (cosine : Bool) (ja : ℤ) (B : ℕ) : ℝ :=
  b.piTrigDouble size.NS size.NC cosine (piQuarter ja B).1 (piQuarter ja B).2 B
noncomputable def piTrigFpBound (b : Build) (size : TrigSize) (cosine : Bool) (ja : ℤ) (B : ℕ) : ℝ :=
  b.piTrigBound size.Rel (piTrigFpValue b size cosine ja B) (b.piTrigR (piQuarter ja B).2 B)

/-- **sin and cos of an angle with a factor of π store the same result in every build**, for t = num/den with
den ≤ 2^near (`input_bits` and the factor's bits; the deep step adds 2·near − 16). The double tier and the double-double one
read t as j·A/B with 0 < B < 2^52 and |j·A| < 2^52 (`pi_scaled::ints`, which keeps the int64 reduction exact). `inRange` as
in `trig_determinism`: both skip the range check where the output holds every value. -/
theorem piTrig_determinism (cosine : Bool) {o : Out} {inRange : Bool}
    (hr : inRange = true → o.first ≤ o.index (-1) ∧ o.index 1 ≤ o.last) {num : ℤ} {den : ℕ} (hd : 0 < den) {near W : ℕ}
    (hden : den ≤ 2 ^ near) (hnb : near ≤ 1032) (hW : 16 ≤ W) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl dd : Bool} (size : TrigSize) (ddSize : DdTrigSize) {ja : ℤ} {B : ℕ}
    (hints : dbl = true ∨ dd = true → (ja : ℝ) / B = num / den ∧ |ja| < 2 ^ 52 ∧ 0 < B ∧ B < 2 ^ 52)
    (hdbl : dbl = true → o.Small) {lo hi margin : ℝ} (hdd : dd = true → DdConsts o lo hi margin)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (piTrigCall cosine num den near W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ (b.fpDecide o (piTrigFpValue b size cosine ja B) (piTrigFpBound b size cosine ja B)).bind
          (o.finish inRange) = some s)
      ∨ (dd = true ∧ ∃ full, b.ddAnswer o inRange lo hi margin
          (b.piTrigPair full cosine (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
          (b.piTrigPairBound (ddSize.Abs full) ddSize.Red (piQuarter ja B).2 (B : ℝ)) = some s))
    (b₁ b₂ : Build) :
    (piTrigCall cosine num den near W quick).result o fast b₁ = (piTrigCall cosine num den near W quick).result o fast b₂ := by
  have core : ∀ V ∈ precisions W (2 * near - 16), CoreSpec (piTrigCore cosine num den V)
      (piTrigCall cosine num den near W quick).y (V + 0) := fun V hV => piTrigCore_spec cosine hd (mem_precisions hW hV)
  have holdsOut : inRange = true → o.Holds (piTrigCall cosine num den near W quick).y := fun hi =>
    ⟨(hr hi).1.trans (o.index_mono (neg_one_le_sin _)), (o.index_mono (sin_le_one _)).trans (hr hi).2⟩
  have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
  -- the last precision's interval is far below the part of a notch that the double-double tier's margin leaves
  have narrow : (piTrigCall cosine num den near W quick).Narrow o := by
    obtain ⟨V, hV, h₁, h₂⟩ := exists_last (W := W) (bits := 2 * near - 16) (by omega)
    have c := core V hV
    refine ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, .inr ⟨c.holds, c.error, ?_⟩⟩
    have e : (1 : ℝ) / 2 ^ (V + 0 + 4) * 2 ^ ((W : ℤ) - 9) ≤ 2 ^ (-61 : ℤ) := by
      rw [one_div, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ ≤ (1 : ℝ) / 2 ^ (V + 0 + 4) * 2 ^ ((W : ℤ) - 9) := mul_le_mul c.width hf' f₀ (by positivity)
      _ ≤ 2 ^ (-61 : ℤ) := e
      _ ≤ _ := by rw [U_val]; norm_num
  refine every_tier (inRange := inRange) holdsOut (fun r h => ?_) (fun s h j hj => ?_) hdbl
    (value := fun b => piTrigFpValue b size cosine ja B) (bound := fun b => piTrigFpBound b size cosine ja B)
    (pole := fun _ => False) (fun h b j _ hj => ?_) hdd
    (ddv := fun b full => b.piTrigPair full cosine (piQuarter ja B).1 (piQuarter ja B).2 (B : ℝ))
    (ddb := fun b full => b.piTrigPairBound (ddSize.Abs full) ddSize.Red (piQuarter ja B).2 (B : ℝ))
    (far := fun _ _ => False) (fun h b full _ => ⟨?_, fun _ => narrow⟩) (fun b s h => ?_) b₁ b₂
  · simp only [piTrigCall, Option.map_id'] at h
    exact piTrigExact_spec cosine hd h
  · simp only [piTrigCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (core V hV).holds hj
    exact hq V
  · obtain ⟨hr, -, hB, hB'⟩ := hints (.inl h)
    have k := piTrig_kernel b size cosine ja hB hB'
    rw [hr] at k
    refine ⟨k, fun hz => .inl ?_⟩
    have nz := piTrig_nz cosine hd (by simpa [piTrigCall] using hz)
    obtain ⟨V, hV, hd⟩ := pi_last hW (by omega) hf' core
      (le_trans (pow_le_pow' (by omega)) (piTrig_gap cosine hd hden nz)) b (hdbl h) k hj
    exact ⟨_, List.mem_map.2 ⟨V, hV, rfl⟩, rfl, hd⟩
  · obtain ⟨hr, -, hB, hB'⟩ := hints (.inr h)
    have k := piTrigPair_result b ddSize cosine ja hB hB' full
    rw [hr] at k; exact k
  · rcases hf b s h with h | ⟨hb, h⟩ | ⟨hb, full, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨hb, not_false, h⟩)
    · exact .inr (.inr ⟨hb, full, not_false, h⟩)

end Libq
