module

public import Libq.DDTrig

/-!
# sin and cos of the double-double tier: the full kernel

`full::sincos` (include/q/math/detail/dd.hpp), which carries every term of the series but the last ones in
double-double: within about 2^-98 in every build.
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- sin r and cos r − 1. -/
def fullSin (r z : DD α) : DD α :=
  let s := b.ddAddBigOne (b.ddInv 120) (b.rnd (z.hi * b.horner b.sinCoef z.hi 3 3))
  let s := b.ddAddBig (ddNeg (b.ddInv 6)) (b.ddMul z s)
  b.ddAddBig r (b.ddMul (b.ddMul r z) s)
def fullCos (z : DD α) : DD α :=
  let c := b.ddAddBigOne (b.ddInv 24) (b.rnd (z.hi * b.horner b.cosCoef z.hi 4 3))
  let c := b.ddAddBig (ddNeg (b.ddInv 2)) (b.ddMul z c)
  b.ddMul z c

/-- `full::sincos`. -/
def fullTrig (cosine : Bool) (x : DD α) : DD α :=
  let r := b.ddTrigRest x
  let n := b.ddSteps x
  let z := b.ddSqr r
  let sr := b.fullSin r z
  let cm := b.fullCos z
  let sa := b.sinTable n
  let ca := b.sinTable (n + 64)
  if cosine then b.ddAddBig ca (b.ddAdd (b.ddMul ca cm) (ddNeg (b.ddMul sa sr)))
  else b.ddAddBig sa (b.ddAdd (b.ddMul sa cm) (b.ddMul ca sr))

end Machine

/-- The last coefficients' Horner errors, at an argument within `2·U` of the square. -/
theorem fullTail_err (b : Build) {z z' : ℝ} (hz : |z| ≤ (rDD ^ 2 : ℚ)) (hz' : |z' - z| ≤ ((2 * u : ℚ) : ℝ) * (rDD ^ 2 : ℚ)) :
    (|polyFrom (fun k => ((sinA k : ℚ) : ℝ)) z 3 3| ≤ 0.0001985
      ∧ |b.horner b.sinCoef z' 3 3 - polyFrom (fun k => ((sinA k : ℚ) : ℝ)) z 3 3| ≤ 0.000397 * U)
    ∧ (|polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 4 3| ≤ 0.001389
      ∧ |b.horner b.cosCoef z' 4 3 - polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 4 3| ≤ 0.002779 * U) := by
  have hR : (0 : ℚ) ≤ rDD ^ 2 := by unfold rDD; norm_num
  have hD : (0 : ℚ) ≤ 2 * u := by unfold u; norm_num
  have h₁ := horner_err b (c := b.sinCoef) (a := sinA) (e := fun k => coefErr (2 * k + 1).factorial) hR hD
    (fun k => coefErr_nonneg _) hz hz' 3 3 fun i hi => sinCoef_err b (by omega)
  have h₃ := horner_err b (c := b.cosCoef) (a := cosA) (e := fun k => coefErr (2 * k).factorial) hR hD
    (fun k => coefErr_nonneg _) hz hz' 4 3 fun i hi => cosCoef_err b (by omega)
  have v₁ : (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (rDD ^ 2) (2 * u) 3 3).1 ≤ 1985 / 10000000
      ∧ (hornerBound sinA (fun k => coefErr (2 * k + 1).factorial) (rDD ^ 2) (2 * u) 3 3).2 ≤ 397 / 1000000 * u := by
    decide +kernel
  have v₃ : (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) (2 * u) 4 3).1 ≤ 1389 / 1000000
      ∧ (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) (2 * u) 4 3).2 ≤ 2779 / 1000000 * u := by
    decide +kernel
  have cast := fun {x y : ℚ} (h : x ≤ y) => (Rat.cast_le (K := ℝ)).2 h
  have w₁ := cast v₁.1; have w₂ := cast v₁.2; have w₃ := cast v₃.1; have w₄ := cast v₃.2
  rw [Rat.cast_mul, u_cast] at w₂ w₄
  exact ⟨⟨h₁.1.trans (w₁.trans (by norm_num)), h₁.2.trans (w₂.trans (by norm_num))⟩,
    ⟨h₃.1.trans (w₃.trans (by norm_num)), h₃.2.trans (w₄.trans (by norm_num))⟩⟩

/-- A product's high part against those of its factors. -/
theorem ddMul_hi (b : Build) {x y : DD ℝ} (hx : x.Ok) (hy : y.Ok) :
    |(b.ddMul x y).hi| ≤ 1.0001 * (|x.hi| * |y.hi|) + 9 * η ∧ 0.9999 * (|x.hi| * |y.hi|) - 9 * η ≤ |(b.ddMul x y).hi| := by
  obtain ⟨h₁, h₂⟩ := b.ddMul_err hx hy
  have a₁ := h₁.hi_le
  have a₂ := h₁.val_le
  have v : |x.val * y.val| ≤ 1.00001 * (|x.hi| * |y.hi|) ∧ 0.99999 * (|x.hi| * |y.hi|) ≤ |x.val * y.val| := by
    rw [abs_mul]
    have x₁ := hx.val_le; have x₂ := hx.hi_le; have y₁ := hy.val_le; have y₂ := hy.hi_le
    have X := abs_nonneg x.hi; have Y := abs_nonneg y.hi
    rw [U_val] at x₁ x₂ y₁ y₂
    have x₃ : 0.999999 * |x.hi| ≤ |x.val| := by linarith
    have y₃ : 0.999999 * |y.hi| ≤ |y.val| := by linarith
    have x₄ : |x.val| ≤ 1.000001 * |x.hi| := by linarith
    have y₄ : |y.val| ≤ 1.000001 * |y.hi| := by linarith
    have XY := mul_nonneg X Y
    constructor
    · calc _ ≤ (1.000001 * |x.hi|) * (1.000001 * |y.hi|) := by gcongr
        _ ≤ _ := by linarith
    · calc _ ≤ (0.999999 * |x.hi|) * (0.999999 * |y.hi|) := by linarith
        _ ≤ _ := by gcongr
  have s₁ := abs_sub_abs_le_abs_sub (b.ddMul x y).val (x.val * y.val)
  have s₂ := abs_sub_abs_le_abs_sub (x.val * y.val) (b.ddMul x y).val
  rw [abs_sub_comm] at s₂
  have XY := mul_nonneg (abs_nonneg x.hi) (abs_nonneg y.hi)
  have hη := η_pos
  have M := abs_nonneg (b.ddMul x y).val
  have M' := abs_nonneg (b.ddMul x y).hi
  obtain ⟨v₁, v₂⟩ := v
  rw [UU_val] at h₂
  rw [U_val] at a₁ a₂
  constructor <;> linarith

/-- sin r and cos r − 1 in double-double. -/
theorem fullParts_err (b : Build) {r : DD ℝ} (hr : r.Ok) (hr' : |r.hi| ≤ 0.01229) (hv : |r.val| ≤ 0.012281) :
    let z := b.ddSqr r
    (b.fullSin r z).Near (sin r.val) (0.42 / 2 ^ 106) ∧ (b.fullCos z).Near (cos r.val - 1) (177 / 2 ^ 106)
      ∧ (0.98 * |r.hi| - 40 * η ≤ |(b.fullSin r z).hi| ∧ |(b.fullCos z).hi| ≤ 0.0063 * |r.hi| + 40 * η) := by
  intro z
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have v₂ : |r.val ^ 2| ≤ 0.00015083 := by
    rw [abs_pow]; calc _ ≤ (0.012281 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have r₀ : r.Near r.val 0 := ⟨hr, by simp⟩
  have hz : z.Near (r.val ^ 2) (9.11e-4 / 2 ^ 106) := r₀.sqr b hv (by norm_num)
  have zh := hz.hi_near v₂
  have zh' : |z.hi| ≤ 0.000150831 := (hz.hi_le v₂).trans (by norm_num)
  have rd : ((rDD ^ 2 : ℚ) : ℝ) = 0.0001510441 := by norm_num [rDD]
  obtain ⟨⟨g₁, g₂⟩, f₁, f₂⟩ := fullTail_err b (z := r.val ^ 2) (z' := z.hi) (by rw [rd]; linarith)
    (zh.trans (by rw [rd]; push_cast; rw [u_cast, hU]; norm_num))
  -- the tails' products
  have tail : ∀ {g G P E : ℝ}, |G| ≤ P → |g - G| ≤ E * U → P ≤ 0.0014 → 0 ≤ E → E ≤ 0.01 → ∀ {E' : ℝ},
      0.00015084 * (E + 2.1 * P) + 1e-20 ≤ E' → |b.rnd (z.hi * g) - r.val ^ 2 * G| ≤ E' * U := by
    intro g G P E h₁ h₂ h₃ h₄ h₅ E' h₆
    have P₀ := (abs_nonneg G).trans h₁
    have e₁ := b.rnd_err (z.hi * g)
    have g₃ : |g| ≤ P + E * U := by have := abs_sub_abs_le_abs_sub g G; linarith
    have m₁ := abs_mul_le zh' g₃
    have m₂ := abs_mul_le zh h₁
    have m₃ := abs_mul_le zh' h₂
    have split : b.rnd (z.hi * g) - r.val ^ 2 * G = (b.rnd (z.hi * g) - z.hi * g) + z.hi * (g - G) + (z.hi - r.val ^ 2) * G := by
      ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hη'' := Build.η_le_U
    rw [hU] at *; norm_num at *; linarith
  have w₁ := tail g₁ g₂ (by norm_num) (by norm_num) (by norm_num) (E' := 1.228e-7) (by norm_num)
  have w₂ := tail f₁ f₂ (by norm_num) (by norm_num) (by norm_num) (E' := 8.592e-7) (by norm_num)
  set G := polyFrom (fun k => ((sinA k : ℚ) : ℝ)) (r.val ^ 2) 3 3 with hG
  set F := polyFrom (fun k => ((cosA k : ℚ) : ℝ)) (r.val ^ 2) 4 3 with hF
  have u₁ := abs_mul_le v₂ g₁
  have u₂ := abs_mul_le v₂ f₁
  -- the constants
  have i₁ : (b.ddInv 120).Near (1 / 120) (0.0084 / 2 ^ 105) := by
    have := ddInv_near b (n := 120) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₂ : (b.ddInv 6).Near (1 / 6) (0.1667 / 2 ^ 105) := by
    have := ddInv_near b (n := 6) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₃ : (b.ddInv 24).Near (1 / 24) (0.0417 / 2 ^ 105) := by
    have := ddInv_near b (n := 24) (by norm_num); push_cast at this; exact this.le (by norm_num)
  have i₄ : (b.ddInv 2).Near (1 / 2) (0.5001 / 2 ^ 105) := by
    have := ddInv_near b (n := 2) (by norm_num); push_cast at this; exact this.le (by norm_num)
  rw [hU] at w₁ w₂
  -- the series of sin
  have s₁ := i₁.addBigOne b (b.rnd_double _) w₁ (L := 0.0083) (V := 0.00834) (W := 3e-8) (E := 1.229e-7 / 2 ^ 53)
    (by norm_num) (by norm_num) (u₁.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₁ := b.ddAddBigOne (b.ddInv 120) (b.rnd (z.hi * b.horner b.sinCoef z.hi 3 3))
  have a₁ : |1 / 120 + r.val ^ 2 * G| ≤ 0.00834 := (abs_add_le _ _).trans (by norm_num at u₁ ⊢; linarith)
  have s₂ := hz.mul b s₁ (E := 1.855e-11 / 2 ^ 53) v₂ a₁ (by norm_num)
  have a₂ := abs_mul_le v₂ a₁
  have s₃ := i₂.neg.addBig b s₂ (L := 0.1666) (V := 0.16667) (W := 1.26e-6) (E := 1.856e-11 / 2 ^ 53)
    (by norm_num) (by norm_num) (a₂.trans (by norm_num)) (by norm_num) (by norm_num)
  set p₃ := b.ddAddBig (Machine.ddNeg (b.ddInv 6)) (b.ddMul z p₁)
  have a₃ : |-(1 / 6) + r.val ^ 2 * (1 / 120 + r.val ^ 2 * G)| ≤ 0.16667 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]; norm_num at a₂ ⊢; linarith
  -- the series of cos
  have c₁ := i₃.addBigOne b (b.rnd_double _) w₂ (L := 0.0416) (V := 0.04167) (W := 2.1e-7) (E := 8.593e-7 / 2 ^ 53)
    (by norm_num) (by norm_num) (u₂.trans (by norm_num)) (by norm_num) (by norm_num)
  set q₁ := b.ddAddBigOne (b.ddInv 24) (b.rnd (z.hi * b.horner b.cosCoef z.hi 4 3))
  have b₁ : |1 / 24 + r.val ^ 2 * F| ≤ 0.04167 := (abs_add_le _ _).trans (by norm_num at u₂ ⊢; linarith)
  have c₂ := hz.mul b c₁ (E := 1.297e-10 / 2 ^ 53) v₂ b₁ (by norm_num)
  have b₂ := abs_mul_le v₂ b₁
  have c₃ := i₄.neg.addBig b c₂ (L := 0.5) (V := 0.5) (W := 6.3e-6) (E := 1.298e-10 / 2 ^ 53)
    (by norm_num) (by norm_num) (b₂.trans (by norm_num)) (by norm_num) (by norm_num)
  set q₃ := b.ddAddBig (Machine.ddNeg (b.ddInv 2)) (b.ddMul z q₁)
  have b₃ : |-(1 / 2) + r.val ^ 2 * (1 / 24 + r.val ^ 2 * F)| ≤ 0.50001 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num at b₂ ⊢; linarith
  have c₄ := hz.mul b c₃ (E := 176.5 / 2 ^ 106) v₂ b₃ (by norm_num)
  -- the first terms of sin
  have t₁ := r₀.mul b hz (E := 2.7e-5 / 2 ^ 106) hv v₂ (by norm_num)
  have t₂ := t₁.mul b s₃ (E := 0.31 / 2 ^ 106) (abs_mul_le hv v₂) a₃ (by norm_num)
  set y₁ := b.ddMul r z
  set y₂ := b.ddMul y₁ p₃
  have H := abs_nonneg r.hi
  have hs := Build.η_le_slack
  have y₃ : |y₂.hi| ≤ 2.6e-5 * |r.hi| + 20 * η := by
    have k₁ := (ddMul_hi b hr hz.ok).1
    have k₂ := (ddMul_hi b t₁.ok s₃.ok).1
    have k₃ : |p₃.hi| ≤ 0.16668 := (s₃.hi_le a₃).trans (by norm_num)
    have k₄ : |r.hi| * |z.hi| ≤ |r.hi| * 0.000150831 := by gcongr
    have k₅ : |y₁.hi| * |p₃.hi| ≤ |y₁.hi| * 0.16668 := by gcongr
    linarith
  obtain ⟨o₁, o₂⟩ := b.ddAddBig_err hr t₂.ok (Build.leads_of (by linarith)) (by
    have : |r.hi| ≤ |r.hi + y₂.hi| + |y₂.hi| := by
      calc |r.hi| = |(r.hi + y₂.hi) - y₂.hi| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith)
  set o := b.ddAddBig r y₂ with ho
  have hfull : b.fullSin r z = o := rfl
  have hcos : b.fullCos z = b.ddMul z q₃ := rfl
  rw [hfull, hcos]
  refine ⟨⟨o₁, ?_⟩, ⟨c₄.ok, ?_⟩, ?_, ?_⟩
  · have S : r.val + r.val * r.val ^ 2 * (-(1 / 6) + r.val ^ 2 * (1 / 120 + r.val ^ 2 * G)) = sinSum 6 r.val := by
      rw [← sinSum_polyFrom 6, polyFrom, polyFrom, polyFrom, hG, sq, sinA, sinA, sinA]
      norm_num [Nat.factorial]; ring
    have t := sin_sub_sinSum 5 r.val
    have t' : |r.val| ^ (2 * 5 + 3) / ((2 * 5 + 3).factorial : ℝ) ≤ 0.002 / 2 ^ 106 := by
      calc _ ≤ (0.012281 : ℝ) ^ (2 * 5 + 3) / ((2 * 5 + 3).factorial : ℝ) := by gcongr
        _ ≤ _ := by norm_num [Nat.factorial]
    have split : o.val - sin r.val = (o.val - (r.val + y₂.val))
        + (y₂.val - r.val * r.val ^ 2 * (-(1 / 6) + r.val ^ 2 * (1 / 120 + r.val ^ 2 * G))) - (sin r.val - sinSum 6 r.val) := by
      rw [← S]; ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have e := t₂.err
    rw [UU_val] at o₂
    norm_num at *; linarith
  · have S : r.val ^ 2 * (-(1 / 2) + r.val ^ 2 * (1 / 24 + r.val ^ 2 * F)) = cosSum 7 r.val - 1 := by
      rw [← cosSum_polyFrom 7, polyFrom, polyFrom, polyFrom, hF, sq, cosA, cosA, cosA]
      norm_num [Nat.factorial]; ring
    have t := cos_sub_cosSum 6 r.val
    have t' : |r.val| ^ (2 * 6 + 2) / ((2 * 6 + 2).factorial : ℝ) ≤ 0.002 / 2 ^ 106 := by
      calc _ ≤ (0.012281 : ℝ) ^ (2 * 6 + 2) / ((2 * 6 + 2).factorial : ℝ) := by gcongr
        _ ≤ _ := by norm_num [Nat.factorial]
    have e := c₄.err
    rw [S] at e
    have split : (b.ddMul z q₃).val - (cos r.val - 1) = ((b.ddMul z q₃).val - (cosSum 7 r.val - 1)) - (cos r.val - cosSum 7 r.val) := by
      ring
    rw [split]
    refine (abs_sub _ _).trans ?_
    norm_num at *; linarith
  · -- the sum keeps r's size
    have k₁ := o₁.val_le
    have k₂ : |r.hi| ≤ |o.val| + (|o.val - (r.val + y₂.val)| + |r.lo| + |y₂.val|) := by
      calc |r.hi| = |o.val - ((o.val - (r.val + y₂.val)) + r.lo + y₂.val)| := by unfold DD.val; congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    have k₃ := hr.small
    have k₄ := t₂.ok.val_le
    rw [UU_val] at o₂
    rw [hU] at k₁ k₃ k₄
    linarith [abs_nonneg o.hi, abs_nonneg y₂.hi]
  · have k₁ := (ddMul_hi b hz.ok c₃.ok).1
    have k₂ : |q₃.hi| ≤ 0.50002 := (c₃.hi_le b₃).trans (by norm_num)
    have k₃ : |z.hi| ≤ 0.0123 * |r.hi| + 9 * η := by
      obtain ⟨j₁, j₂⟩ := b.ddSqr_err hr
      have j₃ := j₁.hi_le
      have j₄ := abs_sub_abs_le_abs_sub z.val (r.val * r.val)
      have j₅ : |r.val * r.val| ≤ 0.0122811 * |r.hi| := by
        have : |r.val| ≤ 1.000001 * |r.hi| := by have := hr.val_le; rw [hU] at this; linarith
        exact (abs_mul_le hv this).trans (by linarith)
      have j₆ : |r.hi| * |r.hi| ≤ 0.01229 * |r.hi| := by gcongr
      change |z.val - _| ≤ _ at j₂
      change |z.hi| ≤ _ * |z.val| at j₃
      rw [UU_val] at j₂
      rw [hU] at j₃
      linarith [abs_nonneg z.val]
    have k₄ : |z.hi| * |q₃.hi| ≤ |z.hi| * 0.50002 := by gcongr
    linarith

/-- The table's values with the series: `x + (x·cm + y·sr)`, where `q` is the second product. -/
theorem fullRotate_err (b : Build) {x y cm sr q : DD ℝ} {A B C S H : ℝ} (hx : x.Near A (1.0001 / 2 ^ 105))
    (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hxz : x = ⟨0, 0⟩ ∨ 0.0245 ≤ |A|) (hyz : y.hi = 0 ∨ 0.02449 ≤ |y.hi|)
    (hc : cm.Near C (177 / 2 ^ 106)) (hC : |C| ≤ 7.6e-5) (hS : |S| ≤ 0.01229) (hq : q.Near (B * S) (0.55 / 2 ^ 106))
    (q₁ : |q.hi| ≤ 1.0001 * (|y.hi| * |sr.hi|) + 9 * η) (q₂ : 0.9999 * (|y.hi| * |sr.hi|) - 9 * η ≤ |q.hi|)
    (s₁ : 0.98 * H - 40 * η ≤ |sr.hi|) (c₁ : |cm.hi| ≤ 0.0063 * H + 40 * η) :
    (b.ddAddBig x (b.ddAdd (b.ddMul x cm) q)).Ok
      ∧ |(b.ddAddBig x (b.ddAdd (b.ddMul x cm) q)).val - (A + (A * C + B * S))| ≤ 183 / 2 ^ 106 := by
  have hη := η_pos
  have hs := Build.η_le_slack
  have hη' := η_le_200
  have hp := hx.mul b hc (E := 177.01 / 2 ^ 106) hA hC (by norm_num)
  have x₁ : |x.hi| ≤ 1.00001 := (hx.hi_le hA).trans (by norm_num)
  have p₁ : |(b.ddMul x cm).hi| ≤ 0.00631 * H + 60 * η := by
    have h := (ddMul_hi b hx.ok hc.ok).1
    have : |x.hi| * |cm.hi| ≤ 1.00001 * |cm.hi| := by gcongr
    linarith [abs_nonneg cm.hi]
  have p₂ : |(b.ddMul x cm).hi| ≤ 7.7e-5 := (hp.hi_le (abs_mul_le hA hC)).trans (by norm_num)
  have q₃ : |q.hi| ≤ 0.012291 := (hq.hi_le (abs_mul_le hB hS)).trans (by norm_num)
  set p := b.ddMul x cm
  have t₁ : |p.hi| ≤ |p.hi + q.hi| + |q.hi| := by
    calc |p.hi| = |(p.hi + q.hi) - q.hi| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have t₂ : |q.hi| ≤ |p.hi + q.hi| + |p.hi| := by
    calc |q.hi| = |(p.hi + q.hi) - p.hi| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have far : |p.hi| + |q.hi| ≤ 1000 * |p.hi + q.hi| + Build.slack := by
    rcases hyz with h | h
    · rw [h, abs_zero, zero_mul, mul_zero, zero_add] at q₁
      linarith [abs_nonneg (p.hi + q.hi)]
    · have : 0.02449 * |sr.hi| ≤ |y.hi| * |sr.hi| := by gcongr
      linarith [abs_nonneg (p.hi + q.hi)]
  obtain ⟨o₁, o₂⟩ := b.ddAdd_err hp.ok hq.ok far
  set o := b.ddAdd p q
  have v₁ : |A * C + B * S| ≤ 0.012367 := (abs_add_le _ _).trans
    ((add_le_add (abs_mul_le hA hC) (abs_mul_le hB hS)).trans (by norm_num))
  rw [UU_val] at o₂
  have o₃ : |o.val - (A * C + B * S)| ≤ 177.6 / 2 ^ 106 := by
    have e₁ := hp.err
    have e₂ := hq.err
    calc _ = |(o.val - (p.val + q.val)) + (p.val - A * C) + (q.val - B * S)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have o₄ : |o.hi| ≤ 0.01237 := ((⟨o₁, o₃⟩ : o.Near _ _).hi_le v₁).trans (by norm_num)
  have last : Leads x.hi o.hi ∧ |x.hi| + |o.hi| ≤ 1000 * |x.hi + o.hi| + Build.slack := by
    rcases hxz with h | h
    · have : x.hi = 0 := by rw [h]
      rw [this, zero_add, abs_zero]
      exact ⟨.inr (.inl rfl), by linarith [abs_nonneg o.hi]⟩
    · have h₁ := hx.le_hi h
      have h₂ : 0.0244 ≤ |x.hi| := le_trans (by norm_num) h₁
      have h₃ : |x.hi| ≤ |x.hi + o.hi| + |o.hi| := by
        calc |x.hi| = |(x.hi + o.hi) - o.hi| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      exact ⟨.inl (by linarith), by linarith⟩
  obtain ⟨r₁, r₂⟩ := b.ddAddBig_err hx.ok o₁ last.1 last.2
  refine ⟨r₁, ?_⟩
  rw [UU_val] at r₂
  have e := hx.err
  calc _ = |((b.ddAddBig x o).val - (x.val + o.val)) + (x.val - A) + (o.val - (A * C + B * S))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- **The full kernel**: within `183·U²` and the reduction's error, in every build. -/
theorem fullTrig_err (b : Build) (cosine : Bool) {x : DD ℝ} (hx : x.Ok) (hx' : |x.hi| ≤ 2 ^ 20 + 1) :
    (b.fullTrig cosine x).Ok ∧ |(b.fullTrig cosine x).val - sin (x.val + (if cosine then 1 else 0) * (π / 2))|
      ≤ 183 / 2 ^ 106 + 3.02 / 2 ^ 106 * max 1 |x.hi| := by
  obtain ⟨r₁, r₂, -⟩ := trigRest_err b hx hx'
  obtain ⟨s₁, s₂⟩ := trigRest_size b hx hx'
  obtain ⟨k₁, k₂, k₃, k₄⟩ := fullParts_err b r₁ s₁ s₂
  set n := b.ddSteps x
  set r := b.ddTrigRest x with hr
  set c := b.fullCos (b.ddSqr r) with hc
  set s := b.fullSin r (b.ddSqr r) with hs
  have C₁ : |cos r.val - 1| ≤ 7.6e-5 := by
    have h := cos_sub_cosSum 0 r.val
    norm_num [cosSum] at h
    calc _ ≤ _ := h
      _ ≤ (0.012281 : ℝ) ^ 2 / 2 := by rw [← sq_abs]; gcongr
      _ ≤ _ := by norm_num
  have S₁ : |sin r.val| ≤ 0.01229 := abs_sin_le_abs.trans (by linarith)
  have S₂ : |s.hi| ≤ 0.0123 := (k₁.hi_le S₁).trans (by norm_num)
  obtain ⟨a₁, a₂⟩ := sinTable_near b n
  obtain ⟨b₁, b₂⟩ := sinTable_near b (n + 64)
  have quarter : sin (((n + 64 : ℤ) : ℝ) * (π / 128)) = cos (n * (π / 128)) := by
    rw [← sin_add_pi_div_two]; congr 1; push_cast; ring
  rw [quarter] at b₁ b₂
  have hi0 : ∀ {t : DD ℝ} {v : ℝ}, t.Near v (1.0001 / 2 ^ 105) → (t = ⟨0, 0⟩ ∧ v = 0) ∨ 0.0245 ≤ |v| →
      t.hi = 0 ∨ 0.02449 ≤ |t.hi| := fun ht h =>
    h.imp (fun h => by rw [h.1]) fun h => le_trans (by norm_num) (ht.le_hi h)
  set a := n * (π / 128) with ha
  have back : ∀ t : ℝ, x.val + t = (a + t) + (x.val - a) := fun t => by ring
  cases cosine
  · have q := b₁.mul b k₁ (E := 0.55 / 2 ^ 106) (abs_cos_le_one a) S₁ (by norm_num)
    have q' := ddMul_hi b b₁.ok k₁.ok
    obtain ⟨o₁, o₂⟩ := fullRotate_err b a₁ (abs_sin_le_one a) (abs_cos_le_one a) (a₂.imp (fun h => h.1) id) (hi0 b₁ b₂)
      k₂ C₁ S₁ q q'.1 q'.2 k₃ k₄
    have e : b.fullTrig false x = b.ddAddBig (b.sinTable n) (b.ddAdd (b.ddMul (b.sinTable n) c) (b.ddMul (b.sinTable (n + 64)) s)) := rfl
    rw [e]
    refine ⟨o₁, ?_⟩
    simp only [Bool.false_eq_true, ite_false, zero_mul]
    rw [back 0, add_zero]
    refine trig_shift ?_ r₂
    rw [sin_add]
    convert o₂ using 3; ring
  · have q := (a₁.mul b k₁ (E := 0.55 / 2 ^ 106) (abs_sin_le_one a) S₁ (by norm_num)).neg
    have q' := ddMul_hi b a₁.ok k₁.ok
    rw [← neg_mul] at q
    obtain ⟨o₁, o₂⟩ := fullRotate_err b (q := Machine.ddNeg (b.ddMul (b.sinTable n) s)) b₁ (abs_cos_le_one a)
      (by rw [abs_neg]; exact abs_sin_le_one a) (b₂.imp (fun h => h.1) id) (hi0 a₁ a₂) k₂ C₁ S₁ q
      (by simpa [Machine.ddNeg] using q'.1) (by simpa [Machine.ddNeg] using q'.2) k₃ k₄
    have e : b.fullTrig true x = b.ddAddBig (b.sinTable (n + 64))
        (b.ddAdd (b.ddMul (b.sinTable (n + 64)) c) (Machine.ddNeg (b.ddMul (b.sinTable n) s))) := rfl
    rw [e]
    refine ⟨o₁, ?_⟩
    simp only [ite_true, one_mul]
    rw [back (π / 2)]
    refine trig_shift ?_ r₂
    rw [sin_add, sin_add_pi_div_two, cos_add_pi_div_two]
    convert o₂ using 3; ring

end Libq
