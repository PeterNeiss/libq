module

public import Libq.GaExpQuick
public import Libq.QuickLog
public import Libq.QuickAtan
public import Libq.InvHyp

/-!
# The quick pass of a multivector's log and sqrt

`quick_logs_of` (include/q/units/detail/geoalg_log.hpp): ½·ln q with q's low part in the kernel's rest, and
θ = atan2(λ, s) from the quotient of the high parts, shifted by what the quotient leaves. `quick_roots_of`: the roots of
√x as pairs, whose errors are counted in units of U².
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- `v / 2`: exact but for the least doubles. -/
def quickHalf (v : QuickParts α) : QuickParts α :=
  ⟨b.rnd (1 / 2 * v.p), b.rnd (1 / 2 * v.a), v.e, b.rnd (1 / 2 * v.r)⟩
/-- The scalar part, with the logarithm's table as an argument. -/
def gaLogScalarWith (table : ℕ → DD α) (q : DD α) : QuickParts α :=
  b.quickHalf (b.quickLogOfWith table q.hi (b.rnd (q.lo * b.rnd (1 / q.hi))))
def gaLogScalar : DD α → QuickParts α := b.gaLogScalarWith b.quickLogTable
/-- θ, with the arctangent's table as an argument. -/
def gaLogAngleWith (table : ℕ → DD α) (s : α) (l : DD α) (qh : α) : QuickParts α :=
  let i := b.rnd (1 / qh)
  let t := b.rnd (l.hi / s)
  let r := b.rnd (b.rnd (-t * s + l.hi) + l.lo)
  let a := b.quickAtanPartsWith table t
  let c : DD α := if s < 0 then if l.hi < 0 then ⟨-(2 * (piHalfHi : α)), -(2 * (piHalfLo : α))⟩
    else ⟨2 * (piHalfHi : α), 2 * (piHalfLo : α)⟩ else ⟨0, 0⟩
  let p := b.fastTwoSum c.hi a.p
  ⟨p.hi, a.a, a.e, b.rnd (r * b.rnd (s * i) + b.rnd (a.r + b.rnd (p.lo + c.lo)))⟩
def gaLogAngle : α → DD α → α → QuickParts α := b.gaLogAngleWith b.quickAtanTable

end Machine

/-! ## The angle -/

/-- atan2(l, s) for s ≠ 0, with θ = π·sign l for l = 0 and s < 0 from the right. -/
noncomputable def angleOf (l s : ℝ) : ℝ := arctan (l / s) + if s < 0 then if l < 0 then -π else π else 0

/-- What a quotient t of l and s leaves, ρ = l − t·s, moves the arctangent by ρ·s/(s² + l²). -/
theorem arctan_rest {l s t ρ Q : ℝ} (s₀ : s ≠ 0) (hQ : Q = s * s + l * l) (hρ : ρ = l - t * s)
    (h : |ρ| ≤ 2.2 * U * |l| + η * |s|) : |arctan (l / s) - arctan t - ρ * s / Q| ≤ 20 * (U * U) + 2 * η := by
  have hU := U_val
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  have ss : 0 < s * s := mul_self_pos.2 s₀
  have ll : 0 ≤ l * l := mul_self_nonneg l
  have Q₀ : 0 < Q := by rw [hQ]; linarith
  have al : |l| * |l| = l * l := abs_mul_abs_self l
  have as : |s| * |s| = s * s := abs_mul_abs_self s
  have ls : |l| * |s| ≤ Q / 2 := by nlinarith [sq_nonneg (|l| - |s|)]
  have ρs : |ρ * s| ≤ (1.1 * U + η) * Q := by
    rw [abs_mul]
    calc |ρ| * |s| ≤ (2.2 * U * |l| + η * |s|) * |s| := by gcongr
      _ = 2.2 * U * (|l| * |s|) + η * (|s| * |s|) := by ring
      _ ≤ 2.2 * U * (Q / 2) + η * Q := by have := U_pos; rw [as]; gcongr; rw [hQ]; linarith
      _ = _ := by ring
  have ρl : |ρ * l| ≤ (2.2 * U + η) * Q := by
    rw [abs_mul]
    calc |ρ| * |l| ≤ (2.2 * U * |l| + η * |s|) * |l| := by gcongr
      _ = 2.2 * U * (|l| * |l|) + η * (|l| * |s|) := by ring
      _ ≤ 2.2 * U * Q + η * Q := by have := U_pos; rw [al]; gcongr <;> linarith
      _ = _ := by ring
  have D₀ : 0.999 * Q ≤ Q - ρ * l := by
    have := (abs_le.1 ρl).2
    have : (2.2 * U + η) * Q ≤ 0.001 * Q := by gcongr; rw [hU]; linarith
    linarith
  have D₁ : 0 < Q - ρ * l := by linarith
  have ts : t * s = l - ρ := by rw [hρ]; ring
  have prod : l / s * -t < 1 := by
    have e : 1 - l / s * -t = (Q - ρ * l) / (s * s) := by
      have : (Q - ρ * l) = s * s + l * (t * s) := by rw [hQ, ts]; ring
      rw [this]; field_simp; ring
    have := div_pos D₁ ss
    linarith
  have w : arctan (l / s) - arctan t = arctan (ρ * s / (Q - ρ * l)) := by
    rw [sub_eq_add_neg, ← arctan_neg, arctan_add prod]
    congr 1
    have : (Q - ρ * l) = s * s + l * (t * s) := by rw [hQ, ts]; ring
    have h₁ : s * s + l * (t * s) ≠ 0 := by rw [← this]; exact D₁.ne'
    have h₂ : 1 - l / s * -t ≠ 0 := by linarith
    rw [this, hρ, div_eq_div_iff h₂ h₁]; field_simp; ring
  set W := ρ * s / (Q - ρ * l) with hW
  have W₁ : |W| ≤ 1.12 * U + 2 * η := by
    rw [hW, abs_div, abs_of_pos D₁, div_le_iff₀ D₁]
    have : (1.12 * U + 2 * η) * (0.999 * Q) ≤ (1.12 * U + 2 * η) * (Q - ρ * l) := by have := U_pos; gcongr
    have : 0 ≤ η * Q := by positivity
    have : 0 ≤ U * Q := mul_nonneg U_pos.le Q₀.le
    linarith
  have cube : |arctan W - W| ≤ U * U := by
    have := abs_arctan_sub_atanSum 1 W
    norm_num [atanSum] at this
    refine this.trans ?_
    have h₁ : |W| ≤ 1.13 * U := W₁.trans (by rw [hU]; linarith)
    have h₂ : |W| ^ 3 ≤ (1.13 * U) ^ 3 := by gcongr
    rw [hU] at *; norm_num at *; linarith
  have lin : |W - ρ * s / Q| ≤ 3 * (U * U) + η := by
    have e : W - ρ * s / Q = W * (ρ * l / Q) := by rw [hW]; field_simp; ring
    have r : |ρ * l / Q| ≤ 2.2 * U + η := by rw [abs_div, abs_of_pos Q₀, div_le_iff₀ Q₀]; exact ρl
    rw [e]
    refine (abs_mul_le W₁ r).trans ?_
    rw [hU]; nlinarith
  rw [w]
  rw [hU] at *; tri

theorem sum_of_eight (a b c d e f g h : ℝ) :
    |a + b + c + d + e - f + g + h| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| := by tri

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 400 in
/-- **θ**, for λ next to the pair `l`, and s and λ within 2^±300 (λ may be 0). -/
theorem gaLogAngle_near (b : Build) {l : DD ℝ} {lam s qh : ℝ} (o : l.Ok) (h₁ : |l.val - lam| ≤ 1 / 2 ^ 88 * |lam|)
    (sign : l.hi < 0 ↔ lam < 0) (s₁ : 1 / 2 ^ 300 ≤ |s|) (s₂ : |s| ≤ 2 ^ 300) (l₁ : |lam| ≤ 2 ^ 300)
    (hq : |qh - (s * s + lam * lam)| ≤ 1.01 * U * (s * s + lam * lam)) (reach : |b.rnd (l.hi / s)| ≤ 2 ^ 45) :
    (b.gaLogAngle s l qh).Near (angleOf lam s) 1.4e-21 1.6e-7 := by
  have hU := U_val
  have hη := η_pos
  have a₀ : 0 < |s| := lt_of_lt_of_le (by positivity) s₁
  have s₀ : s ≠ 0 := abs_pos.1 a₀
  have ss : 0 < s * s := mul_self_pos.2 s₀
  have ll : 0 ≤ lam * lam := mul_self_nonneg lam
  have al : |lam| * |lam| = lam * lam := abs_mul_abs_self lam
  have as : |s| * |s| = s * s := abs_mul_abs_self s
  set Q := s * s + lam * lam with hQ
  have Q₀ : 0 < Q := by linarith
  have ls : |lam| * |s| ≤ Q / 2 := by nlinarith [sq_nonneg (|lam| - |s|)]
  have sQ : |s| / Q ≤ 2 ^ 300 := by
    rw [div_le_iff₀ Q₀]
    calc |s| = 2 ^ 300 * (1 / 2 ^ 300 * |s|) := by field_simp
      _ ≤ 2 ^ 300 * (|s| * |s|) := by gcongr
      _ ≤ 2 ^ 300 * Q := by gcongr; rw [as]; linarith
  -- η is nothing, also times all of these
  have tiny : ∀ {k : ℝ}, 0 ≤ k → k ≤ 2 ^ 800 → k * η ≤ 1e-60 := fun {k} k₀ hk => by
    calc k * η ≤ 2 ^ 800 * η := by gcongr
      _ = 2 ^ (-275 : ℤ) := by unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 1 / 2 ^ 200 := by rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  have B₀ : (0 : ℝ) < 2 ^ 300 := by positivity
  have B₁ : (1 : ℝ) ≤ 2 ^ 300 := one_le_pow₀ (by norm_num)
  have BB : (2 : ℝ) ^ 300 * 2 ^ 300 ≤ 2 ^ 800 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B₂ : (2 : ℝ) ^ 300 ≤ 2 ^ 800 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have n₁ := tiny (k := 1) (by norm_num) (one_le_pow₀ (by norm_num))
  have ηs : η * |s| ≤ 1e-60 := (by gcongr : η * |s| ≤ η * 2 ^ 300).trans (by rw [mul_comm]; exact tiny B₀.le B₂)
  have ηs₀ : 0 ≤ η * |s| := by positivity
  have lQ : |lam| * (|s| / Q) ≤ 1 / 2 := by rw [← mul_div_assoc, div_le_iff₀ Q₀]; linarith
  have sl : |lam| * (η * |s|) ≤ 1e-60 := by
    calc |lam| * (η * |s|) ≤ 2 ^ 300 * (η * 2 ^ 300) := by gcongr
      _ = 2 ^ 300 * 2 ^ 300 * η := by ring
      _ ≤ _ := tiny (by positivity) BB
  have ηQ : η * (|s| / Q) ≤ 1e-60 := (by gcongr : η * (|s| / Q) ≤ η * 2 ^ 300).trans (by rw [mul_comm]; exact tiny B₀.le B₂)
  have ηsQ : η * |s| * (|s| / Q) ≤ η := by
    have : |s| * (|s| / Q) ≤ 1 := by rw [← mul_div_assoc, as, div_le_one Q₀]; linarith
    calc _ = η * (|s| * (|s| / Q)) := by ring
      _ ≤ η * 1 := by gcongr
      _ = η := mul_one η
  have ηl : η * |lam| ≤ 1e-60 := (by gcongr : η * |lam| ≤ η * 2 ^ 300).trans (by rw [mul_comm]; exact tiny B₀.le B₂)
  clear tiny BB B₂ B₁ B₀ sQ s₁ s₂ l₁
  -- the inverse of q, and s/q
  have q₁ := abs_le.1 hq
  have qQ : 0.9999 * Q ≤ qh := by rw [hU] at q₁; linarith [q₁.1]
  have q₀ : 0 < qh := by linarith
  have iq : |1 / qh - 1 / Q| ≤ 1.0102 * U * (1 / Q) := by
    have e : 1 / qh - 1 / Q = -((qh - Q) / qh) * (1 / Q) := by field_simp; ring
    rw [e, abs_mul, abs_neg, abs_div, abs_of_pos q₀, abs_of_pos (by positivity : 0 < 1 / Q)]
    gcongr
    rw [div_le_iff₀ q₀]
    calc _ ≤ 1.01 * U * Q := hq
      _ ≤ 1.0102 * U * (0.9999 * Q) := by have := mul_pos U_pos Q₀; linarith
      _ ≤ _ := by have := U_pos; gcongr
  have Q₁ : 0 < 1 / Q := by positivity
  have i₁ := b.rnd_err (1 / qh)
  unfold Machine.gaLogAngle Machine.gaLogAngleWith
  dsimp only
  set i := b.rnd (1 / qh)
  have i₂ : |i - 1 / Q| ≤ 2.02 * U * (1 / Q) + η := by
    have := abs_of_pos Q₁
    rw [hU] at *; tri
  have si : |s * i - s / Q| ≤ 2.02 * U * (|s| / Q) + η * |s| := by
    rw [show s * i - s / Q = s * (i - 1 / Q) by ring, abs_mul]
    calc |s| * |i - 1 / Q| ≤ |s| * (2.02 * U * (1 / Q) + η) := by gcongr
      _ = _ := by ring
  have aQ : |s / Q| = |s| / Q := by rw [abs_div, abs_of_pos Q₀]
  have c₁ := b.rnd_err (s * i)
  set c' := b.rnd (s * i)
  have sQ₀ : 0 ≤ |s| / Q := by positivity
  have c₂ : |c' - s / Q| ≤ 3.03 * U * (|s| / Q) + 1.1 * (η * |s|) + η := by rw [hU] at *; tri
  -- the quotient, and what it leaves
  have t₁ := b.rnd_err (l.hi / s)
  set t := b.rnd (l.hi / s)
  have ts : |t * s - l.hi| ≤ U * |l.hi| + η * |s| := by
    have e : t * s - l.hi = (t - l.hi / s) * s := by field_simp
    rw [e, abs_mul]
    calc |t - l.hi / s| * |s| ≤ (U * |l.hi / s| + η) * |s| := by gcongr
      _ = U * |l.hi / s * s| + η * |s| := by rw [abs_mul]; ring
      _ = _ := by rw [div_mul_cancel₀ _ s₀]
  have lh := o.hi_le
  have ll' := o.lo_le
  have al₀ := abs_nonneg lam
  have lv : |l.val| ≤ 1.0001 * |lam| := by tri
  have lh₁ : |l.hi| ≤ 1.0002 * |lam| := by rw [hU] at lh; linarith
  have ll₁ : |l.lo| ≤ 1.0012 * U * |lam| := by rw [hU] at *; linarith
  have r₁ := b.rnd_err (-t * s + l.hi)
  set r' := b.rnd (-t * s + l.hi)
  have r₂ := b.rnd_err (r' + l.lo)
  set r := b.rnd (r' + l.lo)
  have flip : |-t * s + l.hi| = |t * s - l.hi| := by rw [← abs_neg]; congr 1; ring
  rw [flip] at r₁
  set ρ := lam - t * s with hρ
  have ρ₁ : |ρ| ≤ 2.2 * U * |lam| + 1 * (η * |s|) := by
    have e : ρ = -(l.val - lam) + l.lo - (t * s - l.hi) := by rw [hρ]; unfold DD.val; ring
    rw [e]; rw [hU] at *; tri
  have r₃ : |r - ρ| ≤ 1.0001 / 2 ^ 88 * |lam| + 2.1 * η + 4 * U * (η * |s|) := by
    have e : r - ρ = (r - (r' + l.lo)) + (r' - (-t * s + l.hi)) + (l.val - lam) := by rw [hρ]; unfold DD.val; ring
    have e' : r' + l.lo = (r' - (-t * s + l.hi)) - (t * s - l.hi) + l.lo := by ring
    have : |r' + l.lo| ≤ 2.1 * U * |lam| + 1.1 * (η * |s|) + η := by rw [e']; rw [hU] at *; tri
    rw [e]; rw [hU] at *; tri
  have main := arctan_rest (l := lam) (t := t) s₀ hQ hρ (by rw [one_mul] at ρ₁; exact ρ₁)
  -- the correction
  have ρc : |ρ * (c' - s / Q)| ≤ 1e-30 := by
    have q := abs_mul_le ρ₁ c₂
    refine q.trans ?_
    have e : (2.2 * U * |lam| + 1 * (η * |s|)) * (3.03 * U * (|s| / Q) + 1.1 * (η * |s|) + η)
      = 2.2 * 3.03 * (U * U) * (|lam| * (|s| / Q)) + 2.2 * 1.1 * U * (|lam| * (η * |s|)) + 2.2 * U * (η * |lam|)
        + 3.03 * U * (η * |s| * (|s| / Q)) + 1.1 * ((η * |s|) * (η * |s|)) + η * (η * |s|) := by ring
    have p₁ : (η * |s|) * (η * |s|) ≤ 1e-60 * 1e-60 := by gcongr
    have p₂ : η * (η * |s|) ≤ 1 * 1e-60 := by gcongr; linarith
    rw [e, hU]; linarith
  have c₃ : |c'| ≤ 1.0001 * (|s| / Q) + 1.1 * (η * |s|) + η := by rw [hU] at *; tri
  have rc : |(r - ρ) * c'| ≤ 1e-26 := by
    refine (abs_mul_le r₃ c₃).trans ?_
    have e : (1.0001 / 2 ^ 88 * |lam| + 2.1 * η + 4 * U * (η * |s|)) * (1.0001 * (|s| / Q) + 1.1 * (η * |s|) + η)
      = 1.0001 * 1.0001 / 2 ^ 88 * (|lam| * (|s| / Q)) + 1.0001 * 1.1 / 2 ^ 88 * (|lam| * (η * |s|))
        + 1.0001 / 2 ^ 88 * (η * |lam|) + 2.1 * 1.0001 * (η * (|s| / Q)) + (2.1 * 1.1 + 4 * U) * (η * (η * |s|))
        + 2.1 * (η * η) + 4 * U * 1.0001 * (η * |s| * (|s| / Q)) + 4 * U * 1.1 * ((η * |s|) * (η * |s|)) := by ring
    have p₁ : (η * |s|) * (η * |s|) ≤ 1e-60 * 1e-60 := by gcongr
    have p₂ : η * (η * |s|) ≤ 1 * 1e-60 := by gcongr; linarith
    have p₃ : η * η ≤ 1 * 1e-60 := by gcongr <;> linarith
    rw [e, hU]; linarith
  have shift : |r * c' - ρ * s / Q| ≤ 1.1e-26 := by
    rw [show r * c' - ρ * s / Q = ρ * (c' - s / Q) + (r - ρ) * c' by ring]; tri
  have whole : |r * c'| ≤ 1.3 * U := by
    have : |ρ * s / Q| ≤ 1.2 * U := by
      rw [mul_div_assoc, abs_mul, aQ]
      calc |ρ| * (|s| / Q) ≤ (2.2 * U * |lam| + 1 * (η * |s|)) * (|s| / Q) := by gcongr
        _ = 2.2 * U * (|lam| * (|s| / Q)) + η * |s| * (|s| / Q) := by ring
        _ ≤ _ := by rw [hU]; linarith
    rw [hU] at *; tri
  -- the kernel, and π
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := quickAtanParts_err b (b.rnd_double (l.hi / s)) reach
  set a := b.quickAtanParts t with ha
  change |a.a * a.e + a.r| ≤ _ at k₅
  change |a.p + (a.a * a.e + a.r) - arctan t| + U * (|a.r| + |a.a * a.e + a.r|) ≤ _ at k₆
  have ar : |a.r| ≤ 2.8e-6 := by
    have h₁ := abs_nonneg (a.p + (a.a * a.e + a.r) - arctan t)
    have h₂ := abs_nonneg (a.a * a.e + a.r)
    rw [hU] at k₆; linarith
  have pi₁ := pi_div_two_near
  push_cast at pi₁
  rw [show (2 : ℝ) ^ (-109 : ℤ) = 1 / 2 ^ 109 by rw [zpow_neg, one_div]; rfl] at pi₁
  have pil : |((piHalfLo : ℚ) : ℝ)| ≤ 6.2e-17 := by unfold piHalfLo; push_cast; rw [abs_of_nonneg (by positivity)]; norm_num
  have pid : IsDouble (2 * ((piHalfHi : ℚ) : ℝ)) :=
    ⟨0x1921fb54442d18, -51, by norm_num, by norm_num, by unfold piHalfHi; push_cast; norm_num⟩
  have pih : 1.57 ≤ ((piHalfHi : ℚ) : ℝ) ∧ ((piHalfHi : ℚ) : ℝ) ≤ 1.571 := by unfold piHalfHi; push_cast; constructor <;> norm_num
  have at₁ := arctan_lt_pi_div_two t
  have at₂ := neg_pi_div_two_lt_arctan t
  have pg := pi_gt_d2
  have pl := pi_lt_d2
  have ap : |a.p| ≤ 1.58 := by
    have h₁ : |arctan t| ≤ 1.575 := abs_le.2 ⟨by linarith, by linarith⟩
    have h₂ : |a.p + (a.a * a.e + a.r) - arctan t| ≤ 3.1e-22 := by
      have := abs_nonneg a.r
      have := abs_nonneg (a.a * a.e + a.r)
      have := U_pos
      have : 0 ≤ U * (|a.r| + |a.a * a.e + a.r|) := by positivity
      linarith
    tri
  set c : DD ℝ := if s < 0 then if l.hi < 0 then ⟨-(2 * (piHalfHi : ℝ)), -(2 * (piHalfLo : ℝ))⟩
    else ⟨2 * (piHalfHi : ℝ), 2 * (piHalfLo : ℝ)⟩ else ⟨0, 0⟩ with hc
  set Pi : ℝ := if s < 0 then if lam < 0 then -π else π else 0 with hPi
  have cs : IsDouble c.hi ∧ (c.hi = 0 ∨ 3.14 ≤ |c.hi|) ∧ |c.hi| ≤ 3.142 ∧ |c.lo| ≤ 1.24e-16 ∧ |c.hi + c.lo - Pi| ≤ 1e-32 := by
    rw [hc, hPi]
    by_cases h₁ : s < 0
    · simp only [ite_eq_left h₁]
      by_cases h₂ : lam < 0
      · simp only [ite_eq_left h₂, ite_eq_left (sign.2 h₂)]
        refine ⟨pid.neg, .inr ?_, ?_, ?_, ?_⟩
        · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
        · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
        · rw [abs_neg, abs_mul, abs_two]; linarith
        · rw [show -(2 * ((piHalfHi : ℚ) : ℝ)) + -(2 * ((piHalfLo : ℚ) : ℝ)) - -π
            = 2 * (π / 2 - ((piHalfHi : ℚ) + (piHalfLo : ℚ))) by ring, abs_mul, abs_two]
          linarith
      · simp only [ite_eq_right h₂, ite_eq_right (fun h => h₂ (sign.1 h))]
        refine ⟨pid, .inr ?_, ?_, ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_mul, abs_two]; linarith
        · rw [show 2 * ((piHalfHi : ℚ) : ℝ) + 2 * ((piHalfLo : ℚ) : ℝ) - π
            = -(2 * (π / 2 - ((piHalfHi : ℚ) + (piHalfLo : ℚ)))) by ring, abs_neg, abs_mul, abs_two]
          linarith
    · simp only [ite_eq_right h₁]
      exact ⟨isDouble_zero, .inl (by simp), by norm_num, by norm_num, by norm_num⟩
  obtain ⟨cd, cz, ch, cl, cp⟩ := cs
  have lead : Leads c.hi a.p := by
    rcases cz with h | h
    · exact .inr (.inl h)
    · exact .inl (by linarith)
  obtain ⟨p₁, p₂, p₃⟩ := b.fastTwoSum_spec cd k₁ lead
  set p := b.fastTwoSum c.hi a.p
  have pv : |p.val| ≤ 4.73 := by rw [p₂]; tri
  have po := p₁.lo_le
  have pl' : |p.lo| ≤ 4.74 * U := by rw [hU] at *; linarith
  have y₁ := b.rnd_err (p.lo + c.lo)
  set Y := b.rnd (p.lo + c.lo)
  have x₁ := b.rnd_err (a.r + Y)
  set X := b.rnd (a.r + Y)
  have w₁ := b.rnd_err (r * c' + X)
  set R := b.rnd (r * c' + X)
  have Y₁ : |Y| ≤ 7e-16 := by rw [hU] at *; tri
  have X₁ : |X| ≤ 2.81e-6 := by rw [hU] at *; tri
  have Yr : |Y - (p.lo + c.lo)| ≤ 1e-31 := by rw [hU] at *; tri
  have Xr : |X - (a.r + Y)| ≤ 3.2e-22 := by rw [hU] at *; tri
  have Rr : |R - (r * c' + X)| ≤ 3.2e-22 := by rw [hU] at *; tri
  have move : |R - a.r| ≤ 2e-15 := by
    have e : R - a.r = (R - (r * c' + X)) + r * c' + (X - (a.r + Y)) + Y := by ring
    rw [e]; rw [hU] at whole; tri
  have rest : |a.a * a.e + R| ≤ 1.6e-7 := by
    have e : a.a * a.e + R = (a.a * a.e + a.r) + (R - a.r) := by ring
    rw [e]; tri
  refine ⟨b.rnd_double _, k₂, b.rnd_double _, k₄.trans (by norm_num), rest, ?_⟩
  have e : p.hi + (a.a * a.e + R) - angleOf lam s = (a.p + (a.a * a.e + a.r) - arctan t) + (R - (r * c' + X))
      + (X - (a.r + Y)) + (Y - (p.lo + c.lo)) + (r * c' - ρ * s / Q) - (arctan (lam / s) - arctan t - ρ * s / Q)
      + (c.hi + c.lo - Pi) + (p.val - (c.hi + a.p)) := by
    unfold angleOf DD.val; ring
  have z : |p.val - (c.hi + a.p)| ≤ 0 := by rw [p₂, sub_self, abs_zero]
  have UU : |R| ≤ |a.r| + 2e-15 := by tri
  change |p.hi + (a.a * a.e + R) - angleOf lam s| + U * (|R| + |a.a * a.e + R|) ≤ _
  have size : U * (|R| + |a.a * a.e + R|) ≤ U * (|a.r| + |a.a * a.e + a.r|) + 1e-30 := by
    have h₁ : |a.a * a.e + R| ≤ |a.a * a.e + a.r| + 2e-15 := by
      have e : a.a * a.e + R = (a.a * a.e + a.r) + (R - a.r) := by ring
      rw [e]; tri
    have : U * (|R| + |a.a * a.e + R|) ≤ U * (|a.r| + |a.a * a.e + a.r| + 4e-15) :=
      mul_le_mul_of_nonneg_left (by linarith) U_pos.le
    refine this.trans ?_
    rw [hU]; linarith
  have total : |p.hi + (a.a * a.e + R) - angleOf lam s| ≤ |a.p + (a.a * a.e + a.r) - arctan t| + 6.5e-22 := by
    rw [e]
    refine (sum_of_eight _ _ _ _ _ _ _ _).trans ?_
    have h : 20 * (U * U) + 2 * η ≤ 1e-30 := by rw [hU]; linarith
    linarith
  linarith

/-! ## The logarithm -/

theorem sum_of_halves (a b c d e : ℝ) :
    |1 / 2 * a + 1 / 2 * b - 1 / 2 * c + d + e| ≤ 1 / 2 * |a| + 1 / 2 * |b| + 1 / 2 * |c| + |d| + |e| := by
  have h : ∀ x : ℝ, |1 / 2 * x| = 1 / 2 * |x| := fun x => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := h a; have := h b; have := h c
  tri

set_option maxHeartbeats 1000000 in
/-- **½·ln Q**, for Q next to the pair `q`. -/
theorem gaLogScalar_near (b : Build) {q : DD ℝ} {Q : ℝ} (o : q.Ok) (h : |q.val - Q| ≤ 1 / 2 ^ 90 * Q)
    (h₀ : 1 / 2 ^ 700 ≤ q.hi) (h₁ : q.hi ≤ 2 ^ 700) :
    (b.gaLogScalar q).Near (1 / 2 * log Q) 1.4e-21 1.13e-5 := by
  have hU := U_val
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  have q₀ : 0 < q.hi := lt_of_lt_of_le (by positivity) h₀
  have qa := abs_of_pos q₀
  have small := o.small
  rw [qa] at small
  have Q₁ : |q.hi - Q| ≤ 1.0002 * U * q.hi := by
    have e : q.hi - Q = (q.val - Q) - q.lo := by unfold DD.val; ring
    have hv : |q.val| ≤ 1.0001 * q.hi := by unfold DD.val; rw [hU] at small; tri
    have Q₂ : Q ≤ 1.001 * q.hi := by tri
    rw [e]; rw [hU] at *; tri
  have Q₀ : 0 < Q := by have := (abs_le.1 Q₁).2; rw [hU] at this; linarith
  -- δ against (Q − qh)/qh
  set x := (Q - q.hi) / q.hi with hx
  have x₁ : |x| ≤ 1.0002 * U := by rw [hx, abs_div, qa, div_le_iff₀ q₀, abs_sub_comm]; exact Q₁
  have i₀ : 0 < 1 / q.hi := by positivity
  have i₁ := b.rnd_err (1 / q.hi)
  rw [abs_of_pos i₀] at i₁
  have lq : |q.lo * (1 / q.hi)| ≤ U := by rw [mul_one_div, abs_div, qa, div_le_iff₀ q₀]; exact small
  have big : |q.lo| ≤ 2 ^ 700 := small.trans (by
    calc U * q.hi ≤ 1 * 2 ^ 700 := by gcongr; rw [hU]; norm_num
      _ = _ := one_mul _)
  have ηl : |q.lo| * η ≤ 1e-60 := by
    calc |q.lo| * η ≤ 2 ^ 700 * η := by gcongr
      _ = 2 ^ (-375 : ℤ) := by unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ 1 / 2 ^ 200 := by rw [one_div, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  unfold Machine.gaLogScalar Machine.gaLogScalarWith
  set i := b.rnd (1 / q.hi)
  have d₁ : |q.lo * (i - 1 / q.hi)| ≤ U * U + 1e-60 := by
    rw [abs_mul]
    calc |q.lo| * |i - 1 / q.hi| ≤ |q.lo| * (U * (1 / q.hi) + η) := by gcongr
      _ = U * |q.lo * (1 / q.hi)| + |q.lo| * η := by rw [abs_mul, abs_of_pos i₀]; ring
      _ ≤ U * U + 1e-60 := by have := U_pos; gcongr
  have d₂ := b.rnd_err (q.lo * i)
  set δ := b.rnd (q.lo * i)
  have li : |q.lo * i| ≤ 1.001 * U := by
    have e : q.lo * i = q.lo * (1 / q.hi) + q.lo * (i - 1 / q.hi) := by ring
    rw [e]; rw [hU] at *; tri
  have dx : |δ - x| ≤ 1e-26 := by
    have e : δ - x = (δ - q.lo * i) + q.lo * (i - 1 / q.hi) + (q.val - Q) / q.hi := by
      rw [hx]; unfold DD.val; field_simp; ring
    have r : |(q.val - Q) / q.hi| ≤ 1.01 / 2 ^ 90 := by
      rw [abs_div, qa, div_le_iff₀ q₀]
      have := (abs_le.1 Q₁).1
      rw [hU] at this; linarith
    rw [e]; rw [hU] at *; tri
  have δ₁ : |δ| ≤ 1e-12 := by rw [hU] at *; tri
  -- ln Q = ln qh + ln(1 + x)
  have ln : log Q = log q.hi + log (1 + x) := by
    rw [← log_mul q₀.ne' (by rw [hU] at x₁; linarith [(abs_le.1 x₁).1])]
    congr 1; rw [hx]; field_simp; ring
  have near := log_one_add_near (q := x) (x₁.trans (by rw [hU]; norm_num))
  have xx : x ^ 2 ≤ 1e-31 := by
    rw [← sq_abs]
    calc |x| ^ 2 ≤ (1.0002 * U) ^ 2 := by gcongr
      _ ≤ _ := by rw [hU]; norm_num
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := quickLogOf_near b o.hi
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 700 ≤ 2 ^ 1000)).trans h₀)
    (h₁.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) δ₁
  change (b.quickHalf (b.quickLogOf q.hi δ)).Near _ _ _
  set v := b.quickLogOf q.hi δ
  have half : ∀ {w : ℝ}, IsDouble w → |b.rnd (1 / 2 * w) - 1 / 2 * w| ≤ η := fun {w} hw => by
    have := b.rnd_mul_zpow hw (-1)
    rwa [zpow_neg_one, show w * 2⁻¹ = 1 / 2 * w by ring] at this
  have hp := half k₁
  have ha := half k₂
  have hr := half k₃
  unfold Machine.quickHalf
  set P := b.rnd (1 / 2 * v.p)
  set A := b.rnd (1 / 2 * v.a)
  set R := b.rnd (1 / 2 * v.r)
  have ae : |(A - 1 / 2 * v.a) * v.e| ≤ η * 2 := abs_mul_le ha k₄
  have e₁ : A * v.e + R = 1 / 2 * (v.a * v.e + v.r) + ((A - 1 / 2 * v.a) * v.e + (R - 1 / 2 * v.r)) := by ring
  have R₁ : |R| ≤ 5.6e-8 := by tri
  have rest : |A * v.e + R| ≤ 1.13e-5 := by rw [e₁]; tri
  refine ⟨b.rnd_double _, b.rnd_double _, b.rnd_double _, k₄.trans (by norm_num), rest, ?_⟩
  have e₂ : P + (A * v.e + R) - 1 / 2 * log Q = 1 / 2 * (v.p + (v.a * v.e + v.r) - (log q.hi + δ)) + 1 / 2 * (δ - x)
      - 1 / 2 * (log (1 + x) - x) + (P - 1 / 2 * v.p) + ((A - 1 / 2 * v.a) * v.e + (R - 1 / 2 * v.r)) := by
    rw [e₁, ln]; ring
  change |P + (A * v.e + R) - 1 / 2 * log Q| + U * (|R| + |A * v.e + R|) ≤ _
  have total : |P + (A * v.e + R) - 1 / 2 * log Q| ≤ 1e-22 := by
    rw [e₂]
    refine (sum_of_halves _ _ _ _ _).trans ?_
    have := abs_add_le ((A - 1 / 2 * v.a) * v.e) (R - 1 / 2 * v.r)
    linarith
  rw [hU]; linarith

/-! ## The parts of log -/

/-- θ·y/λ beside other blades, for λ and 1/λ from `gaQuickRoot_near`. -/
theorem gaLogBlade_near (b : Build) {v : QuickParts ℝ} {i : DD ℝ} {t y θ : ℝ} (hv : v.Near θ 1.4e-21 1.6e-7)
    (hθ : |θ| ≤ 3.1416) (p : i.Ok) (t₀ : 0 < t) (h₂ : |i.val - 1 / t| ≤ 1 / 2 ^ 88 * (1 / t)) (hy : IsDouble y)
    (yt : |y| ≤ t) : (b.quickTimesTight (b.quickRatio y i) (b.pairOf v)).Near (y / t * θ) 1.5e-21 2e-7 := by
  have hU := U_val
  have hη := η_pos
  have η₁ : η ≤ 1e-60 := by have := η_tri; norm_num at this ⊢; linarith
  obtain ⟨r₁, r₂, r₃⟩ := quickRatio_near b hy p t₀ yt h₂
  have rl := b.rnd_err (v.a * v.e + v.r)
  have rs := hv.rest
  have n := quickTimesTight_within b (h := 4) (k := 1) (e := 0.35e-21) (κ := 4.1e-8) (w := θ) (c := b.pairOf v) (by norm_num)
    r₁ r₂ r₃ (by rw [abs_div, abs_of_pos t₀]; exact div_le_one_of_le₀ yt t₀.le) hv.p
    (by change |b.rnd (v.a * v.e + v.r)| ≤ _; rw [hU] at rl; tri) (by norm_num) (by norm_num)
    (by have := hv.pair b; linarith) (hθ.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨n.p, n.a, n.r, n.e, n.rest.trans (by rw [hU]; linarith), n.err.trans (by rw [hU]; linarith)⟩

/-! ## The roots -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)
/-- `quick_roots_of`: w = √((√q + |s|)/2) and 1/2w. -/
def gaRoots (s : α) (q : DD α) : DD α × DD α :=
  let half (x : DD α) : DD α := ⟨b.rnd (1 / 2 * x.hi), b.rnd (1 / 2 * x.lo)⟩
  let m := (b.sqrtInv q).1
  let t := b.twoSum m.hi |s|
  let r := b.sqrtInv (half (b.fastTwoSum t.hi (b.rnd (t.lo + m.lo))))
  (r.1, half r.2)
end Machine

/-- `sqrtInv` in units of U². -/
theorem sqrtInv_rel (b : Build) {x : DD ℝ} {y k : ℝ} (h : RelDD x y k) (hk : k ≤ 1000) (y₀ : 1 / 2 ^ 250 ≤ y)
    (y₁ : y ≤ 2 ^ 250) :
    RelDD (b.sqrtInv x).1 (√y) (0.5006 * k + 7.01) ∧ RelDD (b.sqrtInv x).2 (1 / √y) (0.5007 * k + 24.01) := by
  obtain ⟨-, -, h₁, h₂⟩ := h.bounds hk
  have yp := h.pos
  have V₀ : 0 < U * U := mul_pos U_pos U_pos
  have V₁ := UU_le
  have k₀ := h.nonneg
  obtain ⟨o₁, o₂, T₀, e₁, e₂⟩ := sqrtInv_near b h.ok
    (by
      have e := tiny250_eq
      have : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 * 2 ^ (-250 : ℤ) := by
        rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [← e] at this; linarith)
    (by
      have : 2 * (2 : ℝ) ^ 250 ≤ 2 ^ (600 : ℤ) := by
        rw [← pow_succ', ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have two : x.hi ≤ 2 * y := by linarith
      exact two.trans ((by gcongr : 2 * y ≤ 2 * 2 ^ 250).trans this))
  have kV : k * (U * U) ≤ 1000 * 1e-31 := by gcongr
  have n := sqrt_near yp h.err (by linarith)
  have S₀ := sqrt_pos.2 yp
  set T := √x.val
  set S := √y
  have kVS : 0 ≤ k * (U * U) * S := by positivity
  have VS : 0 < U * U * S := by positivity
  have small : k * (U * U) * S ≤ 1000 * 1e-31 * S := by gcongr
  have T₁ := abs_le.1 n
  have TS : T ≤ 1.0001 * S := by linarith [T₁.2]
  refine ⟨⟨o₁, S₀, ?_⟩, ⟨o₂, by positivity, ?_⟩⟩
  · have e : (b.sqrtInv x).1.val - S = ((b.sqrtInv x).1.val - T) + (T - S) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : 7 * (U * U) * T ≤ 7 * (U * U) * (1.0001 * S) := by gcongr
    linarith
  · have iS : 0 < 1 / S := by positivity
    have iT : 1 / T ≤ 1.0001 * (1 / S) := by
      rw [mul_one_div, div_le_div_iff₀ T₀ S₀]; linarith [T₁.1]
    have q : |1 / T - 1 / S| ≤ 0.50066 * (k * (U * U)) * (1 / S) := by
      have e : 1 / T - 1 / S = -((T - S) * (1 / T) * (1 / S)) := by field_simp; ring
      rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / T), abs_of_pos iS]
      calc |T - S| * (1 / T) * (1 / S) ≤ 0.5006 * (k * (U * U)) * S * (1.0001 * (1 / S)) * (1 / S) := by gcongr
        _ = 0.5006 * 1.0001 * (k * (U * U)) * (S * (1 / S)) * (1 / S) := by ring
        _ ≤ _ := by rw [mul_one_div_cancel S₀.ne', mul_one]; gcongr; norm_num
    have e : (b.sqrtInv x).2.val - 1 / S = ((b.sqrtInv x).2.val - 1 / T) + (1 / T - 1 / S) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : 24 * (U * U) * (1 / T) ≤ 24 * (U * U) * (1.0001 * (1 / S)) := by gcongr
    have : 0 ≤ k * (U * U) * (1 / S) := by positivity
    have : 0 < U * U * (1 / S) := by positivity
    linarith

theorem isDouble_half {x : ℝ} (h : IsDouble x) (h₀ : 2 ^ (-900 : ℤ) ≤ |x|) (n : ℤ) (n₀ : 0 ≤ n) (n₁ : n ≤ 60) :
    IsDouble (x * 2 ^ (-n)) := by
  obtain ⟨m, e, hm, -, rfl⟩ := h
  refine ⟨m, e - n, hm, ?_, by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; rfl⟩
  by_contra hc
  push Not at hc
  have h₁ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
  have h₂ : |(m : ℝ) * 2 ^ e| < 2 ^ (-900 : ℤ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    calc |(m : ℝ)| * 2 ^ e ≤ 2 ^ 53 * 2 ^ e := by gcongr
      _ = 2 ^ (53 + e) := by rw [zpow_add₀ (by norm_num)]; norm_cast
      _ < _ := zpow_lt_zpow_right₀ (by norm_num) (by omega)
  linarith

theorem half_rel (b : Build) {x : DD ℝ} {y k : ℝ} (h : RelDD x y k) (hk : k ≤ 1000) (y₀ : 1 / 2 ^ 250 ≤ y) :
    RelDD ⟨b.rnd (1 / 2 * x.hi), b.rnd (1 / 2 * x.lo)⟩ (1 / 2 * y) (k + 0.001) := by
  obtain ⟨-, -, h₁, -⟩ := h.bounds hk
  have hη := η_le_UU
  have x₀ : 0 < x.hi := by have := h.pos; linarith
  have big : (2 : ℝ) ^ (-900 : ℤ) ≤ |x.hi| := by
    rw [abs_of_pos x₀]
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 * (1 / 2 ^ 250) := by
      rw [tiny250_eq, show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have d₁ : IsDouble (1 / 2 * x.hi) := by
    have := isDouble_half h.ok.hi big 1 (by norm_num) (by norm_num)
    rwa [zpow_neg_one, show x.hi * 2⁻¹ = 1 / 2 * x.hi by ring] at this
  have d₂ : IsDouble (U * (1 / 2 * x.hi)) := by
    have := isDouble_half h.ok.hi big 54 (by norm_num) (by norm_num)
    rwa [show x.hi * 2 ^ (-54 : ℤ) = U * (1 / 2 * x.hi) by
      unfold U; rw [show (-54 : ℤ) = -53 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num; ring] at this
  have small := h.ok.small
  rw [abs_of_pos x₀] at small
  have lo : |b.rnd (1 / 2 * x.lo)| ≤ U * (1 / 2 * x.hi) := by
    have s := abs_le.1 small
    rw [abs_le]
    constructor
    · have := b.rnd_mono (show -(U * (1 / 2 * x.hi)) ≤ 1 / 2 * x.lo by linarith [s.1])
      rwa [b.rnd_eq d₂.neg] at this
    · have := b.rnd_mono (show 1 / 2 * x.lo ≤ U * (1 / 2 * x.hi) by linarith [s.2])
      rwa [b.rnd_eq d₂] at this
  have half := b.rnd_mul_zpow h.ok.lo (-1)
  rw [zpow_neg_one, show x.lo * 2⁻¹ = 1 / 2 * x.lo by ring] at half
  rw [b.rnd_eq d₁]
  refine ⟨⟨d₁, b.rnd_double _, by dsimp only; rw [abs_of_pos (by linarith : 0 < 1 / 2 * x.hi)]; exact lo⟩, by linarith [h.pos], ?_⟩
  have ηy : η ≤ 0.0005 * (U * U) * y := by
    have t : η ≤ 2 ^ (-800 : ℤ) * (1 / 2 ^ 250) := by
      unfold η; rw [tiny250_eq, ← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have c : (2 : ℝ) ^ (-800 : ℤ) ≤ 0.0005 * (U * U) := by
      calc (2 : ℝ) ^ (-800 : ℤ) ≤ 2 ^ (-120 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := by rw [U_val]; norm_num
    calc η ≤ 2 ^ (-800 : ℤ) * (1 / 2 ^ 250) := t
      _ ≤ 0.0005 * (U * U) * y := mul_le_mul c y₀ (by positivity) (by have := mul_self_nonneg U; linarith)
  have e : (⟨1 / 2 * x.hi, b.rnd (1 / 2 * x.lo)⟩ : DD ℝ).val - 1 / 2 * y
      = 1 / 2 * (x.val - y) + (b.rnd (1 / 2 * x.lo) - 1 / 2 * x.lo) := by unfold DD.val; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [h.err]

/-- **w = √((√Q + |s|)/2) and 1/2w**, for Q within `k·U²` of the pair `q`, up to 2^±200. -/
theorem gaRoots_near (b : Build) {q : DD ℝ} {Q s k : ℝ} (h : RelDD q Q k) (hk : k ≤ 1000) (Q₀ : 1 / 2 ^ 200 ≤ Q)
    (Q₁ : Q ≤ 2 ^ 200) (hs : IsDouble s) (s₁ : |s| ≤ √Q) :
    RelDD (b.gaRoots s q).1 √(1 / 2 * (√Q + |s|)) (0.2507 * k + 11.6)
      ∧ RelDD (b.gaRoots s q).2 (1 / 2 * (1 / √(1 / 2 * (√Q + |s|)))) (0.2508 * k + 28.6) := by
  have p : (2 : ℝ) ^ 200 ≤ 2 ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p' : 1 / (2 : ℝ) ^ 250 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) p
  have QQ := h.pos
  have k₀ := h.nonneg
  obtain ⟨m, -⟩ := sqrtInv_rel b h hk (p'.trans Q₀) (Q₁.trans p)
  have R₀ : 1 / 2 ^ 100 ≤ √Q := le_sqrt_of_sq_le (by rw [div_pow, one_pow, ← pow_mul]; exact Q₀)
  have R₁ : √Q ≤ 2 ^ 100 := (sqrt_le_sqrt Q₁).trans (by
    rw [show (2 : ℝ) ^ 200 = (2 ^ 100) ^ 2 by rw [← pow_mul]]; exact (sqrt_sq (by positivity)).le)
  have hU := U_val
  have VV := UU_val
  have hη := η_le_UU
  have hη₀ := η_pos
  have ηR : η ≤ 1e-6 * (U * U * √Q) := by
    have t : η ≤ 2 ^ (-900 : ℤ) * (1 / 2 ^ 100) := by
      rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by rw [zpow_neg, one_div]; rfl]
      unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have c : (2 : ℝ) ^ (-900 : ℤ) ≤ 1e-6 * (U * U) := by
      calc (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := by rw [U_val]; norm_num
    calc η ≤ 2 ^ (-900 : ℤ) * (1 / 2 ^ 100) := t
      _ ≤ 1e-6 * (U * U) * √Q := mul_le_mul c R₀ (by positivity) (by positivity)
      _ = _ := by ring
  unfold Machine.gaRoots
  dsimp only
  obtain ⟨-, v₂, h₁, h₂⟩ := m.bounds (by linarith)
  have me := m.err
  have ml := m.ok.lo_le
  set M := (b.sqrtInv q).1
  set S := √Q
  have S₀ : 0 < S := m.pos
  have a₀ := abs_nonneg s
  obtain ⟨t₁, t₂, -⟩ := b.twoSum_spec m.ok.hi hs.abs
  have tl := t₁.lo_le
  set t := b.twoSum M.hi |s|
  have M₀ : 0 < M.val := by linarith [(m.bounds (by linarith)).1]
  rw [t₂, abs_of_pos (by linarith : 0 < M.hi + |s|)] at tl
  rw [abs_of_pos M₀] at ml
  have r := b.rnd_err (t.lo + M.lo)
  set l := b.rnd (t.lo + M.lo)
  have tm : |t.lo + M.lo| ≤ 2.003 * U * (S + |s|) := by rw [hU] at *; tri
  have l₁ : |l| ≤ 2.004 * U * (S + |s|) := by rw [VV] at ηR; rw [hU] at *; tri
  have th : 0.9999 * (S + |s|) ≤ t.hi := by
    have e : t.hi = M.hi + |s| - t.lo := by rw [← t₂]; unfold DD.val; ring
    rw [e]; rw [hU] at tl; linarith [(abs_le.1 tl).2]
  obtain ⟨f₁, f₂, -⟩ := b.fastTwoSum_spec t₁.hi (b.rnd_double _ : IsDouble l) (Build.leads_of (by
    rw [abs_of_pos (by linarith : 0 < t.hi)]; have := Build.slack_pos; rw [hU] at l₁; linarith))
  have sum : RelDD (b.fastTwoSum t.hi l) (S + |s|) (0.5006 * k + 9.02) := by
    refine ⟨f₁, by linarith, ?_⟩
    have e : (b.fastTwoSum t.hi l).val - (S + |s|) = (l - (t.lo + M.lo)) + (M.val - S) := by
      have e' : t.hi = M.hi + |s| - t.lo := by rw [← t₂]; unfold DD.val; ring
      rw [f₂, e']; unfold DD.val; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have g₁ : U * |t.lo + M.lo| ≤ 2.003 * (U * U * (S + |s|)) := by
      calc U * |t.lo + M.lo| ≤ U * (2.003 * U * (S + |s|)) := by have := U_pos; gcongr
        _ = _ := by ring
    have g₂ : (0.5006 * k + 7.01) * (U * U) * S ≤ (0.5006 * k + 7.01) * (U * U) * (S + |s|) := by gcongr; linarith
    have g₃ : U * U * S ≤ U * U * (S + |s|) := by gcongr; linarith
    linarith
  have H₀ : 1 / 2 ^ 250 ≤ S + |s| := by
    have : 1 / (2 : ℝ) ^ 250 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  have h' := half_rel b sum (by linarith) H₀
  have half₀ : 1 / 2 ^ 250 ≤ 1 / 2 * (S + |s|) := by
    have : 1 / (2 : ℝ) ^ 250 ≤ 1 / 2 * (1 / 2 ^ 100) := by norm_num
    linarith
  have half₁ : 1 / 2 * (S + |s|) ≤ 2 ^ 250 := by
    have : (2 : ℝ) ^ 100 ≤ 2 ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨w, i⟩ := sqrtInv_rel b h' (by linarith) half₀ half₁
  refine ⟨w.mono (by linarith), (half_rel b i (by linarith) ?_).mono (by linarith)⟩
  rw [one_div_le_one_div (by positivity) w.pos]
  refine (sqrt_le_sqrt half₁).trans ?_
  rw [show (2 : ℝ) ^ 250 = (2 ^ 125) ^ 2 by rw [← pow_mul], sqrt_sq (by positivity)]
  exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)

/-- A double times a pair of the roots: against its product with the exact value. -/
theorem quickRatio_rel (b : Build) {y I k : ℝ} {i : DD ℝ} (hy : IsDouble y) (h : RelDD i I k) (hk : k ≤ 1000) :
    IsDouble (b.quickRatio y i).hi ∧ |(b.quickRatio y i).lo| ≤ 2.1 * U * |y * I| + 5 * η
      ∧ |(b.quickRatio y i).val - y * I| ≤ (k + 3.2) * (U * U) * |y * I| + 5 * η := by
  have hU := U_val
  have hη := η_pos
  have I₀ := h.pos
  have V₀ : 0 < U * U := mul_pos U_pos U_pos
  obtain ⟨v₁, v₂, h₁, h₂⟩ := h.bounds hk
  have ie := h.err
  have il := h.ok.lo_le
  rw [abs_of_pos (by linarith : 0 < i.val)] at il
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hy h.ok.hi
  unfold Machine.quickRatio
  dsimp only
  set p := b.twoProd y i.hi
  have times : ∀ {z c : ℝ}, |z| ≤ c * I → |y * z| ≤ c * |y * I| := fun {z c} hz => by
    rw [abs_mul, abs_mul, abs_of_pos I₀]
    calc |y| * |z| ≤ |y| * (c * I) := by gcongr
      _ = _ := by ring
  have m₁ := times (z := i.hi) (c := 1.0000002) (by rw [abs_of_pos (by linarith)]; exact h₂)
  have m₂ := times (z := i.lo) (c := 1.0011 * U) (by rw [hU] at *; linarith)
  have m₃ := times ie
  have q₁ := b.prod_err 115 y i.lo
  set s := b.prod 115 y i.lo
  have r₁ := b.rnd_err (p.lo + s)
  set r := b.rnd (p.lo + s)
  have a₀ := abs_nonneg (y * I)
  have s₁ : |s| ≤ 1.0012 * U * |y * I| + η := by rw [hU] at *; tri
  have sum : |p.lo + s| ≤ 2.002 * U * |y * I| + 3 * η := by rw [hU] at *; tri
  have k₀ := h.nonneg
  refine ⟨p₁, ?_, ?_⟩
  · rw [hU] at *; tri
  · have split : p.hi + r - y * I = (p.val - y * i.hi) + (r - (p.lo + s)) + (s - y * i.lo) + y * (i.val - I) := by
      unfold DD.val; ring
    change |p.hi + r - y * I| ≤ _
    rw [split]
    have g₁ : U * |p.lo + s| ≤ 2.002 * (U * U * |y * I|) + η := by
      calc U * |p.lo + s| ≤ U * (2.002 * U * |y * I| + 3 * η) := by have := U_pos; gcongr
        _ = 2.002 * (U * U * |y * I|) + 3 * U * η := by ring
        _ ≤ _ := by rw [hU]; linarith
    have g₂ : U * |y * i.lo| ≤ 1.0011 * (U * U * |y * I|) := by
      calc U * |y * i.lo| ≤ U * (1.0011 * U * |y * I|) := by have := U_pos; gcongr
        _ = _ := by ring
    have : 0 ≤ U * U * |y * I| := by positivity
    clear hU
    tri

/-- `quickSquares_near` in units of U², for few squares. -/
theorem quickSquares_rel (b : Build) {y : List ℝ} (hy : ∀ x ∈ y, IsDouble x) (hn : y.length ≤ 14)
    (h₀ : 2 ^ (-600 : ℤ) ≤ (y.map fun x => x * x).sum) :
    RelDD (b.quickSquares y) (y.map fun x => x * x).sum (5.001 * y.length ^ 2) := by
  obtain ⟨o, -, -⟩ := quickSquares_near b hy (by omega) h₀
  have h := squares_fold b y hy (z := ⟨0, 0⟩) (s := 0) (n := 0)
    ⟨isDouble_zero, isDouble_zero, by simp, by simp [DD.val]⟩ le_rfl (by omega)
  rw [zero_add, zero_add] at h
  refine ⟨o, lt_of_lt_of_le (by positivity) h₀, ?_⟩
  have hU := U_val
  have hη := η_pos
  unfold Machine.quickSquares
  dsimp only
  set z := List.foldl _ _ y
  set s := (y.map fun x => x * x).sum
  have s₀ : 0 < s := lt_of_lt_of_le (by positivity) h₀
  have ηs : η ≤ 1e-60 * s := by
    calc η ≤ 2 ^ (-200 : ℤ) * 2 ^ (-600 : ℤ) := by
          unfold η; rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 1e-60 * s := by gcongr; norm_num
  have n₁ : ((y.length : ℕ) : ℝ) ≤ 14 := by exact_mod_cast hn
  have n₀ : (0 : ℝ) ≤ (y.length : ℕ) := by positivity
  have a₁ : |z.lo| ≤ 50 * (U * s) := by
    have q : 3 * ((y.length : ℕ) : ℝ) * (U * s) + 5 * (y.length : ℕ) * η ≤ 3 * 14 * (U * s) + 5 * 14 * η := by
      have := U_pos; gcongr
    have := h.small
    rw [hU] at *; linarith
  have a₂ : |z.val - s| ≤ 1e-20 * s := by
    have q : 5 * ((y.length : ℕ) : ℝ) ^ 2 * (U * U * s) + 9 * (y.length : ℕ) ^ 2 * η
        ≤ 5 * 14 ^ 2 * (U * U * s) + 9 * 14 ^ 2 * η := by gcongr
    have := h.err
    rw [hU] at *; linarith
  have zh : 0.9999 * s ≤ z.hi := by
    have e : z.hi = s + (z.val - s) - z.lo := by unfold DD.val; ring
    rw [e]; rw [hU] at a₁; linarith [(abs_le.1 a₁).2, (abs_le.1 a₂).1]
  obtain ⟨-, o₂, -⟩ := b.fastTwoSum_spec h.hi h.lo (Build.leads_of (by
    rw [abs_of_pos (by linarith : 0 < z.hi)]; have := Build.slack_pos; rw [hU] at a₁; linarith))
  rw [o₂]
  refine h.err.trans ?_
  have : 9 * ((y.length : ℕ) : ℝ) ^ 2 * η ≤ 9 * (y.length : ℕ) ^ 2 * (1e-5 * (U * U) * s) := by
    gcongr; refine ηs.trans ?_; gcongr; rw [hU]; norm_num
  have : 0 ≤ ((y.length : ℕ) : ℝ) ^ 2 * (U * U * s) := by have := mul_self_nonneg U; positivity
  linarith

/-! ## The parts of sqrt -/

/-- **√x to the right of 0**, x = s + y with s ≥ 0: the scalar part w and the parts y/2w; and to the left, λ/2w and
w·y/λ. `n` is the number of squares in Q = s² + λ², which counts for λ² too. -/
theorem gaSqrt_near (b : Build) {q z : DD ℝ} {Q Z s y k : ℝ} (hq : RelDD q Q k) (hz : RelDD z Z k) (hk : k ≤ 990)
    (Z₀ : 1 / 2 ^ 200 ≤ Z) (ZQ : Z ≤ Q) (Q₁ : Q ≤ 2 ^ 200) (hs : IsDouble s) (s₁ : |s| ≤ √Q) (hy : IsDouble y) :
    let w := √(1 / 2 * (√Q + |s|))
    let r := b.gaRoots s q
    let l := b.sqrtInv z
    RelDD (b.ddMul l.1 r.2) (√Z * (1 / 2 * (1 / w))) (0.752 * k + 43.7)
      ∧ |(b.quickRatio y (b.ddMul l.2 r.1)).val - y * (1 / √Z * w)| ≤ (0.752 * k + 47) * (U * U) * |y * (1 / √Z * w)| + 5 * η
      ∧ |(b.quickRatio y r.2).val - y * (1 / 2 * (1 / w))| ≤ (0.2508 * k + 31.8) * (U * U) * |y * (1 / 2 * (1 / w))| + 5 * η := by
  intro w r l
  have p : (2 : ℝ) ^ 200 ≤ 2 ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p' : 1 / (2 : ℝ) ^ 250 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) p
  have k₀ := hq.nonneg
  obtain ⟨r₁, r₂⟩ := gaRoots_near b hq (by linarith) (Z₀.trans ZQ) Q₁ hs s₁
  obtain ⟨l₁, l₂⟩ := sqrtInv_rel b hz (by linarith) (p'.trans Z₀) ((ZQ.trans Q₁).trans p)
  have sq100 : √((2 : ℝ) ^ 200) = 2 ^ 100 := by
    rw [show (2 : ℝ) ^ 200 = (2 ^ 100) ^ 2 by rw [← pow_mul]]; exact sqrt_sq (by positivity)
  have R₁ : √Q ≤ 2 ^ 100 := (sqrt_le_sqrt Q₁).trans sq100.le
  have S₁ : √Z ≤ 2 ^ 100 := (sqrt_le_sqrt (ZQ.trans Q₁)).trans sq100.le
  have S₀ : 1 / 2 ^ 100 ≤ √Z := le_sqrt_of_sq_le (by rw [div_pow, one_pow, ← pow_mul]; exact Z₀)
  have Rq : √Z ≤ √Q := sqrt_le_sqrt ZQ
  have w₀ : 0 < w := r₁.pos
  have a₀ := abs_nonneg s
  have w₁ : w ≤ 2 ^ 51 := by
    refine (sqrt_le_sqrt (show 1 / 2 * (√Q + |s|) ≤ (2 ^ 51) ^ 2 by
      refine (show _ ≤ (2 : ℝ) ^ 100 by linarith).trans ?_
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))).trans ?_
    exact (sqrt_sq (by positivity)).le
  have w₂ : 1 / 2 ^ 51 ≤ w := le_sqrt_of_sq_le (by
    refine (show (1 / 2 ^ 51 : ℝ) ^ 2 ≤ 1 / 2 * (1 / 2 ^ 100) by norm_num).trans ?_
    linarith)
  have i₁ : 1 / 2 ^ 51 ≤ 1 / w := one_div_le_one_div_of_le w₀ w₁
  have i₂ : 1 / 2 ^ 100 ≤ 1 / √Z := one_div_le_one_div_of_le (by linarith [show (0 : ℝ) < 1 / 2 ^ 100 by positivity]) S₁
  have c₁ : 1 / (2 : ℝ) ^ 250 ≤ √Z * (1 / 2 * (1 / w)) := by
    calc 1 / (2 : ℝ) ^ 250 ≤ 1 / 2 ^ 100 * (1 / 2 * (1 / 2 ^ 51)) := by norm_num
      _ ≤ _ := by gcongr
  have c₂ : 1 / (2 : ℝ) ^ 250 ≤ 1 / √Z * w := by
    calc 1 / (2 : ℝ) ^ 250 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 51) := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨(l₁.mul b r₂ (by linarith) (by linarith) c₁).mono (by linarith), ?_, ?_⟩
  · obtain ⟨-, -, e⟩ := quickRatio_rel b hy (l₂.mul b r₁ (by linarith) (by linarith) c₂) (by linarith)
    refine e.trans ?_
    have : 0 ≤ U * U * |y * (1 / √Z * w)| := by have := mul_self_nonneg U; positivity
    linarith [mul_nonneg k₀ this]
  · obtain ⟨-, -, e⟩ := quickRatio_rel b hy r₂ (by linarith)
    refine e.trans (le_of_eq ?_)
    ring

end Libq
