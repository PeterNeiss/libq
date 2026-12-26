module

public import Libq.TanCall

/-!
# The quick kernel of tan, and the call with it

`quick_tan_value` (include/q/math/detail/dd.hpp): a double t next to the quotient of the quick sine and cosine, and what it
leaves, which the decision divides by the cosine.
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- From the pairs of sin and cos. -/
def quickTanOf (s c : DD α) : QuickParts α :=
  let w := b.rnd (1 / b.rnd (c.hi + c.lo))
  let t := b.rnd (s.hi * w)
  ⟨t, w, b.rnd (-t * c.lo + b.rnd (b.rnd (-t * c.hi + s.hi) + s.lo)), 0⟩
def quickTanParts (x : α) : QuickParts α := b.quickTanOf (b.quickTrig false x) (b.quickTrig true x)

end Machine

set_option maxHeartbeats 1000000 in
/-- **The quotient**, for a sine and a cosine within `e` whose low parts are small, away from the poles. -/
theorem quickTanOf_near (b : Build) {s c : DD ℝ} {y e : ℝ} (sh : IsDouble s.hi) (sl : IsDouble s.lo) (ch : IsDouble c.hi) (cl : IsDouble c.lo)
    (s₁ : |s.lo| ≤ 7.6e-5) (c₁ : |c.lo| ≤ 7.6e-5) (es : |s.val - sin y| ≤ e) (ec : |c.val - cos y| ≤ e)
    (e₀ : 5e-20 ≤ e) (e₁ : e ≤ 1e-14) (c₀ : b.rnd (c.hi + c.lo) ≠ 0) (reach : e * (1 + |(b.quickTanOf s c).p|) ≤ 1e-9) :
    cos y ≠ 0 ∧ |Real.tan y| ≤ 1.001 * (1 + |(b.quickTanOf s c).p|)
      ∧ (b.quickTanOf s c).Near (Real.tan y) ((1.005 * e + 5.2e-20) * (1 + |(b.quickTanOf s c).p|) ^ 2)
          (7.8e-5 * (1 + |(b.quickTanOf s c).p|)) := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  unfold Machine.quickTanOf at reach ⊢
  dsimp only at reach ⊢
  set d := b.rnd (c.hi + c.lo) with hd
  set C := c.val with hC
  have dC : |d - C| ≤ U * |C| + η := b.rnd_err _
  set w := b.rnd (1 / d) with hw
  have w₁ := b.rnd_err (1 / d)
  rw [← hw] at w₁
  set t := b.rnd (s.hi * w) with ht
  have t₁ := b.rnd_err (s.hi * w)
  rw [← ht] at t₁
  have at₀ := abs_nonneg t
  have tT : 1 + |t| ≤ 2e10 := by
    have : 5e-20 * (1 + |t|) ≤ e * (1 + |t|) := by gcongr
    linarith
  have shv : s.hi = s.val - s.lo := by unfold DD.val; ring
  have sv : |s.val| ≤ 1.00001 := by
    have := abs_add_le (s.val - sin y) (sin y)
    rw [sub_add_cancel] at this
    have := abs_sin_le_one y
    linarith
  have sH : |s.hi| ≤ 1.0001 := by rw [shv]; have := abs_sub s.val s.lo; linarith
  have ex : 1 / d * d = 1 := by field_simp
  have dd₀ : 0 < |d| := abs_pos.2 c₀
  -- next to a pole t would be larger
  have C₁ : 1e-11 ≤ |C| := by
    by_contra hc
    push Not at hc
    have cy : |cos y| ≤ 1.1e-11 := by
      have := abs_sub C (C - cos y)
      rw [sub_sub_cancel] at this
      linarith
    have sy : 0.999 ≤ |sin y| := by
      have h := sin_sq_add_cos_sq y
      have k : |cos y| ^ 2 ≤ (1.1e-11 : ℝ) ^ 2 := by gcongr
      by_contra hn
      push Not at hn
      have k' : |sin y| ^ 2 < (0.999 : ℝ) ^ 2 := pow_lt_pow_left₀ hn (abs_nonneg _) (by norm_num)
      norm_num at k k'; linarith
    have sh₁ : 0.998 ≤ |s.hi| := by
      have := abs_sub s.val (s.val - sin y)
      rw [sub_sub_cancel] at this
      have := abs_add_le s.hi s.lo
      change |s.val| ≤ _ at this
      linarith
    have d₁ : |d| ≤ 1.01e-11 := by
      have := abs_sub_abs_le_abs_sub d C
      rw [hU] at dC; linarith
    have i₁ : 9.9e10 ≤ |1 / d| := by
      rw [abs_div, abs_one, le_div_iff₀ dd₀]; linarith
    have w₂ : 9.8e10 ≤ |w| := by
      have := abs_sub_abs_le_abs_sub (1 / d) w
      rw [abs_sub_comm] at this
      rw [hU] at w₁; linarith
    have p₁ : 9.7e10 ≤ |s.hi * w| := by
      rw [abs_mul]
      calc (9.7e10 : ℝ) ≤ 0.998 * 9.8e10 := by norm_num
        _ ≤ _ := by gcongr
    have := abs_sub_abs_le_abs_sub (s.hi * w) t
    rw [abs_sub_comm] at this
    rw [hU] at t₁; linarith
  have Cp : 0 < |C| := lt_of_lt_of_le (by norm_num) C₁
  have Cn : C ≠ 0 := abs_pos.1 Cp
  have C₂ : |C| ≤ 1.00001 := by
    have := abs_add_le (C - cos y) (cos y)
    rw [sub_add_cancel] at this
    have := abs_cos_le_one y
    linarith
  -- w is 1/C within two roundings
  have dC' : |d - C| ≤ 1.00001 * U * |C| := by rw [hU] at *; linarith
  have d₂ : |d| ≤ 1.0001 := by
    have := abs_sub_abs_le_abs_sub d C
    rw [hU] at dC'; linarith
  have wd : |w * d - 1| ≤ U + η * 1.0001 := by
    have e : w * d - 1 = (w - 1 / d) * d := by rw [sub_mul, ex]
    rw [e, abs_mul]
    calc |w - 1 / d| * |d| ≤ (U * |1 / d| + η) * |d| := by gcongr
      _ = U * |1 / d * d| + η * |d| := by rw [abs_mul]; ring
      _ ≤ _ := by rw [ex, abs_one, mul_one]; gcongr
  have wC : |w * C - 1| ≤ 2.001 * U := by
    have e : w * C - 1 = (w * d - 1) - w * (d - C) := by ring
    have h₁ : |w * (d - C)| ≤ 1.00001 * U * |w * C| := by
      rw [abs_mul, abs_mul]
      calc _ ≤ |w| * (1.00001 * U * |C|) := by gcongr
        _ = _ := by ring
    have h₂ := abs_add_le (w * C - 1) 1
    rw [sub_add_cancel, abs_one] at h₂
    have h₃ := abs_sub (w * d - 1) (w * (d - C))
    rw [← e] at h₃
    rw [hU] at *; linarith
  have wC₁ : |w * C| ≤ 1.0001 := by
    have h₂ := abs_add_le (w * C - 1) 1
    rw [sub_add_cancel, abs_one] at h₂
    rw [hU] at wC; linarith
  -- t·C against the sine
  have tC : |t * C - s.hi| ≤ 3.4e-16 := by
    have e : t * C - s.hi = s.hi * (w * C - 1) + (t - s.hi * w) * C := by ring
    have h₁ : |s.hi * (w * C - 1)| ≤ 1.0001 * (2.001 * U) := abs_mul_le sH wC
    have h₂ : |(t - s.hi * w) * C| ≤ U * (1.0001 * 1.0001) + η * 1.00001 := by
      rw [abs_mul]
      calc _ ≤ (U * |s.hi * w| + η) * |C| := by gcongr
        _ = U * (|s.hi| * |w * C|) + η * |C| := by rw [abs_mul, abs_mul]; ring
        _ ≤ _ := by have := U_pos; gcongr
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith
  set Q := s.val - t * C with hQ
  have Q₁ : |Q| ≤ 7.6001e-5 := by
    have e : Q = s.lo - (t * C - s.hi) := by rw [hQ, shv]; ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith
  -- the exact quotient of the pairs
  set τ := s.val / C with hτ
  have τt : τ - t = Q / C := by rw [hτ, hQ]; field_simp
  have far : |τ - t| ≤ 7.6001e6 := by
    rw [τt, abs_div, div_le_iff₀ Cp]; linarith
  have τ₁ := abs_add_le (τ - t) t
  rw [sub_add_cancel] at τ₁
  have e₃ : 0 ≤ e := by linarith
  obtain ⟨cy, q₁, q₂, -⟩ := tan_quot (sin_sq_add_cos_sq y) es ec Cn (by
    rw [← hτ]
    calc e * (1 + |τ|) ≤ e * (1 + |t| + 7.6001e6) := mul_le_mul_of_nonneg_left (by linarith) e₃
      _ = e * (1 + |t|) + e * 7.6001e6 := by ring
      _ ≤ 1e-9 + 1e-14 * 7.6001e6 := by gcongr
      _ ≤ _ := by norm_num)
  rw [← hτ, ← tan_eq_sin_div_cos] at q₁
  rw [← hτ] at q₂
  have iC : 1 / |C| ≤ 1.00201 * (1 + |τ|) := by rw [div_le_iff₀ Cp]; linarith
  have aT₀ := abs_nonneg τ
  have grow : 1 + |τ| ≤ 1.0001 * (1 + |t|) := by
    have : |τ - t| ≤ 7.6001e-5 * (1.00201 * (1 + |τ|)) := by
      rw [τt, abs_div, div_eq_mul_one_div]; gcongr
    linarith
  set a := 1 + |t| with ha
  have a₁ : 1 ≤ a := by linarith
  -- what the code leaves
  have n₁ := b.rnd_err (-t * c.hi + s.hi)
  set m₁ := b.rnd (-t * c.hi + s.hi)
  have n₂ := b.rnd_err (m₁ + s.lo)
  set m₂ := b.rnd (m₁ + s.lo)
  have n₃ := b.rnd_err (-t * c.lo + m₂)
  set q := b.rnd (-t * c.lo + m₂)
  have tl : |t * c.lo| ≤ (a - 1) * 7.6e-5 := by rw [abs_mul, ha, add_sub_cancel_left]; gcongr
  have o₁ : |-t * c.hi + s.hi| ≤ 7.6001e-5 * a := by
    have e : -t * c.hi + s.hi = t * c.lo - (t * C - s.hi) := by rw [hC]; unfold DD.val; ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith
  have o₂ : |m₁ + s.lo| ≤ 7.6002e-5 * a := by
    have e : m₁ + s.lo = (m₁ - (-t * c.hi + s.hi)) + t * c.lo + (s.lo - (t * C - s.hi)) := by rw [hC]; unfold DD.val; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_sub _ _)).trans ?_)
    rw [hU] at *; linarith
  have qQ₀ : |-t * c.lo + m₂ - Q| ≤ U * (15.2003e-5 * a) + 2 * η := by
    have e : -t * c.lo + m₂ - Q = (m₂ - (m₁ + s.lo)) + (m₁ - (-t * c.hi + s.hi)) := by rw [hQ, hC]; unfold DD.val; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h₁ : U * |m₁ + s.lo| ≤ U * (7.6002e-5 * a) := by have := U_pos; gcongr
    have h₂ : U * |-t * c.hi + s.hi| ≤ U * (7.6001e-5 * a) := by have := U_pos; gcongr
    linarith
  have o₃ : |-t * c.lo + m₂| ≤ 7.6002e-5 * a := by
    have := abs_sub_abs_le_abs_sub (-t * c.lo + m₂) Q
    rw [hU] at *; linarith
  have qQ : |q - Q| ≤ 2.2802e-4 * U * a := by
    have := abs_add_le (q - (-t * c.lo + m₂)) (-t * c.lo + m₂ - Q)
    rw [show q - (-t * c.lo + m₂) + (-t * c.lo + m₂ - Q) = q - Q by ring] at this
    rw [hU] at *; linarith
  have q₃ : |q| ≤ 7.6002e-5 := by
    have := abs_sub_abs_le_abs_sub q Q
    rw [hU] at *; linarith
  -- the sum against the quotient
  have aa : a ≤ a ^ 2 := by nlinarith
  have iC' : 1 / |C| ≤ 1.0022 * a := iC.trans (by linarith)
  have main : |t + (w * q + 0) - τ| ≤ 4.26e-20 * a ^ 2 := by
    have e : t + (w * q + 0) - τ = ((q - Q) + q * (w * C - 1)) * (1 / C) := by
      have : τ = t + Q / C := by linarith
      rw [this]; field_simp; ring
    have h₁ : |q * (w * C - 1)| ≤ 7.6002e-5 * (2.001 * U) := abs_mul_le q₃ wC
    have h₂ : |(q - Q) + q * (w * C - 1)| ≤ 4.25e-20 * a := by
      refine (abs_add_le _ _).trans ?_
      rw [hU] at *; linarith
    have h₃ : |1 / C| ≤ 1.0022 * a := by rw [abs_div, abs_one]; exact iC'
    rw [e]
    refine (abs_mul_le h₂ h₃).trans ?_
    have : 4.25e-20 * a * (1.0022 * a) = 4.25e-20 * 1.0022 * a ^ 2 := by ring
    rw [this]; gcongr; norm_num
  have size : |w * q + 0| ≤ 7.65e-5 * a := by
    have e : w * q + 0 = q * (w * C) * (1 / C) := by field_simp; ring
    rw [e]
    have h₃ : |1 / C| ≤ 1.0022 * a := by rw [abs_div, abs_one]; exact iC'
    exact (abs_mul_le (abs_mul_le q₃ wC₁) h₃).trans (by linarith)
  have tq : |τ - Real.tan y| ≤ 1.0045 * e * a ^ 2 := by
    refine q₁.trans ?_
    calc 1.004 * (e * (1 + |τ|) ^ 2) ≤ 1.004 * (e * (1.0001 * a) ^ 2) := by gcongr
      _ = 1.004 * 1.0001 ^ 2 * e * a ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨cy, ?_, ⟨b.rnd_double _, b.rnd_double _, isDouble_zero, ?_, size.trans (by gcongr; norm_num), ?_⟩⟩
  · have h := abs_sub τ (τ - Real.tan y)
    rw [sub_sub_cancel] at h
    have k : 1.0045 * e * a ^ 2 ≤ 1.0045 * 1e-9 * a := by
      calc _ = 1.0045 * (e * a) * a := by ring
        _ ≤ _ := by gcongr
    linarith
  · change |q| ≤ _
    refine q₃.trans ?_
    linarith
  · change |t + (w * q + 0) - Real.tan y| + U * (|0| + |w * q + 0|) ≤ _
    have h := abs_add_le (t + (w * q + 0) - τ) (τ - Real.tan y)
    rw [show t + (w * q + 0) - τ + (τ - Real.tan y) = t + (w * q + 0) - Real.tan y by ring] at h
    have k : U * |w * q + 0| ≤ 8.6e-21 * a ^ 2 := by
      calc _ ≤ U * (7.65e-5 * a) := by have := U_pos; gcongr
        _ ≤ 8.6e-21 * a := by rw [hU]; linarith
        _ ≤ _ := by gcongr
    rw [abs_zero, zero_add]
    have n : (1.005 * e + 5.2e-20) * a ^ 2 = 1.005 * e * a ^ 2 + 5.2e-20 * a ^ 2 := by ring
    have p : 0 ≤ e * a ^ 2 := by positivity
    rw [n]; linarith

/-! ## The code's bound -/

/-- `quick_kernel<fp_tan>::bound` and `limit` for the bound `T` of a value next to 0: `ddTanReach` is their `g`. -/
def Machine.quickTanBound {α : Type} [Field α] [LinearOrder α] (b : Machine α) (T t : α) : α :=
  b.rnd (b.ddTanReach T t * b.rnd (1 + |t|))
def Machine.quickTanLimit {α : Type} [Field α] [LinearOrder α] (b : Machine α) (T f t : α) : α :=
  b.rnd (b.quickTanBound T t * -(3 / 2 * f) + (1 / 2 - 1 / 2 ^ 40))
/-- Where the code gives no bound: its `g` is past 2^-32, or the cosine is 0. -/
def quickTanFar (b : Build) (T x : ℝ) : Prop :=
  b.rnd ((b.quickTrig true x).hi + (b.quickTrig true x).lo) = 0 ∨ 1 / 2 ^ 32 < b.ddTanReach T (b.quickTanParts x).p

/-- The two bounds from below. -/
theorem quickTanBound_ge (b : Build) {T t : ℝ} (hT : 1.2e-19 ≤ T) :
    0.9999 * (T * (1 + |t|)) ≤ b.ddTanReach T t ∧ 0.9998 * (T * (1 + |t|) ^ 2) ≤ b.quickTanBound T t := by
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have t₀ := abs_nonneg t
  have T₀ : 0 ≤ T := by linarith
  have p₁ := rnd_ge b (by linarith : 0 ≤ 1 + |t|)
  set a := 1 + |t| with ha
  have a₁ : 1 ≤ a := by linarith
  have p₂ : 0.99999 * a ≤ b.rnd a := by rw [hU] at p₁; linarith
  have Ta : 1.2e-19 ≤ T * a := by nlinarith
  have aa : T * a ≤ T * a ^ 2 := by gcongr; nlinarith
  have g₁ := rnd_ge b (by positivity : 0 ≤ T * b.rnd a)
  have g₂ : T * (0.99999 * a) ≤ T * b.rnd a := by gcongr
  unfold Machine.quickTanBound Machine.ddTanReach
  rw [← ha]
  have g₃ : 0.99998 * (T * a) ≤ b.rnd (T * b.rnd a) := by rw [hU] at g₁; linarith
  refine ⟨by linarith, ?_⟩
  set g := b.rnd (T * b.rnd a)
  have r₀ : 0 ≤ b.rnd a := by linarith
  have h₁ := rnd_ge b (by positivity : 0 ≤ g * b.rnd a)
  have h₂ : 0.99998 * (T * a) * (0.99999 * a) ≤ g * b.rnd a := by gcongr
  have h₃ : 0.99998 * (T * a) * (0.99999 * a) = 0.99998 * 0.99999 * (T * a ^ 2) := by ring
  rw [hU] at h₁; linarith

theorem quickTan_near (b : Build) {x T : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 20) (hT : 1.2e-19 + 3.2e-21 * max 1 |x| ≤ T)
    (near : ¬quickTanFar b T x) :
    let v := b.quickTanParts x
    let E := 0.95 * (T * (1 + |v.p|) ^ 2)
    cos x ≠ 0 ∧ 1 + |Real.tan x| ≤ 2 ^ 67 ∧ v.Near (Real.tan x) E (7.8e-5 * (1 + |v.p|)) := by
  intro v E
  unfold quickTanFar at near
  push Not at near
  obtain ⟨c₀, reach⟩ := near
  obtain ⟨-, s₂, s₃, s₄⟩ := quickTrig_err b false hx hx'
  obtain ⟨-, c₂, c₃, c₄⟩ := quickTrig_err b true hx hx'
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, add_zero, one_mul, sin_add_pi_div_two] at s₄ c₄
  have m : max 1 |x| ≤ 2 ^ 20 := max_le (by norm_num) hx'
  have m₁ := le_max_left 1 |x|
  set M := max 1 |x|
  obtain ⟨g₁, -⟩ := quickTanBound_ge b (T := T) (t := v.p) (by linarith)
  change b.ddTanReach T v.p ≤ _ at reach
  have a₁ : 1 ≤ 1 + |v.p| := by linarith [abs_nonneg v.p]
  have eT : 6e-20 + 3.1e-21 * M ≤ T := by linarith
  have r : (6e-20 + 3.1e-21 * M) * (1 + |v.p|) ≤ 1e-9 := by
    have : (6e-20 + 3.1e-21 * M) * (1 + |v.p|) ≤ T * (1 + |v.p|) := by gcongr
    norm_num at reach g₁; linarith
  obtain ⟨h₁, h₂, h₃⟩ := quickTanOf_near b (s := b.quickTrig false x) (c := b.quickTrig true x) (y := x) (e := 6e-20 + 3.1e-21 * M)
    s₂ c₂ s₃ c₃ s₄ c₄ (by linarith) (by norm_num at m ⊢; linarith) c₀ r
  change |Real.tan x| ≤ 1.001 * (1 + |v.p|) at h₂
  refine ⟨h₁, ?_, ⟨h₃.p, h₃.a, h₃.r, h₃.e, h₃.rest, h₃.err.trans ?_⟩⟩
  · have : 6e-20 * (1 + |v.p|) ≤ 1e-9 := by
      refine le_trans ?_ r; gcongr; linarith
    norm_num at this ⊢; linarith
  · change _ * (1 + |v.p|) ^ 2 ≤ 0.95 * (T * (1 + |v.p|) ^ 2)
    rw [← mul_assoc]
    gcongr
    linarith

set_option maxHeartbeats 1000000 in
/-- **tan with the quick kernel** stores the same result in every build: `tan_determinism` for a double x, which goes to the
quick kernel first where `qu` holds, with the code's bound `T` next to 0. -/
theorem quickTan_determinism {o : Out} (hw : o.policy ≠ .wrap) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ 20) {Mag E KMax W : ℕ} (hMag : 1 ≤ Mag)
    (hx' : |(x : ℝ)| ≤ 2 ^ Mag) (hE : 1 ≤ E) (hW : 16 ≤ W) (hK : (o.last : ℝ) + 1 ≤ o.index (2 ^ KMax))
    (hK' : o.index (-2 ^ KMax) ≤ (o.first : ℝ) - 1)
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    {dbl : Bool} (size : TanSize) {rd : Reading} (hdbl : dbl = true → o.Small ∧ rd.Fits x ∧ (rd = .exact ∨ o.p ≤ o.q))
    {dd : Bool} (ddSize : DdTrigSize) {ddRd : DdReading} {lo hi margin : ℝ}
    (hdd : dd = true → DdConsts o lo hi margin ∧ ddRd.Fits x ∧ o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {qu : Bool} {qMargin T : ℝ} (hqu : qu = true → dd = true ∧ QuickConsts o lo hi qMargin ∧ IsDouble (x : ℝ)
      ∧ 1.2e-19 + 3.2e-21 * max 1 |(x : ℝ)| ≤ T)
    {fast : Build → Option Stored}
    (hf : ∀ b s, fast b = some s → (∃ n, (tanCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬b.tanPole size.NS (rd.double b x)
        ∧ (b.fpDecide o (tanValue b size x rd) (tanAttemptBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddTanFar b ddSize x ddRd full
        ∧ b.ddAnswer o false lo hi margin (ddTanValue b x ddRd full) (ddTanAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qu = true ∧ ¬quickTanFar b T x
        ∧ (b.ddAnswer o false lo hi qMargin (b.quickPair o (b.pairOf (b.quickTanParts (x : ℝ))))
            (b.quickTanBound T (b.quickTanParts (x : ℝ)).p) = some s
          ∨ b.partsAnswer o false (b.quickTanLimit T o.factor (b.quickTanParts (x : ℝ)).p) (b.quickTanParts (x : ℝ)) = some s)))
    (b₁ b₂ : Build) :
    (tanCall x Mag E KMax W quick).result o fast b₁ = (tanCall x Mag E KMax W quick).result o fast b₂ := by
  have hf' : ∀ b s, fast b = some s → (∃ n, (tanCall x Mag E KMax W quick).tableEntry o n = some s)
      ∨ (dbl = true ∧ ¬b.tanPole size.NS (rd.double b x)
        ∧ (b.fpDecide o (tanValue b size x rd) (tanAttemptBound b size x rd)).bind (o.finish false) = some s)
      ∨ (dd = true ∧ ∃ full, ¬ddTanFar b ddSize x ddRd full
        ∧ b.ddAnswer o false lo hi margin (ddTanValue b x ddRd full) (ddTanAttemptBound b ddSize x ddRd full) = some s)
      ∨ (qu = true ∧ ¬quickTanFar b T x
        ∧ (b.ddAnswer o false lo hi qMargin (b.quickPair o (b.pairOf (b.quickTanParts (x : ℝ))))
            (b.quickTanBound T (b.quickTanParts (x : ℝ)).p) = some s
          ∨ b.partsAnswer o false (b.quickTanLimit T o.factor (b.quickTanParts (x : ℝ)).p) (b.quickTanParts (x : ℝ)) = some s)) := hf
  refine tan_determinism_and hw hx hMag hx' hE hW hK hK' hq size hdbl ddSize hdd (fun narrow b s h => ?_) hf' b₁ b₂
  obtain ⟨hb, far, h⟩ := h
  obtain ⟨h₀, hc, dx, hT⟩ := hqu hb
  obtain ⟨cx, small, near⟩ := quickTan_near b dx hx hT far
  have hU := U_val
  have hη := η_pos
  have ηs : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have T₁ : 1.2e-19 ≤ T := by have := le_max_left 1 |(x : ℝ)|; linarith
  obtain ⟨-, g₂⟩ := quickTanBound_ge b (T := T) (t := (b.quickTanParts (x : ℝ)).p) T₁
  set v := b.quickTanParts (x : ℝ)
  set a := 1 + |v.p| with ha
  have a₁ : 1 ≤ a := by linarith [abs_nonneg v.p]
  have aa : a ≤ a ^ 2 := by nlinarith
  have Ta : 1.2e-19 * a ^ 2 ≤ T * a ^ 2 := by gcongr
  set G := b.quickTanBound T v.p with hG
  have G₀ : 1e-19 ≤ G := by linarith
  refine quick_kernel_answer (c := tanCall x Mag E KMax W quick) (inside := false) (by simp) (narrow h₀ cx small) b hc
    (hdd h₀).1.lo_le (hdd h₀).1.hi_ge near ?_ ((near.pair b).trans ?_) (fun hd => ?_) h
  · rw [hU]; linarith
  · linarith
  · have f₀ : 0 < o.factor := by have := o.hp; have := o.hq; unfold Out.factor; positivity
    have r := (abs_le.1 (b.rnd_err (G * -(3 / 2 * o.factor) + (1 / 2 - 1 / 2 ^ 40)))).2
    have n := abs_add_le (G * -(3 / 2 * o.factor)) (1 / 2 - 1 / 2 ^ 40)
    have GF : 0 ≤ G * o.factor := by positivity
    rw [show G * -(3 / 2 * o.factor) = -(3 / 2 * (G * o.factor)) by ring, abs_neg, abs_of_nonneg (by positivity),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 2 ^ 40)] at n
    change b.rnd (G * -(3 / 2 * o.factor) + (1 / 2 - 1 / 2 ^ 40)) ≤ _
    rw [show G * -(3 / 2 * o.factor) = -(3 / 2 * (G * o.factor)) by ring] at r ⊢
    have k : 0.9998 * (T * a ^ 2) * o.factor ≤ G * o.factor := by gcongr
    have k' : 0.95 * (T * a ^ 2) * o.factor ≤ 0.95011 * (G * o.factor) := by linarith
    rw [hU] at r
    linarith

end Libq
