module

public import Libq.DDTrig

/-!
# The quick kernel of sin and cos

`quick_sincos` (include/q/math/detail/dd.hpp) of a double x, |x| ≤ 2^20: one product with an error-free sum, the rest in
double, and the sum of the two parts as it is. In every build the value lies within `6·10^-20 + 3.1·10^-21·max(1, |x|)`.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- The low parts of π/128 in one double. -/
def quickPart : ℚ := 0x11a62633145c07 / 2 ^ 112

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- n: the integer that the sum with 1.5·2^52 leaves at its end. -/
def quickSteps (x : α) : ℤ := b.nint (b.rnd (b.rnd (x * (invPi128 : α) + 6755399441055744) - 6755399441055744))

/-- x − n·π/128. -/
def quickRest (x : α) : DD α :=
  let n : α := b.quickSteps x
  let r := b.fastTwoSum (b.rnd (-n * (piPart 0 : α) + x)) (-b.rnd (n * (piPart 1 : α)))
  ⟨r.hi, b.rnd (-n * (quickPart : α) + r.lo)⟩

/-- sin r − r.hi. -/
def quickSin (r : DD α) : α :=
  let z := b.rnd (r.hi * r.hi)
  b.rnd (b.rnd (r.hi * z) * b.horner b.sinCoef z 3 1 + r.lo)
/-- cos r − 1. -/
def quickCos (r : DD α) : α :=
  let z := b.rnd (r.hi * r.hi)
  b.rnd (z * b.horner b.cosCoef z 3 1 + -b.rnd (r.hi * r.lo))

/-- `quick_rotate`: x·(1 + cm) + y·(rh + ts). -/
def quickRotate (x y : DD α) (rh ts cm : α) : DD α :=
  let p := b.twoProd y.hi rh
  let s := b.fastTwoSum x.hi p.hi
  let l := b.rnd (y.lo * rh + b.rnd (x.lo + p.lo))
  ⟨s.hi, b.rnd (x.hi * cm + b.rnd (y.hi * ts + b.rnd (s.lo + l)))⟩

/-- The same in parts, before the last product (`quick_rotate`). -/
def quickRotateParts (x y : DD α) (rh ts cm : α) : QuickParts α :=
  let p := b.twoProd y.hi rh
  let s := b.fastTwoSum x.hi p.hi
  let l := b.rnd (y.lo * rh + b.rnd (x.lo + p.lo))
  ⟨s.hi, x.hi, cm, b.rnd (y.hi * ts + b.rnd (s.lo + l))⟩
def quickTrigParts (cosine : Bool) (x : α) : QuickParts α :=
  let r := b.quickRest x
  let t := b.trigTable cosine (b.quickSteps x)
  b.quickRotateParts t.1 t.2 r.hi (b.quickSin r) (b.quickCos r)

/-- `quick_sincos`. -/
def quickTrig (cosine : Bool) (x : α) : DD α :=
  let r := b.quickRest x
  let t := b.trigTable cosine (b.quickSteps x)
  b.quickRotate t.1 t.2 r.hi (b.quickSin r) (b.quickCos r)

end Machine

/-! ## The reduction -/

/-- The integer from the sum with 1.5·2^52: nearest to the exact value, with no rounding between. -/
theorem magic_near (b : Build) {t : ℝ} (t₁ : |t| ≤ 2 ^ 26) :
    |t - b.nint (b.rnd (b.rnd (t + 6755399441055744) - 6755399441055744))| ≤ 1 / 2 := by
  obtain ⟨t₂, t₃⟩ := abs_le.1 t₁
  -- an integer within ½ of the sum is a double
  have near := abs_le.1 (abs_sub_round t)
  set j := _root_.round t with hj
  have j₁ : |j + 6755399441055744| ≤ 2 ^ 53 := by
    have a₁ : (j : ℝ) ≤ 2 ^ 27 := by norm_num at t₃ ⊢; linarith
    have a₂ : -2 ^ 27 ≤ (j : ℝ) := by norm_num at t₂ ⊢; linarith
    have a₃ : j ≤ 2 ^ 27 := by exact_mod_cast a₁
    have a₄ : -2 ^ 27 ≤ j := by exact_mod_cast a₂
    rw [abs_le]; constructor <;> omega
  have d := isDouble_int j₁
  have n₁ := b.rnd_nearest (t + 6755399441055744) _ d
  have n₂ : |b.rnd (t + 6755399441055744) - (t + 6755399441055744)| ≤ 1 / 2 := by
    refine n₁.trans ?_
    rw [abs_le]; push_cast; constructor <;> linarith
  -- so is the rounded sum itself
  obtain ⟨m, hm⟩ : ∃ m : ℤ, b.rnd (t + 6755399441055744) = m := by
    have big : (2 : ℝ) ^ ((0 : ℤ) + 52) ≤ |b.rnd (t + 6755399441055744)| := by
      refine le_trans ?_ (le_abs_self _)
      have := (abs_le.1 n₂).1
      norm_num at t₂ ⊢; linarith
    obtain ⟨m, h⟩ := (b.rnd_double _).multiple_of big
    exact ⟨m, by rw [h]; simp⟩
  rw [hm] at n₂
  have m₁ : |m - 6755399441055744| ≤ 2 ^ 53 := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 n₂
    have a₃ : (m : ℝ) ≤ 6755399441055744 + 2 ^ 27 := by norm_num at t₃ ⊢; linarith
    have a₄ : 6755399441055744 - 2 ^ 27 ≤ (m : ℝ) := by norm_num at t₂ ⊢; linarith
    have a₅ : m ≤ 6755399441055744 + 2 ^ 27 := by exact_mod_cast a₃
    have a₆ : 6755399441055744 - 2 ^ 27 ≤ m := by exact_mod_cast a₄
    rw [abs_le]; constructor <;> omega
  have e : b.rnd ((m : ℝ) - 6755399441055744) = ((m - 6755399441055744 : ℤ) : ℝ) := by
    have := b.rnd_eq (isDouble_int m₁)
    push_cast at this ⊢; exact this
  have k : b.nint (b.rnd (b.rnd (t + 6755399441055744) - 6755399441055744)) = m - 6755399441055744 := by
    rw [hm, e]
    have a := b.nint_near ((m - 6755399441055744 : ℤ) : ℝ)
    rw [← Int.cast_sub, ← Int.cast_abs] at a
    have : |m - 6755399441055744 - b.nint ((m - 6755399441055744 : ℤ) : ℝ)| < 1 := by
      have : ((|m - 6755399441055744 - b.nint ((m - 6755399441055744 : ℤ) : ℝ)| : ℤ) : ℝ) < 1 := by linarith
      exact_mod_cast this
    have := Int.abs_lt_one_iff.1 this
    omega
  rw [k, abs_sub_comm]
  push_cast
  rw [show (m : ℝ) - 6755399441055744 - t = m - (t + 6755399441055744) by ring]
  exact n₂

theorem quickSteps_near (b : Build) {x : ℝ} (hx : |x| ≤ 2 ^ 20) :
    |x * (invPi128 : ℚ) - b.quickSteps x| ≤ 1 / 2 := by
  refine magic_near b ?_
  have := abs_mul_le hx (le_of_eq (abs_of_pos (by norm_num [invPi128] : (0 : ℝ) < ((invPi128 : ℚ) : ℝ))))
  refine this.trans ?_
  norm_num [invPi128]

/-- The first difference of a reduction, x − k·c₀, cancels by a factor of 2 at most on either side: exact. -/
theorem first_double {x C c₀ : ℝ} {k : ℤ} (hx : IsDouble x) (C₀ : 0 < C) (q : |x - k * C| ≤ 1 / 2 * C + 2 * U * |x|)
    (s₁ : C / 4294967296 ≤ C - c₀) (s₂ : C - c₀ ≤ C / 536870912) (d₀ : IsDouble ((k : ℝ) * c₀)) : IsDouble (x - k * c₀) := by
  have hU := U_val
  by_cases hk₀ : k = 0
  · rw [hk₀]; simpa using hx
  have N₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
  set P := |(k : ℝ)| * C with hP
  have P₁ : C ≤ P := by rw [hP]; nlinarith
  have kC : |(k : ℝ) * C| = P := by rw [abs_mul, abs_of_pos C₀]
  have X₁ := abs_sub_abs_le_abs_sub x (k * C)
  rw [kC] at X₁
  have XP : |x| ≤ 1.51 * P := by rw [hU] at q; linarith
  have r₁ : P / 4294967296 ≤ |(k : ℝ)| * (C - c₀) := by rw [hP, mul_div_assoc]; gcongr
  have r₂ : |(k : ℝ)| * (C - c₀) ≤ P / 536870912 := by rw [hP, mul_div_assoc]; gcongr
  have q' : |x - k * C| ≤ 1 / 2 * C + 4 * U * (P + C / 2) := by
    refine q.trans ?_; rw [hU]; linarith
  have main : |x - k * c₀| ≤ |x| ∧ |x - k * c₀| ≤ |(k : ℝ) * c₀| := by
    rcases lt_or_gt_of_ne hk₀ with h | h
    · have a : |(k : ℝ)| = -k := abs_of_neg (by exact_mod_cast h)
      have f := first_exact (X := -x) (m₀ := -(k * c₀)) (s := |(k : ℝ)| * (C - c₀)) C₀ P₁
        (by rw [show -x - P = -(x - k * C) by rw [hP, a]; ring, abs_neg]; exact q') (by rw [hP, a]; ring) r₁ r₂
      rw [show -x - -((k : ℝ) * c₀) = -(x - k * c₀) by ring, abs_neg, abs_neg, abs_neg] at f
      exact f
    · have a : |(k : ℝ)| = k := abs_of_pos (by exact_mod_cast h)
      have e : P = k * C := by rw [hP, a]
      exact first_exact (m₀ := (k : ℝ) * c₀) (s := |(k : ℝ)| * (C - c₀)) C₀ P₁
        (by rw [e]; rw [e] at q'; exact q') (by rw [e, a]; ring) r₁ r₂
  exact hx.sub_of_le d₀ main.1 main.2

/-- **The reduced argument**: its high part is a double, and its low one is past the high one's last place only by the
part of π/128 that a double leaves out. -/
theorem quickRest_err (b : Build) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 20) :
    IsDouble (b.quickRest x).hi ∧ |(b.quickRest x).hi| ≤ 0.01229
      ∧ |(b.quickRest x).lo| ≤ 3.96e-17 * max 1 |x| + 2e-18
      ∧ |(b.quickRest x).val - (x - b.quickSteps x * (π / 128))| ≤ 1e-31 * max 1 |x| := by
  have h₁ := pi_gt_d6
  have h₂ := pi_lt_d6
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have near := quickSteps_near b hx'
  set k := b.quickSteps x with hk
  set C := π / 128 with hC
  have C₀ : 0 < C := by linarith
  have inv : |((invPi128 : ℚ) : ℝ) * C - 1| ≤ 2 * U := by
    have near := pi_div_two_near
    have hε : (2 : ℝ) ^ (-109 : ℤ) = 1 / 649037107316853453566312041152512 := by norm_num
    rw [hε] at near
    obtain ⟨n₁, n₂⟩ := abs_le.1 near
    rw [hU, abs_le, hC]
    norm_num [invPi128, piHalfHi, piHalfLo] at *
    constructor <;> linarith
  -- x against n steps
  have q : |x - k * C| ≤ 1 / 2 * C + 2 * U * |x| := by
    have e : x - k * C = (x * (invPi128 : ℚ) - k) * C - x * ((invPi128 : ℚ) * C - 1) := by ring
    have a₁ : |(x * (invPi128 : ℚ) - k) * C| ≤ 1 / 2 * C := by rw [abs_mul, abs_of_pos C₀]; gcongr
    have a₂ : |x * ((invPi128 : ℚ) * C - 1)| ≤ |x| * (2 * U) := by rw [abs_mul]; gcongr
    rw [e]; refine (abs_sub _ _).trans ?_; linarith
  have m₁ := le_max_left 1 |x|
  have m₂ := le_max_right 1 |x|
  have m₃ : max 1 |x| ≤ 2 ^ 20 := max_le (by norm_num) hx'
  set M := max 1 |x|
  have K : |(k : ℝ)| ≤ 41.27 * M := by
    have e : (k : ℝ) = x * (invPi128 : ℚ) - (x * (invPi128 : ℚ) - k) := by ring
    have a : |x * ((invPi128 : ℚ) : ℝ)| ≤ |x| * 40.75 := by
      rw [abs_mul]; gcongr; norm_num [invPi128]
    have := abs_sub (x * ((invPi128 : ℚ) : ℝ)) (x * (invPi128 : ℚ) - k)
    rw [← e] at this
    linarith
  have K' : |k| ≤ 2 ^ 26 := by
    have : |(k : ℝ)| ≤ 2 ^ 26 := by norm_num at m₃ ⊢; linarith
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have d₀ : IsDouble ((k : ℝ) * (piPart 0 : ℚ)) := by
    have := short_double (k := k) (m := 0x6487ed5) (e := -32)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x6487ed5)]; omega) (by norm_num)
    convert this using 2; norm_num [piPart]
  have d₁ : IsDouble ((k : ℝ) * (piPart 1 : ℚ)) := by
    have := short_double (k := k) (m := 0x110b46) (e := -56)
      (by rw [abs_of_pos (by norm_num : (0 : ℤ) < 0x110b46)]; omega) (by norm_num)
    convert this using 2; norm_num [piPart]
  obtain ⟨-, -, p₁, p₂, p₃, p₄, p₅, p₆, p₇, -⟩ := pi_parts
  rw [← hC] at p₁ p₂ p₇
  -- the parts' sum with the double one
  have parts : |C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (quickPart : ℚ))| ≤ 4e-34 := by
    have e : |((piPart 2 : ℚ) : ℝ) + (piPart 3 : ℚ) - (quickPart : ℚ)| ≤ 1e-34 := by
      rw [abs_le]; constructor <;> norm_num [piPart, quickPart]
    have := abs_add_le (C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (piPart 2 : ℚ) + (piPart 3 : ℚ)))
      (((piPart 2 : ℚ) : ℝ) + (piPart 3 : ℚ) - (quickPart : ℚ))
    rw [show C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (piPart 2 : ℚ) + (piPart 3 : ℚ))
      + (((piPart 2 : ℚ) : ℝ) + (piPart 3 : ℚ) - (quickPart : ℚ))
        = C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (quickPart : ℚ)) by ring] at this
    norm_num at p₇ e this ⊢; linarith
  -- the first difference is exact, and the second one's error too
  have first : IsDouble (x - k * (piPart 0 : ℚ))
      ∧ Leads (x - k * (piPart 0 : ℚ)) (-(k * (piPart 1 : ℚ))) := by
    by_cases hk₀ : k = 0
    · rw [hk₀]; simp only [Int.cast_zero, zero_mul, sub_zero, neg_zero]
      exact ⟨hx, .inl (by rw [abs_zero]; exact abs_nonneg _)⟩
    have N₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
    set P := |(k : ℝ)| * C with hP
    have P₁ : C ≤ P := by rw [hP]; nlinarith
    have P₀ : 0 < P := by linarith
    have kC : |(k : ℝ) * C| = P := by rw [abs_mul, abs_of_pos C₀]
    have X₁ := abs_sub_abs_le_abs_sub x (k * C)
    have X₂ := abs_sub_abs_le_abs_sub ((k : ℝ) * C) x
    rw [abs_sub_comm] at X₂
    rw [kC] at X₁ X₂
    have XP : |x| ≤ 1.51 * P := by rw [hU] at q; linarith
    have XP' : P / 4 ≤ |x| := by rw [hU] at q; linarith
    have s₀ : 0 < C - (piPart 0 : ℚ) := by
      have := (abs_le.1 parts).1; norm_num [piPart, quickPart] at this ⊢; linarith
    have s₁ : C / 4294967296 ≤ C - (piPart 0 : ℚ) := by
      have := (abs_le.1 parts).1; norm_num [piPart, quickPart] at this ⊢; linarith
    have s₂ : C - (piPart 0 : ℚ) ≤ C / 536870912 := by
      have := (abs_le.1 parts).2; norm_num [piPart, quickPart] at this ⊢; linarith
    have r₂ : |(k : ℝ)| * (C - (piPart 0 : ℚ)) ≤ P / 536870912 := by rw [hP, mul_div_assoc]; gcongr
    have e₀ := first_double hx C₀ q s₁ s₂ d₀
    refine ⟨e₀, ?_⟩
    -- its bits against the second product's
    set w := (k : ℝ) * (piPart 1 : ℚ) with hw
    have w₁ : |w| ≤ P / 1073741824 := by
      rw [hw, abs_mul, abs_of_nonneg (le_trans (by positivity) p₁), hP, mul_div_assoc]; gcongr
    have w₂ : P / 2147483648 ≤ |w| := by
      rw [hw, abs_mul, abs_of_nonneg (le_trans (by positivity) p₁), hP, mul_div_assoc]; gcongr
    have wp : 0 < |w| := lt_of_lt_of_le (by positivity) w₂
    obtain ⟨j, j₁, j₂, j₃⟩ := Build.spacing w (abs_pos.1 wp)
    have j₅ : (2 : ℝ) ^ (j + 1 + 52) ≤ 2 * |w| := by
      rcases j₃ with h | h
      · rw [show j + 1 + 52 = 1 + (52 + j) by ring, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
        have : (2 : ℝ) ^ (52 : ℤ) * 2 ^ j ≤ |w| := by exact_mod_cast h
        rw [zpow_one]; linarith
      · -- not among the subnormals
        have : (2 : ℝ) ^ (j + 1 + 52) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have t : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 2 ^ 60 := by norm_num
        refine (this.trans t).trans ?_
        have : (1 : ℝ) / 2 ^ 60 ≤ 2 * (3.14 / 128 / 2147483648) := by norm_num
        linarith
    have m₀ : P / 2 ≤ |k * ((piPart 0 : ℚ) : ℝ)| := by
      rw [show (k : ℝ) * (piPart 0 : ℚ) = k * C - k * (C - (piPart 0 : ℚ)) by ring]
      have a := abs_sub_abs_le_abs_sub ((k : ℝ) * C) (k * (C - (piPart 0 : ℚ)))
      rw [kC, abs_mul (k : ℝ) (C - _), abs_of_pos s₀] at a
      linarith
    have mx := hx.multiple_of (j₅.trans (by linarith))
    have mk := d₀.multiple_of (j₅.trans (by linarith))
    have mw : Mult j w := by
      rcases j₃ with h | h
      · exact d₁.multiple_of (by rw [zpow_add₀ (by norm_num), mul_comm]; exact_mod_cast h)
      · rw [h]; exact d₁.mult_least
    exact .inr (.inr (.inr ⟨j, j₁, Mult.sub mx mk, mw.neg, by rw [abs_neg]; exact j₂.le⟩))
  obtain ⟨e₀, le⟩ := first
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec e₀ d₁.neg le
  have shape : b.quickRest x = ⟨(b.fastTwoSum (x - k * (piPart 0 : ℚ)) (-(k * (piPart 1 : ℚ)))).hi,
      b.rnd (-(k : ℝ) * (quickPart : ℚ) + (b.fastTwoSum (x - k * (piPart 0 : ℚ)) (-(k * (piPart 1 : ℚ)))).lo)⟩ := by
    unfold Machine.quickRest
    dsimp only
    rw [← hk, show -(k : ℝ) * (piPart 0 : ℚ) + x = x - k * (piPart 0 : ℚ) by ring, b.rnd_eq e₀, b.rnd_eq d₁]
  rw [shape]
  set s := b.fastTwoSum (x - k * (piPart 0 : ℚ)) (-(k * (piPart 1 : ℚ)))
  -- the low part
  have g₁ : |-(k : ℝ) * (quickPart : ℚ)| ≤ 41.27 * M * 9.5676e-19 := by
    rw [abs_mul, abs_neg]; gcongr; norm_num [quickPart]
  have c₀ : |(k : ℝ) * (C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (quickPart : ℚ)))| ≤ 41.27 * M * 4e-34 := by
    rw [abs_mul]; gcongr
  have sum : s.val = (x - k * C) + k * (quickPart : ℚ)
      + k * (C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (quickPart : ℚ))) := by rw [s₂]; ring
  have q₂ : |x - k * C| ≤ 0.01228 := by
    refine q.trans ?_
    have : 2 * U * |x| ≤ 2 * U * 2 ^ 20 := by have := U_pos; gcongr
    rw [hU] at this ⊢; norm_num at this ⊢; linarith
  have v₁ : |s.val| ≤ 0.012281 := by
    rw [sum]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [neg_mul, abs_neg] at g₁
    norm_num at m₃ g₁ c₀ ⊢; linarith
  have h₃ := s₁.hi_le
  have h₄ := s₁.small
  rw [hU] at h₃ h₄
  have hi₁ : |s.hi| ≤ 0.012282 := by linarith
  have f := b.rnd_err (-(k : ℝ) * (quickPart : ℚ) + s.lo)
  have f' := abs_add_le (-(k : ℝ) * (quickPart : ℚ)) s.lo
  have f'' := abs_sub_abs_le_abs_sub (b.rnd (-(k : ℝ) * (quickPart : ℚ) + s.lo)) (-(k : ℝ) * (quickPart : ℚ) + s.lo)
  rw [hU] at f
  have ηs : η ≤ 1e-50 := by norm_num at hη' ⊢; linarith
  refine ⟨s₁.hi, by change |s.hi| ≤ _; linarith, ?_, ?_⟩
  · change |b.rnd (-(k : ℝ) * (quickPart : ℚ) + s.lo)| ≤ _
    linarith
  · have split : (⟨s.hi, b.rnd (-(k : ℝ) * (quickPart : ℚ) + s.lo)⟩ : DD ℝ).val - (x - k * C)
        = (b.rnd (-(k : ℝ) * (quickPart : ℚ) + s.lo) - (-(k : ℝ) * (quickPart : ℚ) + s.lo))
          + k * (C - ((piPart 0 : ℚ) + (piPart 1 : ℚ) + (quickPart : ℚ))) := by
      unfold DD.val at sum ⊢; linear_combination sum
    rw [split]
    refine (abs_add_le _ _).trans ?_
    linarith

/-! ## The polynomials -/

theorem quickTail_err (b : Build) {z z' : ℝ} (hz : |z| ≤ (rDD ^ 2 : ℚ)) (hz' : |z' - z| ≤ ((squareErr : ℚ) : ℝ) * (rDD ^ 2 : ℚ)) :
    |polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 3 1| ≤ 0.50001
      ∧ |b.horner b.cosCoef z' 3 1 - polyFrom (fun k => ((cosA k : ℚ) : ℝ)) z 3 1| ≤ 0.50003 * U := by
  have hR : (0 : ℚ) ≤ rDD ^ 2 := by unfold rDD; norm_num
  have hD : (0 : ℚ) ≤ squareErr := by unfold squareErr u; norm_num
  have h := horner_err b (c := b.cosCoef) (a := cosA) (e := fun k => coefErr (2 * k).factorial) hR hD
    (fun k => coefErr_nonneg _) hz hz' 3 1 fun i hi => cosCoef_err b (by omega)
  have v : (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) squareErr 3 1).1 ≤ 50001 / 100000
      ∧ (hornerBound cosA (fun k => coefErr (2 * k).factorial) (rDD ^ 2) squareErr 3 1).2 ≤ 50003 / 100000 * u := by
    decide +kernel
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1; have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  exact ⟨h.1.trans (w₁.trans (by norm_num)), h.2.trans (w₂.trans (by norm_num))⟩

theorem quickSin_err (b : Build) {r : DD ℝ} (hr : |r.hi| ≤ 0.01229) (hl : |r.lo| ≤ 1e-10) :
    |b.quickSin r - (sin r.val - r.hi)| ≤ 1.72e-6 * U + 7.553e-5 * |r.lo| ∧ |b.quickSin r| ≤ 3.1e-7 := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  obtain ⟨z₁, z₂, z₃⟩ := square_dd b hr
  obtain ⟨⟨g₁, g₂⟩, -⟩ := sinTail_err b z₁ z₂
  unfold Machine.quickSin
  dsimp only
  set p := r.hi with hp
  set l := r.lo with hl'
  set z := b.rnd (p * p)
  set g := b.horner b.sinCoef z 3 1
  set G := polyFrom (fun k => ((sinA k : ℚ) : ℝ)) (p * p) 3 1 with hG
  have c₁ := b.rnd_err (p * z)
  set c := b.rnd (p * z)
  have e : ((squareErr : ℚ) : ℝ) = 10001 / 10000 * U := by rw [squareErr, Rat.cast_mul, u_cast]; norm_num
  rw [z₃] at z₁ z₂
  rw [e] at z₂
  have P := abs_nonneg p
  have L := abs_nonneg l
  have z₄ : |z| ≤ 0.0001510442 := by
    have := abs_sub_abs_le_abs_sub z (p * p); rw [hU] at z₂; linarith
  have g₃ : |g| ≤ 0.166671 := by
    have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
  have pz := abs_mul_le hr z₄
  have c₂ : |c - p * z| ≤ 1.8566e-6 * U := by rw [hU] at *; linarith
  have q : |c * g - p * (p * p) * G| ≤ 1.2412e-6 * U ∧ |c * g| ≤ 3.0942e-7 := by
    have m₁ := abs_mul_le c₂ g₃
    have m₂ := abs_mul_le (abs_mul_le hr z₂) g₃
    have m₃ := abs_mul_le (abs_mul_le hr z₁) g₂
    have m₄ := abs_mul_le pz g₃
    have s₁ : |c * g - p * (p * p) * G| ≤ |(c - p * z) * g| + |p * (z - p * p) * g| + |p * (p * p) * (g - G)| := by
      calc _ = |(c - p * z) * g + p * (z - p * p) * g + p * (p * p) * (g - G)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have s₂ : |c * g| ≤ |(c - p * z) * g| + |p * z * g| := by
      calc _ = |(c - p * z) * g + p * z * g| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [hU] at *
    constructor <;> linarith
  have S : p * (p * p) * G = sinSum 4 p - p := by
    rw [← sinSum_polyFrom 4 p, polyFrom, hG, sinA]; push_cast; ring
  have t₁ := sin_sub_sinSum 3 p
  have t₂ : |p| ^ (2 * 3 + 3) / ((2 * 3 + 3).factorial : ℝ) ≤ 1.6e-7 * U := by
    calc _ ≤ (0.01229 : ℝ) ^ (2 * 3 + 3) / ((2 * 3 + 3).factorial : ℝ) := by gcongr
      _ ≤ _ := by rw [hU]; norm_num [Nat.factorial]
  have a := sin_add_small (p := p) (l := l)
  have a' : |l| * (p ^ 2 / 2 + |p| * |l| + l ^ 2) ≤ |l| * 7.5523e-5 := by
    have h₁ : p ^ 2 ≤ 0.0001510441 := by rw [sq]; exact (le_abs_self _).trans z₁
    have h₂ := mul_le_mul hr hl L (by norm_num)
    have h₃ : l ^ 2 ≤ (1e-10) ^ 2 := by rw [← sq_abs]; gcongr
    gcongr; norm_num at *; linarith
  rw [show p + l = r.val from rfl] at a
  have f := b.rnd_err (c * g + l)
  have f' := abs_add_le (c * g) l
  obtain ⟨q₁, q₂⟩ := q
  constructor
  · have split : b.rnd (c * g + l) - (sin r.val - p) = (b.rnd (c * g + l) - (c * g + l)) + (c * g - p * (p * p) * G)
        - (sin p - sinSum 4 p) - (sin r.val - (sin p + l)) := by rw [S]; ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [hU] at *; linarith
  · have f'' := abs_sub_abs_le_abs_sub (b.rnd (c * g + l)) (c * g + l)
    rw [hU] at *; linarith

theorem quickCos_err (b : Build) {r : DD ℝ} (hr : |r.hi| ≤ 0.01229) (hl : |r.lo| ≤ 1e-10) :
    |b.quickCos r - (cos r.val - 1)| ≤ 3.82e-20 + 3.2e-7 * |r.lo| ∧ |b.quickCos r| ≤ 7.553e-5 := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  obtain ⟨z₁, z₂, z₃⟩ := square_dd b hr
  obtain ⟨g₁, g₂⟩ := quickTail_err b z₁ z₂
  unfold Machine.quickCos
  dsimp only
  set p := r.hi with hp
  set l := r.lo with hl'
  set z := b.rnd (p * p)
  set g := b.horner b.cosCoef z 3 1
  set G := polyFrom (fun k => ((cosA k : ℚ) : ℝ)) (p * p) 3 1 with hG
  have e : ((squareErr : ℚ) : ℝ) = 10001 / 10000 * U := by rw [squareErr, Rat.cast_mul, u_cast]; norm_num
  rw [z₃] at z₁ z₂
  rw [e] at z₂
  have L := abs_nonneg l
  have g₃ : |g| ≤ 0.500011 := by
    have := abs_sub_abs_le_abs_sub g G; rw [hU] at g₂; linarith
  -- the product against p²·G
  have S : p * p * G = cosSum 4 p - 1 := by
    rw [← cosSum_polyFrom 4 p, polyFrom, hG, cosA]; norm_num [Nat.factorial]; ring
  have q₁ : |z * g - p * p * G| ≤ 1.5108e-4 * U := by
    have m₁ := abs_mul_le z₂ g₃
    have m₂ := abs_mul_le z₁ g₂
    calc _ = |(z - p * p) * g + p * p * (g - G)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at *; linarith
  have q₂ : |p * p * G| ≤ 7.5524e-5 := (abs_mul_le z₁ g₁).trans (by norm_num)
  have q₃ := abs_sub_abs_le_abs_sub (z * g) (p * p * G)
  have t₁ := cos_sub_cosSum 3 p
  have t₂ : |p| ^ (2 * 3 + 2) / ((2 * 3 + 2).factorial : ℝ) ≤ 1.291e-20 := by
    calc _ ≤ (0.01229 : ℝ) ^ (2 * 3 + 2) / ((2 * 3 + 2).factorial : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have a := cos_add_small (p := p) (l := l)
  have a' : l ^ 2 / 2 + |p| * |l| ^ 3 + |p| ^ 3 / 6 * |l| ≤ 3.1e-7 * |l| := by
    have h₃ : l ^ 2 ≤ 1e-10 * |l| := by rw [← sq_abs, sq]; gcongr
    have h₄ : |p| * |l| ^ 3 ≤ 0.01229 * ((1e-10) ^ 2 * |l|) := by rw [pow_succ |l|]; gcongr
    have h₅ : |p| ^ 3 / 6 * |l| ≤ 0.01229 ^ 3 / 6 * |l| := by gcongr
    norm_num at h₃ h₄ h₅ ⊢; linarith
  rw [show p + l = r.val from rfl] at a
  have pl : |p * l| ≤ 0.01229 * |l| := by rw [abs_mul]; gcongr
  have m₁ := b.rnd_err (p * l)
  set m := b.rnd (p * l)
  have m₂ := abs_sub_abs_le_abs_sub m (p * l)
  have f := b.rnd_err (z * g + -m)
  have f' := abs_add_le (z * g) (-m)
  rw [abs_neg] at f'
  constructor
  · have split : b.rnd (z * g + -m) - (cos r.val - 1) = (b.rnd (z * g + -m) - (z * g + -m)) + (z * g - p * p * G)
        - (m - p * l) - (cos p - cosSum 4 p) - (cos r.val - (cos p - p * l)) := by rw [S]; ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
    have t := t₁.trans t₂
    rw [show 3 + 1 = 4 from rfl] at t
    rw [hU] at *; linarith
  · have f'' := abs_sub_abs_le_abs_sub (b.rnd (z * g + -m)) (z * g + -m)
    rw [hU] at *; linarith

/-! ## The kernel -/

theorem quickRotate_all (b : Build) {x y : DD ℝ} {A B rh ts cm : ℝ} (hx : x.Near A (1.0001 / 2 ^ 105))
    (hy : y.Near B (1.0001 / 2 ^ 105)) (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hz : x = ⟨0, 0⟩ ∨ 0.0245 ≤ |A|) (d₁ : IsDouble rh)
    (h₁ : |rh| ≤ 0.01229) (h₂ : |ts| ≤ 3.1e-7) (h₃ : |cm| ≤ 7.553e-5) :
    IsDouble (b.quickRotate x y rh ts cm).hi ∧ IsDouble (b.quickRotate x y rh ts cm).lo
      ∧ |(b.quickRotate x y rh ts cm).lo| ≤ 7.6e-5
      ∧ |(b.quickRotate x y rh ts cm).val - (A * (1 + cm) + B * (rh + ts))| ≤ 1.53e-4 * U
      ∧ |(b.quickRotateParts x y rh ts cm).r| ≤ 3.101e-7 ∧ |x.hi| ≤ 1.00001 := by
  have hU := U_val
  have hη := η_pos
  have hη' := Build.η_le_U
  have x₁ : |x.hi| ≤ 1.00001 := (hx.hi_le hA).trans (by norm_num)
  have y₁ : |y.hi| ≤ 1.00001 := (hy.hi_le hB).trans (by norm_num)
  have x₂ : |x.lo| ≤ 1.00001 * U := by have := hx.ok.small; rw [hU] at *; linarith
  have y₂ : |y.lo| ≤ 1.00001 * U := by have := hy.ok.small; rw [hU] at *; linarith
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hy.ok.hi d₁
  have yr := abs_mul_le y₁ h₁
  unfold Machine.quickRotate Machine.quickRotateParts
  dsimp only
  set p := b.twoProd y.hi rh with hp
  have p₆ := abs_sub_abs_le_abs_sub p.hi (y.hi * rh)
  have p₇ : |p.hi| ≤ 0.0123 := by rw [hU] at *; linarith
  have l₁ : Leads x.hi p.hi := by
    rcases hz with e | h
    · exact .inr (.inl (by rw [e]))
    · have := hx.le_hi h
      exact .inl (by norm_num at *; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := b.fastTwoSum_spec hx.ok.hi p₁ l₁
  set s := b.fastTwoSum x.hi p.hi
  have s₅ := abs_add_le x.hi p.hi
  have s₇ := s₁.small
  have s₈ := s₁.hi_le
  rw [s₂] at s₈
  have b₀ : |p.lo| ≤ 0.0123 * U := by rw [hU] at *; linarith
  obtain ⟨c₁, e₁⟩ := step_err b x₂ b₀
  set a₁ := b.rnd (x.lo + p.lo)
  have e₁ : |a₁| ≤ 1.013 * U := e₁.trans (by rw [hU] at *; linarith)
  obtain ⟨c₂, e₂⟩ := step_err b (abs_mul_le y₂ h₁) e₁
  set a₂ := b.rnd (y.lo * rh + a₁)
  have e₂ : |a₂| ≤ 1.026 * U := e₂.trans (by rw [hU] at *; linarith)
  have b₆ : |s.lo| ≤ 1.0125 * U := by rw [hU] at *; linarith
  obtain ⟨c₃, e₃⟩ := step_err b b₆ e₂
  set a₃ := b.rnd (s.lo + a₂)
  have e₃ : |a₃| ≤ 2.04 * U := e₃.trans (by rw [hU] at *; linarith)
  obtain ⟨c₄, e₄⟩ := step_err b (abs_mul_le y₁ h₂) e₃
  set a₄ := b.rnd (y.hi * ts + a₃)
  have e₄ : |a₄| ≤ 3.101e-7 := e₄.trans (by rw [hU] at *; linarith)
  obtain ⟨c₅, e₅⟩ := step_err b (abs_mul_le x₁ h₃) e₄
  refine ⟨s₁.hi, b.rnd_double _, e₅.trans (by rw [hU] at *; linarith), ?_, e₄, x₁⟩
  have m₁ := abs_mul_le x₂ h₃
  have m₂ := abs_mul_le y₂ h₂
  have m₃ : |(x.val - A) * (1 + cm)| ≤ 1.0001 / 2 ^ 105 * 1.0001 := by
    refine abs_mul_le hx.err ((abs_add_le _ _).trans ?_)
    rw [abs_one]; linarith
  have m₄ : |(y.val - B) * (rh + ts)| ≤ 1.0001 / 2 ^ 105 * 0.0123 := by
    refine abs_mul_le hy.err ((abs_add_le _ _).trans ?_); linarith
  have split : (⟨s.hi, b.rnd (x.hi * cm + a₄)⟩ : DD ℝ).val - (A * (1 + cm) + B * (rh + ts))
      = (b.rnd (x.hi * cm + a₄) - (x.hi * cm + a₄)) + (a₄ - (y.hi * ts + a₃)) + (a₃ - (s.lo + a₂))
        + (a₂ - (y.lo * rh + a₁)) + (a₁ - (x.lo + p.lo)) + (p.val - y.hi * rh) + (x.val - A) * (1 + cm)
        + (y.val - B) * (rh + ts) - x.lo * cm - y.lo * ts := by
    unfold DD.val at *; linear_combination s₂
  rw [split]
  have tri : ∀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d₁ : ℝ, |c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ - c₉ - d₁|
      ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇| + |c₈| + |c₉| + |d₁| := fun c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d₁ => by
    rw [abs_le]
    constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅, le_abs_self c₆,
      le_abs_self c₇, le_abs_self c₈, le_abs_self c₉, le_abs_self d₁, neg_le_abs c₁, neg_le_abs c₂, neg_le_abs c₃,
      neg_le_abs c₄, neg_le_abs c₅, neg_le_abs c₆, neg_le_abs c₇, neg_le_abs c₈, neg_le_abs c₉, neg_le_abs d₁]
  refine (tri _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [hU] at *
  linarith only [c₁, c₂, c₃, c₄, c₅, p₃, m₁, m₂, m₃, m₄, hη, hη']

/-- **The quick kernel**, in every build: two doubles, the second one small, and their sum's error. -/
theorem quickTrig_err (b : Build) (cosine : Bool) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 20) :
    IsDouble (b.quickTrig cosine x).hi ∧ IsDouble (b.quickTrig cosine x).lo ∧ |(b.quickTrig cosine x).lo| ≤ 7.6e-5
      ∧ |(b.quickTrig cosine x).val - sin (x + (if cosine then 1 else 0) * (π / 2))| ≤ 6e-20 + 3.1e-21 * max 1 |x| := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := quickRest_err b hx hx'
  have m : max 1 |x| ≤ 2 ^ 20 := max_le (by norm_num) hx'
  have m₁ := le_max_left 1 |x|
  have r₅ : |(b.quickRest x).lo| ≤ 1e-10 := by
    have : max 1 |x| ≤ 1048576 := m.trans (by norm_num)
    linarith
  obtain ⟨t₁, t₂, t₃⟩ := trigTable_near b cosine (b.quickSteps x)
  set a := b.quickSteps x * (π / 128) + (if cosine then 1 else 0) * (π / 2) with ha
  obtain ⟨p₁, p₂⟩ := quickSin_err b r₂ r₅
  obtain ⟨q₁, q₂⟩ := quickCos_err b r₂ r₅
  obtain ⟨o₁, o₂, o₃, o₄, -⟩ := quickRotate_all b t₁ t₂ (abs_sin_le_one _) (abs_cos_le_one _) (t₃.imp (·.1) id) r₁ r₂ p₂ q₂
  refine ⟨o₁, o₂, o₃, ?_⟩
  have e : x + (if cosine then 1 else 0) * (π / 2) = a + (x - b.quickSteps x * (π / 128)) := by rw [ha]; ring
  rw [e]
  have main : |(b.quickTrig cosine x).val - sin (a + (b.quickRest x).val)| ≤ 5.99e-20 + 3.05e-21 * max 1 |x| := by
    change |(b.quickTrig cosine x).val - _| ≤ _ at o₄
    set v := (b.quickTrig cosine x).val
    set r := b.quickRest x
    have m₁ := abs_mul_le (abs_sin_le_one a) q₁
    have m₂ := abs_mul_le (abs_cos_le_one a) p₁
    have split : v - sin (a + r.val) = (v - (sin a * (1 + b.quickCos r) + cos a * (r.hi + b.quickSin r)))
        + sin a * (b.quickCos r - (cos r.val - 1)) + cos a * (b.quickSin r - (sin r.val - r.hi)) := by
      rw [sin_add]; ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [U_val] at *; linarith
  refine (trig_shift main r₄).trans ?_
  linarith

/-- **In parts**: what `dd_decide_parts` asks of the kernel, the roundings at the size of its rest included. -/
theorem quickTrigParts_err (b : Build) (cosine : Bool) {x : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 2 ^ 20) :
    let v := b.quickTrigParts cosine x
    IsDouble v.p ∧ IsDouble v.a ∧ IsDouble v.r ∧ |v.e| ≤ 2
      ∧ |v.p + (v.a * v.e + v.r) - sin (x + (if cosine then 1 else 0) * (π / 2))| + U * (|v.r| + |v.a * v.e + v.r|)
        ≤ 7.7e-20 + 3.1e-21 * max 1 |x| := by
  intro v
  obtain ⟨k₁, -, -, k₄⟩ := quickTrig_err b cosine hx hx'
  obtain ⟨r₁, r₂, r₃, r₄⟩ := quickRest_err b hx hx'
  have m : max 1 |x| ≤ 2 ^ 20 := max_le (by norm_num) hx'
  have r₅ : |(b.quickRest x).lo| ≤ 1e-10 := by
    have : max 1 |x| ≤ 1048576 := m.trans (by norm_num)
    linarith
  obtain ⟨t₁, t₂, t₃⟩ := trigTable_near b cosine (b.quickSteps x)
  obtain ⟨-, p₂⟩ := quickSin_err b r₂ r₅
  obtain ⟨-, q₂⟩ := quickCos_err b r₂ r₅
  obtain ⟨-, -, -, -, o₅, o₆⟩ := quickRotate_all b t₁ t₂ (abs_sin_le_one _) (abs_cos_le_one _) (t₃.imp (·.1) id) r₁ r₂ p₂ q₂
  change |v.r| ≤ _ at o₅
  change |v.a| ≤ _ at o₆
  change |v.e| ≤ _ at q₂
  have pair : (b.quickTrig cosine x).val = v.p + b.rnd (v.a * v.e + v.r) := rfl
  rw [pair] at k₄
  have ae := abs_mul_le o₆ q₂
  have w := abs_add_le (v.a * v.e) v.r
  have l := b.rnd_err (v.a * v.e + v.r)
  have hη' := Build.η_le_U
  refine ⟨k₁, t₁.ok.hi, b.rnd_double _, by linarith, ?_⟩
  set y := sin (x + (if cosine then 1 else 0) * (π / 2))
  have e : v.p + (v.a * v.e + v.r) - y = (v.p + b.rnd (v.a * v.e + v.r) - y) - (b.rnd (v.a * v.e + v.r) - (v.a * v.e + v.r)) := by ring
  rw [e]
  have := abs_sub (v.p + b.rnd (v.a * v.e + v.r) - y) (b.rnd (v.a * v.e + v.r) - (v.a * v.e + v.r))
  rw [U_val] at *; linarith

end Libq
