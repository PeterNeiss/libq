module

public import Libq.LogKernel
public import Libq.DDSteps
public import Libq.Trig

/-!
# log as a pair of doubles

`log_k::value_hl` (include/q/math/detail/fp.hpp), which pow and cbrt multiply: ln x as `hi + lo`, within about an eighth of
2^-53 of itself. The remainders of the quotient are exact, and only the series' tail and the low parts round.
-/

@[expose] public section

namespace Libq
open Real Finset

/-! ## The code -/

/-- `log_tail_c`: 1/(2k + 3). -/
def tailA (k : ℕ) : ℚ := 1 / ((2 * k + 3 : ℕ) : ℚ)

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

def tailCoef (k : ℕ) : α := b.rnd (1 / ((2 * k + 3 : ℕ) : α))

/-- `f` and `t` with ln m = 2f + t: the quotient of m − 1 and m + 1, its remainder, and the series' tail of ten terms. -/
def logSplit (m : α) : α × α :=
  let a := b.rnd (m - 1)
  let d := b.rnd (m + 1)
  let dl := b.rnd (m - b.rnd (d - 1))
  let f := b.rnd (a / d)
  let fl := b.rnd (b.rnd (-f * dl + b.rnd (-f * d + a)) / d)
  let z := b.rnd (f * f)
  (f, b.rnd (b.rnd (2 * f * z) * b.horner b.tailCoef z 10 0 + 2 * fl))

/-- `value_hl`. -/
def logHL (x : α) : DD α :=
  let s := b.logSplit (logMant x)
  let e : α := logExp x
  let h := b.twoSum (b.rnd (e * (ln2Hi : α))) (2 * s.1)
  b.fastTwoSum h.hi (b.rnd (b.rnd (h.lo + b.prod 51 e (ln2Lo : α)) + s.2))
end Machine

/-! ## Its bound -/

/-- `horner_error` of the tail: its size and its error. -/
def tailBound : ℚ × ℚ := hornerBound tailA (fun k => coefErr (2 * k + 3)) zLog (10001 / 10000 * u) 10 0
/-- `t`'s size over |2f|, and the error of `2f + t`. -/
def splitMag : ℚ := zLog * tailBound.1 + 2 * u
def splitRel : ℚ :=
  2 * u * zLog / (1 - zLog) + 4 * u ^ 2 / (1 - zLog) + zLog ^ 11 / (23 * (1 - zLog))
    + zLog * (tailBound.2 + 2 * u * tailBound.1) + u * splitMag
/-- `HlRel`, before `up`. -/
def hlRel : ℚ :=
  max splitRel ((3432 / 10000 * splitRel + 2 * u * (35 / 100 * u + 3432 / 10000 * splitMag)
    + (2 * u * (7 / 10 * u + ln2Lo) + u * ln2Lo + 1 / 2 ^ 86)) * (10000 / 3466))

theorem tailBound_facts : 339 / 1000 ≤ tailBound.1 ∧ tailBound.1 ≤ 3394 / 10000 ∧ 0 ≤ tailBound.2 ∧ tailBound.2 ≤ 1 / 10 ^ 16 := by
  decide +kernel

/-! ## The exact steps -/

/-- The remainder of a rounded quotient is a double. -/
theorem div_rest (b : Build) {a d : ℝ} (ha : ∃ n : ℤ, a = n * 2 ^ (-53 : ℤ)) (hd : IsDouble d) (d₁ : 1 ≤ d) (d₂ : d ≤ 2.5)
    (q₁ : |a / d| ≤ 1 / 2) : b.rnd (-b.rnd (a / d) * d + a) = a - b.rnd (a / d) * d := by
  have e : -b.rnd (a / d) * d + a = a - b.rnd (a / d) * d := by ring
  rw [e]
  refine b.rnd_eq ?_
  have d₀ : 0 < d := by linarith
  by_cases a₀ : a = 0
  · rw [a₀, zero_div, b.rnd_eq isDouble_zero, zero_mul, sub_zero]; exact isDouble_zero
  have q₀ : a / d ≠ 0 := div_ne_zero a₀ d₀.ne'
  obtain ⟨n, hn⟩ := ha
  have a₁ : (2 : ℝ) ^ (-53 : ℤ) ≤ |a| := by
    have : n ≠ 0 := fun h => a₀ (by rw [hn, h]; simp)
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs this
    rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-53 : ℤ))]
    exact le_mul_of_one_le_left (by positivity) this
  set q := a / d with hq
  have qd : q * d = a := by rw [hq]; field_simp
  have q₂ : (2 : ℝ) ^ (-55 : ℤ) ≤ |q| := by
    have : |q| * d = |a| := by rw [← qd, abs_mul, abs_of_pos d₀]
    have e : (2 : ℝ) ^ (-53 : ℤ) = 2 ^ (-55 : ℤ) * 4 := by norm_num
    rw [e] at a₁
    have : |q| * d ≤ |q| * 4 := by gcongr; linarith
    linarith
  obtain ⟨k, hk, k₁, k₂⟩ := Build.spacing q q₀
  -- the exponent of the quotient
  have up : ∀ {i j : ℤ}, (2 : ℝ) ^ i < 2 ^ j → i < j := fun h => (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h
  have kl : -108 < k := by
    have : (2 : ℝ) ^ (-55 : ℤ) < 2 ^ (53 + k) := by
      rw [zpow_add₀ (by norm_num)]; exact lt_of_le_of_lt q₂ (by exact_mod_cast k₁)
    have := up this; omega
  have k₂ : (2 : ℝ) ^ (k + 52) ≤ |q| := by
    rcases k₂ with h | h
    · rw [zpow_add₀ (by norm_num), mul_comm]; exact_mod_cast h
    · omega
  have ku : k < -52 := by
    have : (2 : ℝ) ^ (k + 52) < 2 ^ (0 : ℤ) := lt_of_le_of_lt (k₂.trans q₁) (by norm_num)
    have := up this; omega
  -- the rounded quotient is a multiple of 2^k, within half of it
  have fk : Mult k (b.rnd q) := by
    refine (b.rnd_double q).multiple_of ?_
    have dk : IsDouble ((2 : ℝ) ^ (k + 52)) := isDouble_zpow (by omega)
    rcases le_total 0 q with h | h
    · rw [abs_of_nonneg h] at k₂
      have := b.rnd_mono k₂; rw [b.rnd_eq dk] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at k₂
      have := b.rnd_mono k₂; rw [b.rnd_eq dk, b.rnd_neg] at this
      exact this.trans (neg_le_abs _)
  obtain ⟨c₁, c₂⟩ := Build.round_spacing hk k₁
  have near := (b.rnd_nearest q _ c₁).trans c₂
  have dm : Mult (-52) d := hd.multiple_of (by rw [abs_of_pos d₀]; norm_num; exact d₁)
  have m₁ : Mult (k + -52) (b.rnd q * d) := fk.mul dm
  have m₂ : Mult (k + -52) a := Mult.mono (e := -53) ⟨n, hn⟩ (by omega)
  refine (m₂.sub m₁).double (by omega) ?_
  have : a - b.rnd q * d = -((b.rnd q - q) * d) := by rw [← qd]; ring
  rw [this, abs_neg, abs_mul, abs_of_pos d₀]
  have e : (2 : ℝ) ^ 53 * 2 ^ (k + -52) = 2 ^ k * 2 := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have p : (0 : ℝ) < 2 ^ k := by positivity
  calc |b.rnd q - q| * d ≤ 2 ^ k / 2 * 2.5 := by gcongr
    _ ≤ _ := by rw [e]; linarith

/-- What m + 1 loses in its rounding, as the code has it. -/
theorem add_one_rest (b : Build) {m : ℝ} (hm : IsDouble m) (d₁ : 1.7 ≤ b.rnd (m + 1)) (d₂ : b.rnd (m + 1) ≤ 2.5) :
    b.rnd (m - b.rnd (b.rnd (m + 1) - 1)) = m + 1 - b.rnd (m + 1) := by
  have dm : Mult (-52) (b.rnd (m + 1)) :=
    (b.rnd_double _).multiple_of (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  have om : Mult (-52) (1 : ℝ) := ⟨2 ^ 52, by norm_num⟩
  have e : b.rnd (b.rnd (m + 1) - 1) = b.rnd (m + 1) - 1 := by
    refine b.rnd_eq ((dm.sub om).double (by norm_num) ?_)
    rw [abs_of_pos (by linarith)]; norm_num; linarith
  rw [e, show m - (b.rnd (m + 1) - 1) = m + 1 - b.rnd (m + 1) by ring]
  exact b.rnd_eq (b.sum_err_double hm (by simpa using isDouble_int (n := 1) (by norm_num)))

/-! ## The quotient and the tail -/

theorem tailCoef_err (b : Build) {k : ℕ} (hk : k < 10) :
    |b.tailCoef k - (tailA k : ℚ)| ≤ (coefErr (2 * k + 3) : ℚ) * |((tailA k : ℚ) : ℝ)| := by
  have h := coef_err b 0 (den := 2 * k + 3) (by omega) (by omega)
  unfold tailA Machine.tailCoef; push_cast at h ⊢; simpa using h

/-- The series of atanh past its first term, in f². -/
theorem atanhSum_tail (f : ℝ) (n : ℕ) :
    2 * atanhSum (n + 1) f = 2 * f + 2 * f * f ^ 2 * polyFrom (fun k => ((tailA k : ℚ) : ℝ)) (f * f) n 0 := by
  rw [polyFrom_eq, atanhSum, sum_range_succ', mul_add, mul_sum, mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun k _ => ?_
    rw [zero_add, tailA]; push_cast
    rw [← sq, ← pow_mul, show 2 * (k + 1) + 1 = 1 + 2 + 2 * k by ring, pow_add, pow_add]
    have : (2 * ((k : ℝ) + 1) + 1) = 2 * k + 3 := by ring
    rw [this]; ring

/-- The terms that the tail leaves out. -/
theorem atanhSum_rest {f : ℝ} (hf : |f| ≤ 0.1716) :
    |2 * atanhSum 11 f - log ((1 + f) / (1 - f))|
      ≤ (0.02944656 ^ 11 / 23 + 0.02944656 ^ 12 / 25 + 1.2072 * 0.02944656 ^ 13) * (2 * |f|) := by
  have h := log_sub_atanhSum 13 (x := f) (by linarith)
  set φ := |f| with hφ
  have φ₀ : 0 ≤ φ := abs_nonneg f
  have φ₂ : φ ^ 2 ≤ 0.02944656 := by
    calc φ ^ 2 ≤ 0.1716 ^ 2 := by gcongr
      _ = _ := by norm_num
  have e : atanhSum 13 f = atanhSum 11 f + f ^ 23 / 23 + f ^ 25 / 25 := by
    rw [atanhSum, atanhSum, sum_range_succ, sum_range_succ]; norm_num
  have i₁ : φ ^ 23 ≤ 0.02944656 ^ 11 * φ := by
    calc φ ^ 23 = (φ ^ 2) ^ 11 * φ := by ring
      _ ≤ _ := by gcongr
  have i₂ : φ ^ 25 ≤ 0.02944656 ^ 12 * φ := by
    calc φ ^ 25 = (φ ^ 2) ^ 12 * φ := by ring
      _ ≤ _ := by gcongr
  have i₃ : φ ^ 27 ≤ 0.02944656 ^ 13 * φ := by
    calc φ ^ 27 = (φ ^ 2) ^ 13 * φ := by ring
      _ ≤ _ := by gcongr
  have i₄ : 2 * φ ^ (2 * 13 + 1) / (1 - φ) ≤ 1.2072 * (2 * φ ^ 27) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ φ ^ 27 := by positivity
    calc 2 * φ ^ 27 ≤ 1.2072 * (2 * φ ^ 27) * (1 - 0.1716) := by linarith
      _ ≤ _ := by gcongr
  have e' : 2 * atanhSum 11 f - log ((1 + f) / (1 - f))
      = -(log ((1 + f) / (1 - f)) - 2 * atanhSum 13 f) - 2 / 23 * f ^ 23 - 2 / 25 * f ^ 25 := by rw [e]; ring
  have a₁ : |2 / 23 * f ^ 23| = 2 / 23 * φ ^ 23 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 23)]
  have a₂ : |2 / 25 * f ^ 25| = 2 / 25 * φ ^ 25 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 25)]
  rw [e']
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_neg, a₁, a₂]
  have h := h.trans i₄
  generalize (0.02944656 : ℝ) ^ 11 = A₁ at *
  generalize (0.02944656 : ℝ) ^ 12 = A₂ at *
  generalize (0.02944656 : ℝ) ^ 13 = A₃ at *
  linarith only [h, i₁, i₂, i₃]

/-- The logarithm's move from the rounded quotient `f` to `g`, past its first order. -/
theorem log_move {f g : ℝ} (hf : |f| ≤ 0.1716) (hg : |g| ≤ 0.171574) (s : |g - f| ≤ 1 / 10 ^ 15) :
    |log ((1 + f) / (1 - f)) - log ((1 + g) / (1 - g)) + 2 * (g - f)| ≤ 0.0607 * |g - f| := by
  have fa := abs_le.1 hf
  have ga := abs_le.1 hg
  have sa := abs_le.1 s
  have s₀ := abs_nonneg (g - f)
  norm_num at s sa
  set δ := 2 * (f - g) / ((1 - f) * (1 + g)) with hδ
  have fg : |f * g| ≤ 0.0294421 := by
    rw [abs_mul]
    calc |f| * |g| ≤ 0.1716 * 0.171574 := by gcongr
      _ ≤ _ := by norm_num
  have fa' := abs_le.1 fg
  have e₁ : (1 - f) * (1 + g) = 1 + (g - f) - f * g := by ring
  have den : 0.97055 ≤ (1 - f) * (1 + g) := by rw [e₁]; linarith
  have den₁ : 0 < (1 - f) * (1 + g) := by linarith
  have δ₁ : |δ| ≤ 2.061 * |g - f| := by
    rw [hδ, abs_div, abs_mul, abs_two, abs_of_pos den₁, div_le_iff₀ den₁, abs_sub_comm f g]
    calc 2 * |g - f| ≤ 2.061 * |g - f| * 0.97055 := by linarith
      _ ≤ _ := by gcongr
  have e : log ((1 + f) / (1 - f)) - log ((1 + g) / (1 - g)) = log (1 + δ) := by
    rw [← log_div (by have : 0 < (1 + f) / (1 - f) := div_pos (by linarith) (by linarith)
                      exact this.ne')
      (by have : 0 < (1 + g) / (1 - g) := div_pos (by linarith) (by linarith)
          exact this.ne')]
    congr 1
    have : 1 - f ≠ 0 := by linarith
    have : 1 - g ≠ 0 := by linarith
    have : 1 + g ≠ 0 := by linarith
    rw [hδ]; field_simp; ring
  have q : |δ + 2 * (g - f)| ≤ 0.06069 * |g - f| := by
    have : δ + 2 * (g - f) = 2 * (g - f) * ((g - f) - f * g) / ((1 - f) * (1 + g)) := by
      rw [hδ, eq_div_iff den₁.ne', add_mul, div_mul_cancel₀ _ den₁.ne', e₁]; ring
    rw [this, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos den₁, div_le_iff₀ den₁]
    have t : |g - f - f * g| ≤ 0.02945 := (abs_sub _ _).trans (by linarith)
    calc 2 * |g - f| * |g - f - f * g| ≤ 2 * |g - f| * 0.02945 := by gcongr
      _ ≤ 0.06069 * |g - f| * 0.97055 := by linarith
      _ ≤ _ := by gcongr
  have r : |log (1 + δ) - δ| ≤ 1 / 10 ^ 10 * |g - f| := by
    have δ₂ : |δ| ≤ 3 / 10 ^ 15 := by norm_num; linarith
    have da := abs_le.1 δ₂
    norm_num at da
    have u := log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)
    have l := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + δ)
    have e : 1 - (1 + δ)⁻¹ = δ - δ * δ / (1 + δ) := by
      have : 1 + δ ≠ 0 := by linarith
      field_simp; ring
    have d₂ : δ * δ / (1 + δ) ≤ 1 / 10 ^ 10 * |g - f| := by
      rw [div_le_iff₀ (by linarith)]
      calc δ * δ = |δ| * |δ| := (abs_mul_abs_self δ).symm
        _ ≤ 3 / 10 ^ 15 * (2.061 * |g - f|) := by gcongr
        _ ≤ 1 / 10 ^ 10 * |g - f| * 0.5 := by norm_num; linarith
        _ ≤ _ := by gcongr; linarith
    rw [e] at l
    rw [abs_le]
    have : 0 ≤ 1 / 10 ^ 10 * |g - f| := by positivity
    constructor <;> linarith
  rw [e, show log (1 + δ) + 2 * (g - f) = (log (1 + δ) - δ) + (δ + 2 * (g - f)) by ring]
  refine (abs_add_le _ _).trans ?_
  norm_num at r ⊢; linarith

set_option maxHeartbeats 1000000 in
/-- **ln m = 2f + t** within `splitRel` of |2f|. -/
theorem logSplit_err (b : Build) {m : ℝ} (hm : IsDouble m) (m₁ : 0.7071067 ≤ m) (m₂ : m ≤ 1.4142136) :
    IsDouble (b.logSplit m).1 ∧ IsDouble (b.logSplit m).2 ∧ |(b.logSplit m).1| ≤ 0.1716
      ∧ |(b.logSplit m).2| ≤ 1.001 * ((splitMag : ℚ) : ℝ) * (2 * |(b.logSplit m).1|) + 10 * η
      ∧ |2 * (b.logSplit m).1 + (b.logSplit m).2 - log m| ≤ 1.01 * ((splitRel : ℚ) : ℝ) * (2 * |(b.logSplit m).1|) + 20 * η := by
  have hη := η_pos
  have hU := U_val
  have U₀ := U_pos
  obtain ⟨ex, an, dD, d₁, d₂, g₁, f₁, fF, lm⟩ := logFrac_err b hm m₁ m₂
  have F : ((fMax : ℚ) : ℝ) = 0.1716 := by norm_num [fMax]
  rw [F] at fF
  have l := add_one_rest b hm d₁ d₂
  unfold Machine.logSplit
  dsimp only
  rw [ex] at f₁ fF ⊢
  set d := b.rnd (m + 1) with hd
  set D := m + 1 with hD
  set f := b.rnd ((m - 1) / d) with hf
  set g := (m - 1) / D with hg
  have D₁ : 1.7 ≤ D := by rw [hD]; linarith
  have D₂ : D ≤ 2.42 := by rw [hD]; linarith
  have gD : g * D = m - 1 := by rw [hg]; field_simp
  have small : |(m - 1) / d| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith), abs_le]; constructor <;> linarith
  have r := div_rest b an (b.rnd_double _) (by linarith) d₂ small
  rw [← hf] at r
  rw [r, l]
  set φ := |f| with hφ
  have φ₀ : 0 ≤ φ := abs_nonneg f
  have g₂ : |g| ≤ 1.0001 * φ := by
    have : |g| ≤ φ + |f - g| := by
      calc |g| = |f - (f - g)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [hU] at f₁; linarith [abs_nonneg g]
  have gf : |g - f| ≤ 2.0013 * (U * φ) := by
    rw [abs_sub_comm]
    calc _ ≤ 2.001 * U * |g| := f₁
      _ ≤ 2.001 * U * (1.0001 * φ) := by gcongr
      _ ≤ _ := by have : 0 ≤ U * φ := by positivity
                  linarith
  -- the correction
  have N₀ : -f * (D - d) + (m - 1 - f * d) = (g - f) * D := by rw [sub_mul, gD]; ring
  rw [N₀]
  have n₁ := b.rnd_err ((g - f) * D)
  set n := b.rnd ((g - f) * D)
  have k₁ := b.rnd_err (n / d)
  set fl := b.rnd (n / d)
  have Dd : |D / d - 1| ≤ 1.43 * U := by
    have : D / d - 1 = -(d - D) / d := by field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith)]
    have : U * D ≤ U * 2.42 := by gcongr
    have : U * 1.7 ≤ U * d := by gcongr
    linarith
  have gU : 0 ≤ U * |g - f| := by positivity
  have fl₁ : |fl - (g - f)| ≤ 4.3 * (U * |g - f|) + 2 * η := by
    have e : fl - (g - f) = (fl - n / d) + (n - (g - f) * D) / d + (g - f) * (D / d - 1) := by field_simp; ring
    have h₁ : |(n - (g - f) * D) / d| ≤ U * |g - f| * 1.4236 + 0.6 * η := by
      rw [abs_div, abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith)]
      rw [abs_mul, abs_of_pos (by linarith : 0 < D)] at n₁
      have : U * (|g - f| * D) ≤ U * (|g - f| * 2.42) := by gcongr
      have : U * |g - f| * 1.7 ≤ U * |g - f| * d := by gcongr
      have : η * 1.7 ≤ η * d := by gcongr
      linarith
    have h₂ : |(g - f) * (D / d - 1)| ≤ |g - f| * (1.43 * U) := by rw [abs_mul]; gcongr
    have h₃ : |n / d| ≤ |g - f| * 1.4237 + 0.6 * η := by
      have : n / d = (n - (g - f) * D) / d + (g - f) * (D / d - 1) + (g - f) := by field_simp; ring
      rw [this]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      have := abs_nonneg (g - f)
      rw [hU] at h₁ h₂; linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have := abs_nonneg (g - f)
    have : U * |n / d| ≤ U * (|g - f| * 1.4237 + 0.6 * η) := by gcongr
    rw [hU] at *; linarith
  have gfU : U * |g - f| ≤ 1e-15 * (U * φ) := by
    have h : 2.0013 * (U * φ) ≤ 1e-15 * φ := by rw [hU]; norm_num; linarith
    calc U * |g - f| ≤ U * (1e-15 * φ) := by gcongr; exact gf.trans h
      _ = _ := by ring
  have Uφ : 0 ≤ U * φ := by positivity
  have fl₂ : |fl| ≤ 2.0014 * (U * φ) + 2 * η := by
    calc |fl| = |(fl - (g - f)) + (g - f)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by norm_num at gfU ⊢; linarith
  -- the tail's polynomial at the rounded square
  obtain ⟨G₁, G₂, E₀, E₁⟩ := tailBound_facts
  have G₁' : ((339 / 1000 : ℚ) : ℝ) ≤ ((tailBound.1 : ℚ) : ℝ) := by exact_mod_cast G₁
  have G₂' : ((tailBound.1 : ℚ) : ℝ) ≤ ((3394 / 10000 : ℚ) : ℝ) := by exact_mod_cast G₂
  have E₀' : (0 : ℝ) ≤ ((tailBound.2 : ℚ) : ℝ) := by exact_mod_cast E₀
  have E₁' : ((tailBound.2 : ℚ) : ℝ) ≤ ((1 / 10 ^ 16 : ℚ) : ℝ) := by exact_mod_cast E₁
  have zv : ((zLog : ℚ) : ℝ) = 0.02944656 := by norm_num [zLog, fMax]
  have ff : f * f = φ ^ 2 := by rw [hφ, sq_abs, sq]
  have φ₂ : φ ^ 2 ≤ 0.02944656 := by
    calc φ ^ 2 ≤ 0.1716 ^ 2 := by gcongr
      _ = _ := by norm_num
  have φ₂₀ : 0 ≤ φ ^ 2 := sq_nonneg φ
  have z₁ := b.rnd_err (f * f)
  rw [ff, abs_of_nonneg φ₂₀] at z₁
  have hη' := Build.η_le_U
  obtain ⟨ho₁, ho₂⟩ := horner_err b (c := b.tailCoef) (a := tailA) (e := fun k => coefErr (2 * k + 3)) (Z := zLog)
    (Dz := 10001 / 10000 * u) (z := f * f) (z' := b.rnd (f * f))
    (by unfold zLog fMax; norm_num) (by unfold u; norm_num) (fun k => coefErr_nonneg _)
    (by rw [ff, abs_of_nonneg φ₂₀, zv]; exact φ₂)
    (by rw [ff, Rat.cast_mul, u_cast, zv]; push_cast; rw [hU] at *; norm_num; linarith) 10 0
    (fun i hi => by rw [zero_add]; exact tailCoef_err b hi)
  have series := atanhSum_tail f 10
  change |_| ≤ ((tailBound.1 : ℚ) : ℝ) at ho₁
  change |_| ≤ ((tailBound.2 : ℚ) : ℝ) at ho₂
  have Mag : ((splitMag : ℚ) : ℝ) = 0.02944656 * ((tailBound.1 : ℚ) : ℝ) + 2 * U := by
    rw [splitMag]; push_cast; rw [zv, u_cast]
  have Rel : ((splitRel : ℚ) : ℝ) = 2 * U * 0.02944656 / (1 - 0.02944656) + 4 * U ^ 2 / (1 - 0.02944656)
      + 0.02944656 ^ 11 / (23 * (1 - 0.02944656)) + 0.02944656 * (((tailBound.2 : ℚ) : ℝ) + 2 * U * ((tailBound.1 : ℚ) : ℝ))
      + U * (0.02944656 * ((tailBound.1 : ℚ) : ℝ) + 2 * U) := by
    rw [splitRel]; push_cast; rw [Mag, zv, u_cast]
  rw [Mag, Rel]
  rw [ff] at ho₁ ho₂ series
  rw [ff]
  push_cast at G₁' G₂' E₁'
  set G := ((tailBound.1 : ℚ) : ℝ)
  set E := ((tailBound.2 : ℚ) : ℝ)
  set Q := polyFrom (fun k => ((tailA k : ℚ) : ℝ)) (φ ^ 2) 10 0
  set z := b.rnd (φ ^ 2)
  set H := b.horner b.tailCoef z 10 0
  have hη'' : η ≤ 1e-20 := by rw [hU] at hη'; norm_num at hη' ⊢; linarith
  have z₂ : |z| ≤ 1.0001 * φ ^ 2 + η := by
    calc |z| = |(z - φ ^ 2) + φ ^ 2| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg φ₂₀]; rw [hU] at z₁; linarith
  have p₁ := b.rnd_err (2 * f * z)
  set P := b.rnd (2 * f * z)
  have φ₃ : 0 ≤ φ * φ ^ 2 := by positivity
  have φη : φ * η ≤ 0.1716 * η := by gcongr
  have fz : |2 * f * z| ≤ 2 * (φ * (1.0001 * φ ^ 2 + η)) := by
    rw [abs_mul, abs_mul, abs_two, mul_assoc]; gcongr
  have p₂ : |P - 2 * f * φ ^ 2| ≤ 4.0003 * (U * (φ * φ ^ 2)) + 2 * η := by
    have e : P - 2 * f * φ ^ 2 = (P - 2 * f * z) + 2 * f * (z - φ ^ 2) := by ring
    have h₁ : |2 * f * (z - φ ^ 2)| ≤ 2 * (φ * (U * φ ^ 2 + η)) := by rw [abs_mul, abs_mul, abs_two, mul_assoc]; gcongr
    have h₂ : U * |2 * f * z| ≤ U * (2 * (φ * (1.0001 * φ ^ 2 + η))) := by gcongr
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hU] at *; linarith
  have Uφ₃ : 0 ≤ U * (φ * φ ^ 2) := by positivity
  have p₃ : |P| ≤ 2.0001 * (φ * φ ^ 2) + 2 * η := by
    calc |P| = |(P - 2 * f * φ ^ 2) + 2 * f * φ ^ 2| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        have : |2 * f * φ ^ 2| = 2 * (φ * φ ^ 2) := by rw [abs_mul, abs_mul, abs_two, abs_of_nonneg φ₂₀, mul_assoc]
        rw [this]; rw [hU] at p₂; linarith
  have φz : φ * φ ^ 2 ≤ φ * 0.02944656 := by gcongr
  -- the product against the series' tail
  have w₁ : |P * H - 2 * f * φ ^ 2 * Q| ≤ 0.1178 * (U * φ * G) + 0.05891 * (φ * E) + 2 * η := by
    have e : P * H - 2 * f * φ ^ 2 * Q = (P - 2 * f * φ ^ 2) * Q + P * (H - Q) := by ring
    have h₁ : |(P - 2 * f * φ ^ 2) * Q| ≤ (4.0003 * (U * (φ * 0.02944656)) + 2 * η) * G := by
      rw [abs_mul]; gcongr; exact p₂.trans (by gcongr)
    have h₂ : |P * (H - Q)| ≤ (2.0001 * (φ * 0.02944656) + 2 * η) * E := by
      rw [abs_mul]; gcongr; exact p₃.trans (by gcongr)
    have h₃ : η * G ≤ η * (3394 / 10000) := by gcongr
    have h₄ : η * E ≤ η * (1 / 10 ^ 16) := by gcongr
    have h₅ : 0 ≤ U * φ * G := by positivity
    have h₆ : 0 ≤ φ * E := by positivity
    rw [e]
    refine (abs_add_le _ _).trans ?_
    norm_num at h₄; linarith
  have w₂ : |2 * f * φ ^ 2 * Q| ≤ 0.05889312 * (φ * G) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg φ₂₀]
    calc 2 * φ * φ ^ 2 * |Q| = 2 * (φ * φ ^ 2) * |Q| := by ring
      _ ≤ 2 * (φ * 0.02944656) * G := by gcongr
      _ = _ := by ring
  have φG : 0.339 * φ ≤ φ * G := by rw [mul_comm]; gcongr; linarith
  have φE : φ * E ≤ 1 / 10 ^ 16 * φ := by rw [mul_comm]; gcongr
  have UφG : U * φ * G ≤ 3394 / 10000 * (U * φ) := by rw [mul_comm]; gcongr
  have Uφ₁ : U * φ ≤ 1.2e-16 * φ := by rw [hU]; norm_num; linarith
  have k₂ := b.rnd_err (P * H + 2 * fl)
  set W := P * H + 2 * fl with hW
  set T := b.rnd W
  have Wm : |W| ≤ 0.0588932 * (φ * G) + 4.003 * (U * φ) + 7 * η := by
    have e : W = (P * H - 2 * f * φ ^ 2 * Q) + 2 * f * φ ^ 2 * Q + 2 * fl := by rw [hW]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul 2 fl, abs_two]
    linarith only [w₁, w₂, fl₂, φE, UφG, φG, φ₀, Uφ, Uφ₁, hη]
  have UW : U * |W| ≤ 0.0588932 * (U * φ * G) + 4.003 * (U * (U * φ)) + η := by
    calc U * |W| ≤ U * (0.0588932 * (φ * G) + 4.003 * (U * φ) + 7 * η) := by gcongr
      _ = 0.0588932 * (U * φ * G) + 4.003 * (U * (U * φ)) + 7 * U * η := by ring
      _ ≤ _ := by gcongr; rw [hU]; linarith
  have UUφ : U * (U * φ) ≤ 1.2e-16 * (U * φ) := by gcongr; rw [hU]; norm_num
  refine ⟨b.rnd_double _, b.rnd_double _, fF, ?_, ?_⟩
  · have : |T| ≤ |W| + |T - W| := by
      calc |T| = |W + (T - W)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith only [this, Wm, UW, k₂, UUφ, UφG, φG, φ₀, Uφ, Uφ₁, hη]
  have tr := atanhSum_rest fF
  have mv := log_move fF g₁ (gf.trans (by norm_num at Uφ₁ ⊢; linarith only [Uφ₁, fF, φ₀]))
  have e : 2 * f + T - log m = (T - W) + (P * H - 2 * f * φ ^ 2 * Q) + 2 * (fl - (g - f))
      + (2 * atanhSum 11 f - log ((1 + f) / (1 - f)))
      + (log ((1 + f) / (1 - f)) - log ((1 + g) / (1 - g)) + 2 * (g - f)) := by
    have : f ^ 2 = φ ^ 2 := by rw [hφ, sq_abs]
    rw [this] at series
    rw [lm, show 2 * atanhSum 11 f = 2 * f + 2 * f * φ ^ 2 * Q from series, hW]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ((add_le_add (add_le_add (abs_add_le _ _) le_rfl)
    le_rfl).trans ((add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_)))
  rw [abs_mul 2 (fl - _), abs_two]
  have gfφ : 0.0607 * |g - f| ≤ 0.0607 * (2.0013 * (U * φ)) := by gcongr
  have φE₀ : 0 ≤ φ * E := by positivity
  have UφG₀ : 0 ≤ U * φ * G := by positivity
  have UUφ₀ : 0 ≤ U * (U * φ) := by positivity
  have Uφ₂ : 1.1e-16 * φ ≤ U * φ := by rw [hU]; norm_num; linarith
  norm_num at tr ⊢
  linarith only [Uφ₂, k₂, UW, w₁, fl₁, gfU, tr, mv, gfφ, φE₀, UφG₀, UUφ₀, UUφ, Uφ, φ₀, hη]

/-! ## The whole logarithm -/

theorem splitRel_facts : splitRel ≤ hlRel ∧ 10 / 100 * u ≤ splitRel ∧ hlRel ≤ 14 / 100 * u ∧ 0 ≤ splitMag ∧ splitMag ≤ 1 / 100
    ∧ (3432 / 10000 * splitRel + 2 * u * (35 / 100 * u + 3432 / 10000 * splitMag)
      + (2 * u * (7 / 10 * u + ln2Lo) + u * ln2Lo + 1 / 2 ^ 86)) ≤ 3466 / 10000 * hlRel := by
  decide +kernel

theorem log_mant_le {m : ℝ} (m₁ : 0.7071067 ≤ m) (m₂ : m ≤ 1.4142136) : |log m| ≤ 0.34658 := by
  have g := log_two_lt_d9
  have up : ∀ y : ℝ, 0 < y → y ^ 2 ≤ 2 * 1.0000004 → log y ≤ 0.34658 := fun y y₀ hy => by
    have h := log_le_log (by positivity) hy
    rw [log_pow, log_mul (by norm_num) (by norm_num)] at h
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1.0000004 by norm_num)
    push_cast at h; linarith
  have p : 0 < m := by linarith
  have u₁ := up _ p (by nlinarith)
  have u₂ := up _ (inv_pos.2 p) (by rw [inv_pow]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; nlinarith))
  rw [log_inv] at u₂
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- **`value_hl`**: ln x as a pair, within `hlRel` of itself. -/
theorem logHL_err (b : Build) {x : ℝ} (h₀ : 0 < x) (hx : IsDouble x) (hL : |log x| ≤ 300000) :
    (b.logHL x).Ok ∧ |(b.logHL x).val - log x| ≤ 1.03 * ((hlRel : ℚ) : ℝ) * |log x| + 60 * η := by
  have hη := η_pos
  have hU := U_val
  obtain ⟨dm, m₁, m₂, e⟩ := logMant_spec h₀ hx
  obtain ⟨df, dt, f₁, t₁, l₁⟩ := logSplit_err b dm m₁ m₂
  obtain ⟨R₁, R₂, R₃, M₀, M₁, R₄⟩ := splitRel_facts
  have Mg₀ : (0 : ℝ) ≤ ((splitMag : ℚ) : ℝ) := by exact_mod_cast M₀
  have R₁' : ((splitRel : ℚ) : ℝ) ≤ ((hlRel : ℚ) : ℝ) := by exact_mod_cast R₁
  have R₂' : ((10 / 100 * u : ℚ) : ℝ) ≤ ((splitRel : ℚ) : ℝ) := by exact_mod_cast R₂
  have R₃' : ((hlRel : ℚ) : ℝ) ≤ ((14 / 100 * u : ℚ) : ℝ) := by exact_mod_cast R₃
  have M₁' : ((splitMag : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast M₁
  have R₄' : ((3432 / 10000 * splitRel + 2 * u * (35 / 100 * u + 3432 / 10000 * splitMag)
      + (2 * u * (7 / 10 * u + ln2Lo) + u * ln2Lo + 1 / 2 ^ 86) : ℚ) : ℝ) ≤ ((3466 / 10000 * hlRel : ℚ) : ℝ) := by
    exact_mod_cast R₄
  have hHi : ((ln2Hi : ℚ) : ℝ) = 5954088942 / 8589934592 := by norm_num [ln2Hi]
  have hLo : ((ln2Lo : ℚ) : ℝ) = 7382048951581814 / 38685626227668133590597632 := by norm_num [ln2Lo]
  have hl := abs_le.1 log_two_near
  have hε : (2 : ℝ) ^ (-86 : ℤ) = 1 / 77371252455336267181195264 := by norm_num
  rw [Rat.cast_add, hε] at hl
  push_cast at R₂' R₃' R₄' M₁'
  rw [u_cast] at R₂' R₃' R₄'
  have lm := log_mant_le m₁ m₂
  have ex : log x = logExp x * log 2 + log (logMant x) := by
    conv_lhs => rw [e]
    rw [log_mul (by linarith) (by positivity), log_zpow]; ring
  unfold Machine.logHL
  dsimp only
  set m := logMant x
  set s := b.logSplit m
  set k := logExp x
  set A := ((splitRel : ℚ) : ℝ)
  set Mg := ((splitMag : ℚ) : ℝ)
  set R := ((hlRel : ℚ) : ℝ)
  set φ := |s.1|
  have φ₀ : 0 ≤ φ := abs_nonneg _
  have U₀ := U_pos
  have d2 : IsDouble (2 * s.1) := by
    obtain ⟨M, t, hM, ht, e⟩ := df
    exact ⟨M, t + 1, hM, by omega, by rw [e, zpow_add₀ (by norm_num)]; ring⟩
  have l₂ := log_two_gt_d9
  have k₂ : |(k : ℝ)| ≤ 1000000 := by
    have : |(k : ℝ) * log 2| ≤ |log x| + |log m| := by
      calc _ = |log x - log m| := by rw [ex]; congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < log 2)] at this
    nlinarith [abs_nonneg (k : ℝ)]
  have dk : b.rnd ((k : ℝ) * ((ln2Hi : ℚ) : ℝ)) = (k : ℝ) * ((ln2Hi : ℚ) : ℝ) := by
    refine b.rnd_eq ?_
    have e : (k : ℝ) * ((ln2Hi : ℚ) : ℝ) = ((k * 5954088942 : ℤ) : ℝ) * 2 ^ (-33 : ℤ) := by
      rw [hHi]; push_cast; norm_num; ring
    rw [e]
    refine isDouble_of_le ?_ (by norm_num)
    have : |k| ≤ 1000000 := by exact_mod_cast k₂
    rw [abs_mul]; norm_num; omega
  rw [dk]
  obtain ⟨h₁, h₂, h₃⟩ := b.twoSum_spec (dk ▸ b.rnd_double _) d2
  set h := b.twoSum ((k : ℝ) * ((ln2Hi : ℚ) : ℝ)) (2 * s.1)
  have s₁ := b.rnd_err (h.lo + b.prod 51 (k : ℝ) ((ln2Lo : ℚ) : ℝ))
  by_cases hk : k = 0
  · -- no power of 2: the last steps change nothing
    have z : h.hi = 2 * s.1 := by rw [h₃, hk]; simpa using b.rnd_eq d2
    have z' : h.lo = 0 := by
      have : h.hi + h.lo = 2 * s.1 := by have := h₂; rw [hk] at this; simpa [DD.val] using this
      linarith
    have z₂ : b.prod 51 (k : ℝ) ((ln2Lo : ℚ) : ℝ) = 0 := by
      rw [hk]; unfold Machine.prod; split_ifs <;> simp [b.rnd_eq isDouble_zero]
    have z₃ : b.rnd (b.rnd (h.lo + b.prod 51 (k : ℝ) ((ln2Lo : ℚ) : ℝ)) + s.2) = s.2 := by
      rw [z', z₂, add_zero, b.rnd_eq isDouble_zero, zero_add, b.rnd_eq dt]
    rw [z₃, z]
    obtain ⟨o₁, o₂, -⟩ := b.fastTwoSum_spec d2 dt (Build.leads_of (by
      have := Build.η_le_slack
      have : 1.001 * Mg * (2 * φ) ≤ 1.001 * (1 / 100) * (2 * φ) := by gcongr
      rw [abs_mul, abs_two]; linarith))
    refine ⟨o₁, ?_⟩
    rw [o₂, show log x = log m by rw [ex, hk]; simp]
    refine l₁.trans ?_
    have a : 2 * φ ≤ |log m| + |s.2| + |2 * s.1 + s.2 - log m| := by
      calc 2 * φ = |log m - s.2 + (2 * s.1 + s.2 - log m)| := by rw [← abs_two, ← abs_mul]; congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have b₁ : 1.01 * A * (2 * φ) ≤ 0.00001 * (2 * φ) := by gcongr; rw [hU] at *; linarith
    have b₂ : 1.001 * Mg * (2 * φ) ≤ 1.001 * (1 / 100) * (2 * φ) := by gcongr
    have c : 2 * φ ≤ 1.0103 * |log m| + 31 * η := by linarith
    have A₀ : 0 ≤ A := by rw [hU] at R₂'; linarith
    have Aη : A * η ≤ 0.01 * η := by gcongr; rw [hU] at *; linarith
    have Am : A * |log m| ≤ R * |log m| := by gcongr
    have A₁ : A * (2 * φ) ≤ A * (1.0103 * |log m| + 31 * η) := by gcongr
    have : 0 ≤ R * |log m| := mul_nonneg (A₀.trans R₁') (abs_nonneg _)
    linarith
  · have κ₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have pe := b.prod_err 51 (k : ℝ) ((ln2Lo : ℚ) : ℝ)
    set P := b.prod 51 (k : ℝ) ((ln2Lo : ℚ) : ℝ)
    set L₁ := b.rnd (h.lo + P)
    have s₂ := b.rnd_err (L₁ + s.2)
    set L₂ := b.rnd (L₁ + s.2)
    rw [abs_mul, abs_of_pos (by rw [hLo]; norm_num : (0 : ℝ) < ((ln2Lo : ℚ) : ℝ))] at pe
    have Kk : |(k : ℝ) * ((ln2Hi : ℚ) : ℝ)| = |(k : ℝ)| * ((ln2Hi : ℚ) : ℝ) := by
      rw [abs_mul, abs_of_pos (by rw [hHi]; norm_num : (0 : ℝ) < ((ln2Hi : ℚ) : ℝ))]
    have kL : |(k : ℝ) * ((ln2Lo : ℚ) : ℝ)| = |(k : ℝ)| * ((ln2Lo : ℚ) : ℝ) := by
      rw [abs_mul, abs_of_pos (by rw [hLo]; norm_num : (0 : ℝ) < ((ln2Lo : ℚ) : ℝ))]
    have kε : |(k : ℝ) * (((ln2Hi : ℚ) : ℝ) + ((ln2Lo : ℚ) : ℝ) - log 2)| ≤ |(k : ℝ)| * (1 / 77371252455336267181195264) := by
      rw [abs_mul]; gcongr; rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
    have far : 0.34656 * |(k : ℝ)| ≤ |log x| := by
      have : |(k : ℝ) * log 2| ≤ |log x| + |log m| := by
        calc _ = |log x - log m| := by rw [ex]; congr 1; ring
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_of_pos (by linarith : 0 < log 2)] at this
      nlinarith
    have hh := b.rnd_err ((k : ℝ) * ((ln2Hi : ℚ) : ℝ) + 2 * s.1)
    rw [← h₃] at hh
    have f2 : |2 * s.1| ≤ 0.3432 := by rw [abs_mul, abs_two]; linarith
    have v₁ : |(k : ℝ) * ((ln2Hi : ℚ) : ℝ) + 2 * s.1| ≤ |(k : ℝ)| * ((ln2Hi : ℚ) : ℝ) + 0.3432 :=
      (abs_add_le _ _).trans (by rw [Kk]; linarith)
    have v₂ : |(k : ℝ)| * ((ln2Hi : ℚ) : ℝ) - 0.3432 ≤ |(k : ℝ) * ((ln2Hi : ℚ) : ℝ) + 2 * s.1| := by
      rw [← Kk]
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * ((ln2Hi : ℚ) : ℝ)) (-(2 * s.1))
      rw [abs_neg, sub_neg_eq_add] at this; linarith
    have lo := h₁.small
    have A₀ : 0 ≤ A := by rw [hU] at R₂'; linarith
    have Mφ : Mg * (2 * φ) ≤ Mg * 0.3432 := by gcongr; linarith
    have Aφ : A * (2 * φ) ≤ A * 0.3432 := by gcongr; linarith
    have κA : A ≤ |(k : ℝ)| * A := le_mul_of_one_le_left A₀ κ₁
    have κM : Mg ≤ |(k : ℝ)| * Mg := le_mul_of_one_le_left Mg₀ κ₁
    have κR := mul_le_mul_of_nonneg_left R₄' (abs_nonneg (k : ℝ))
    have R₀ := A₀.trans R₁'
    have far' : R * (0.34656 * |(k : ℝ)|) ≤ R * |log x| := by gcongr
    set κ := |(k : ℝ)|
    have hh' := abs_abs_sub_abs_le_abs_sub h.hi ((k : ℝ) * ((ln2Hi : ℚ) : ℝ) + 2 * s.1)
    obtain ⟨hl₁, hl₂⟩ := abs_le.1 (hh'.trans hh)
    have P₁ : |P| ≤ κ * ((ln2Lo : ℚ) : ℝ) + |P - (k : ℝ) * ((ln2Lo : ℚ) : ℝ)| := by
      rw [← kL]
      calc |P| = |(k : ℝ) * ((ln2Lo : ℚ) : ℝ) + (P - (k : ℝ) * ((ln2Lo : ℚ) : ℝ))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have a₁ := abs_add_le h.lo P
    have a₂ := abs_add_le L₁ s.2
    have a₃ : |L₁| ≤ |h.lo + P| + |L₁ - (h.lo + P)| := by
      calc |L₁| = |(h.lo + P) + (L₁ - (h.lo + P))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have a₄ : |L₂| ≤ |L₁ + s.2| + |L₂ - (L₁ + s.2)| := by
      calc |L₂| = |(L₁ + s.2) + (L₂ - (L₁ + s.2))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have sl := Build.η_le_slack
    have total : (k : ℝ) * ((ln2Hi : ℚ) : ℝ) + 2 * s.1 - h.lo + L₂ - log x
        = (2 * s.1 + s.2 - log m) + (k : ℝ) * (((ln2Hi : ℚ) : ℝ) + ((ln2Lo : ℚ) : ℝ) - log 2) + (L₂ - (L₁ + s.2))
          + (L₁ - (h.lo + P)) + (P - (k : ℝ) * ((ln2Lo : ℚ) : ℝ)) := by rw [ex]; ring
    have hv : h.hi = (k : ℝ) * ((ln2Hi : ℚ) : ℝ) + 2 * s.1 - h.lo := by
      have : h.hi + h.lo = _ := h₂
      linarith
    have η₂ : η ≤ 1e-20 := by have := Build.η_le_U; rw [hU] at this; norm_num at this ⊢; linarith
    rw [hU] at lo pe s₁ s₂ hl₁ hl₂ κR
    have κL : κ * ((ln2Lo : ℚ) : ℝ) = κ * (7382048951581814 / 38685626227668133590597632) := by rw [hLo]
    have κH : κ * ((ln2Hi : ℚ) : ℝ) = κ * (5954088942 / 8589934592) := by rw [hHi]
    have lo' : |h.lo| ≤ 1 / 9007199254740992 * (0.6932 * κ + 0.34321) := by linarith
    obtain ⟨o₁, o₂, -⟩ := b.fastTwoSum_spec h₁.hi (b.rnd_double _ : IsDouble L₂) (Build.leads_of (by linarith))
    refine ⟨o₁, ?_⟩
    rw [o₂, hv, total]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ((add_le_add (add_le_add (abs_add_le _ _) le_rfl)
      le_rfl).trans ((add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_)))
    linarith only [κL, hLo, far', κR, κA, κM, κ₁, lo', P₁, pe, s₁, s₂, a₁, a₂, a₃, l₁, t₁, Mφ, Aφ, kε, A₀, Mg₀, R₀, hη]

end Libq
