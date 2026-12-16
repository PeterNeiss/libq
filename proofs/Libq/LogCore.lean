module

public import Libq.Exp
public import Libq.LogKernel

/-!
# log of the integer path

`log_core` (include/q/math/detail/cores.hpp) with `log_exact`, `log_series` and `log_table` (adaptive.hpp): its result is
within the error that it states. The table has 24 guard bits at every precision; this is proved up to 2^14 bits.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- `log_table`: ½·ln(j/32) at scale `2^T`, the sum of its steps `log_step`, ½·ln((i + 1)/i) = atanh(1/(2i + 1)). -/
def halfLog (T j : ℕ) : ℤ :=
  if 32 ≤ j then ∑ i ∈ Ico 32 j, atanhInv (2 * i + 1) T else -∑ i ∈ Ico j 32, atanhInv (2 * i + 1) T
/-- `log_table`: ln(j/32) and 32/j. -/
def tableLog (S j : ℕ) : ℤ := nearDiv (2 * halfLog (S + 24) j) (2 ^ 24)
def tableInv (S j : ℕ) : ℤ := nearDiv (truncDiv (32 * 2 ^ (S + 24)) j) (2 ^ 24)

/-- `series_terms` for ln(1 + u): the first term left out, `0.025^(n+2) / (n+2)`, is below `2^-(S+3)`. -/
def logLastTerm (S n : ℕ) : Prop := (1 / 40 : ℚ) ^ (n + 2) / ((n + 2 : ℕ) : ℚ) < 1 / 2 ^ (S + 4)
instance (S n : ℕ) : Decidable (logLastTerm S n) := inferInstanceAs (Decidable (_ < _))
def logTerms (S : ℕ) : ℕ := ((List.range (S + 4)).find? fun n => logLastTerm S n).getD (S + 4)

/-- `log_series`: ln of `m` at scale `2^S`, from √½ to √2. -/
def logSeries (S : ℕ) (m : ℤ) : ℤ :=
  let j := (min (max (nearDiv m (2 ^ (S - 5))) 22) 46).toNat
  let u := truncDiv (m * tableInv S j) (2 ^ S) - 2 ^ S
  tableLog S j + truncDiv (seriesQ (· + 1) u S (logTerms S) 0 * u) (2 ^ S)

/-- `x·2^s` to the nearest integer (`to_q_at`). -/
def toScale (x : ℚ) (s : ℤ) : ℤ := nearDiv (x.num * 2 ^ s.toNat) (x.den * 2 ^ (-s).toNat)

/-- `log_exact` at scale `2^S`, with its error. -/
def logExact (S : ℕ) (x : ℚ) : ℤ × ℕ :=
  let e := Int.log 2 x
  let e := if (Nat.sqrt (2 * 2 ^ (2 * S)) : ℤ) < toScale x (S - e) then e + 1 else e
  (logSeries S (toScale x (S - e)) + e * ln2Q S, 15 + e.natAbs + 1)

/-- `log_core::run<W>` for a fraction of `bits` bits. -/
def logCore (bits : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := W + 8 + bits.size
  ⟨(logExact S x).1, S, (logExact S x).2⟩

/-! ## The table -/

/-- The steps from `a` to `b` add up to ln(b/a). -/
theorem steps_err {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (T : ℕ) :
    |2 * ((∑ i ∈ Ico a b, atanhInv (2 * i + 1) T : ℤ) : ℝ) - log (b / a) * 2 ^ T| ≤ (b - a) * (T + 5) := by
  have a₀ : (0 : ℝ) < a := by exact_mod_cast ha
  induction b, hab using Nat.le_induction with
  | base => simp [div_self a₀.ne']
  | succ b hab ih =>
    have b₀ : (0 : ℝ) < b := lt_of_lt_of_le a₀ (by exact_mod_cast hab)
    have h := atanhInv_err (n := 2 * b + 1) (by omega) T
    have e : ((1 : ℝ) + 1 / (2 * b + 1 : ℕ)) / (1 - 1 / (2 * b + 1 : ℕ)) = (b + 1) / b := by
      push_cast
      have : (1 : ℝ) - 1 / (2 * b + 1) = 2 * b / (2 * b + 1) := by field_simp; ring
      rw [this]; field_simp; ring
    have l : log (((b + 1 : ℕ) : ℝ) / a) = log (b / a) + log ((b + 1) / b) := by
      rw [← log_mul (by positivity) (by positivity)]; congr 1; push_cast; field_simp
    rw [e] at h
    rw [sum_Ico_succ_top hab, l]
    push_cast at ih h ⊢
    rw [abs_le] at *
    constructor <;> linarith [ih.1, ih.2, h.1, h.2]

/-- The table's ln(j/32) is within a unit. -/
theorem tableLog_err {S j : ℕ} (hS' : S ≤ 2 ^ 14) (h₁ : 22 ≤ j) (h₂ : j ≤ 46) :
    |(tableLog S j : ℝ) - log (j / 32) * 2 ^ S| ≤ 1 := by
  have j₀ : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have j₁ : (22 : ℝ) ≤ j := by exact_mod_cast h₁
  have j₂ : (j : ℝ) ≤ 46 := by exact_mod_cast h₂
  have S₁ : (S : ℝ) ≤ 16384 := by exact_mod_cast (by omega : S ≤ 16384)
  have S₀ : (0 : ℝ) ≤ S := by positivity
  have sum : |2 * (halfLog (S + 24) j : ℝ) - log (j / 32) * 2 ^ (S + 24)| ≤ 229800 := by
    unfold halfLog
    split_ifs with h
    · have e := steps_err (a := 32) (by norm_num) h (S + 24)
      have : (32 : ℝ) ≤ j := by exact_mod_cast h
      refine e.trans ?_
      push_cast
      calc ((j : ℝ) - 32) * (S + 24 + 5) ≤ 14 * (16384 + 24 + 5) := by gcongr; linarith
        _ ≤ _ := by norm_num
    · have e := steps_err (a := j) (by omega) (by omega : j ≤ 32) (S + 24)
      have l : log (((32 : ℕ) : ℝ) / j) = -log (j / 32) := by rw [← log_inv, inv_div]; norm_num
      rw [l] at e
      have : |2 * ((-∑ i ∈ Ico j 32, atanhInv (2 * i + 1) (S + 24) : ℤ) : ℝ) - log (j / 32) * 2 ^ (S + 24)|
          = |2 * ((∑ i ∈ Ico j 32, atanhInv (2 * i + 1) (S + 24) : ℤ) : ℝ) - -log (j / 32) * 2 ^ (S + 24)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
      rw [this]
      refine e.trans ?_
      push_cast
      calc ((32 : ℝ) - j) * (S + 24 + 5) ≤ 10 * (16384 + 24 + 5) := by gcongr; linarith
        _ ≤ _ := by norm_num
  have near := nearDiv_err (2 * halfLog (S + 24) j) (d := 2 ^ 24) (by norm_num)
  unfold tableLog
  set r := nearDiv (2 * halfLog (S + 24) j) (2 ^ 24)
  rw [pow_add] at sum
  push_cast at near
  norm_num at near sum
  rw [abs_le] at *
  constructor <;> linarith [near.1, near.2, sum.1, sum.2]

theorem tableInv_err {S j : ℕ} (h₁ : 22 ≤ j) : |(tableInv S j : ℝ) - 32 / j * 2 ^ S| ≤ 0.51 := by
  have j₁ : (22 : ℝ) ≤ j := by exact_mod_cast h₁
  have a := truncDiv_err (32 * 2 ^ (S + 24)) (d := j) (by omega)
  have b := nearDiv_err (truncDiv (32 * 2 ^ (S + 24)) j) (d := 2 ^ 24) (by norm_num)
  unfold tableInv
  set r := nearDiv (truncDiv (32 * 2 ^ (S + 24)) j) (2 ^ 24)
  set t := truncDiv (32 * 2 ^ (S + 24)) j
  push_cast at a b
  have e : (32 : ℝ) * 2 ^ (S + 24) / j = 32 / j * 2 ^ S * 16777216 := by rw [pow_add]; norm_num; ring
  rw [e] at a
  generalize (32 : ℝ) / j * 2 ^ S = X at *
  norm_num at b
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ## The series -/

theorem logTerms_spec (S : ℕ) : logLastTerm S (logTerms S) ∧ logTerms S ≤ S + 4 := by
  unfold logTerms
  cases hf : (List.range (S + 4)).find? fun n => logLastTerm S n with
  | some n => exact ⟨by simpa using List.find?_some hf, (List.mem_range.1 (List.mem_of_find?_eq_some hf)).le⟩
  | none =>
    refine ⟨?_, le_rfl⟩
    rw [Option.getD_none, logLastTerm]
    calc (1 / 40 : ℚ) ^ (S + 4 + 2) / ((S + 4 + 2 : ℕ) : ℚ) ≤ (1 / 40 : ℚ) ^ (S + 4 + 2) :=
          div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ S + 4 + 2))
      _ ≤ (1 / 2 : ℚ) ^ (S + 4 + 2) := by gcongr; norm_num
      _ < 1 / 2 ^ (S + 4) := by
        rw [div_pow, one_pow]; gcongr 1 / ?_; exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- ln(1 + u)'s series in fixed point, for either sign of `u`. -/
theorem seriesQ_log_err {S : ℕ} {x : ℤ} {y : ℝ} (hy : |y| ≤ 0.025) (hx : (x : ℝ) = y * 2 ^ S) (n j : ℕ) :
    |(seriesQ (· + 1) x S n j : ℝ) - altSum (· + 1) y n j * 2 ^ S| ≤ 1.6 ∧ |altSum (· + 1) y n j| ≤ 1.03 := by
  have s₁ : (0 : ℝ) < 2 ^ S := by positivity
  have one : ∀ j : ℕ, |(1 : ℝ) / ((j + 1 : ℕ) : ℝ)| ≤ 1 := fun j => by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ j + 1)) (by positivity)
  induction n generalizing j with
  | zero =>
    have h := coefQ_err (den := j + 1) (by omega) S
    have e : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) * 2 ^ S = 2 ^ S / ((j + 1 : ℕ) : ℝ) := by ring
    rw [seriesQ, altSum, e]; exact ⟨by linarith, by linarith [one j]⟩
  | succ n ih =>
    have h := coefQ_err (den := j + 1) (by omega) S
    obtain ⟨i, b⟩ := ih (j + 1)
    have t := truncDiv_err (seriesQ (· + 1) x S n (j + 1) * x) (d := 2 ^ S) (by positivity)
    rw [seriesQ, altSum]
    rw [Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hx] at t
    rw [Int.cast_sub]
    generalize (seriesQ (· + 1) x S n (j + 1) : ℝ) = p at *
    generalize altSum (· + 1) y n (j + 1) = A at *
    generalize (truncDiv _ _ : ℝ) = c at *
    rw [show p * (y * 2 ^ S) / 2 ^ S = p * y by field_simp] at t
    constructor
    · have m : |(p - A * 2 ^ S) * y| ≤ 1.6 * 0.025 := by rw [abs_mul]; gcongr
      have e : (coefQ (j + 1) S : ℝ) - c - (1 / ((j + 1 : ℕ) : ℝ) - A * y) * 2 ^ S
          = (coefQ (j + 1) S - 2 ^ S / ((j + 1 : ℕ) : ℝ)) - (c - p * y) - (p - A * 2 ^ S) * y := by ring
      rw [e]
      exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith)
    · have m : |A * y| ≤ 1.03 * 0.025 := by rw [abs_mul]; gcongr
      exact (abs_sub _ _).trans (by linarith [one j])

/-- What the series leaves out, in units of `2^-S`. -/
theorem log_cut {S : ℕ} (hS : S ≤ 2 ^ 14) {y : ℝ} (hy : |y| ≤ 0.025) :
    |altSum (· + 1) y (logTerms S) 0 * y - log (1 + y)| * 2 ^ S ≤ 1.6 := by
  obtain ⟨last, len⟩ := logTerms_spec S
  generalize logTerms S = n at *
  have h := abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) (n + 3)
  rw [abs_neg, sub_neg_eq_add, sum_range_succ, sum_range_succ] at h
  have e : altSum (· + 1) y n 0 * y = -∑ i ∈ range (n + 1), (-y) ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [altSum_eq, sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [zero_add, neg_pow y (i + 1), pow_succ (-1 : ℝ), pow_succ y]; push_cast; ring
  rw [e]
  set A := ∑ i ∈ range (n + 1), (-y) ^ (i + 1) / ((i : ℝ) + 1)
  set q := |y| ^ (n + 2) with hq
  have q₀ : 0 ≤ q := by positivity
  have n₀ : (0 : ℝ) ≤ n := by positivity
  have t₁ : |(-y) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1)| ≤ q / (n + 2) := by
    have e : ((n + 1 : ℕ) : ℝ) + 1 = n + 2 := by push_cast; ring
    rw [e, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
  have t₂ : |(-y) ^ (n + 2 + 1) / (((n + 2 : ℕ) : ℝ) + 1)| ≤ q / (n + 2) * 0.025 := by
    have e : ((n + 2 : ℕ) : ℝ) + 1 = n + 3 := by push_cast; ring
    rw [e, abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n + 3), pow_succ, div_mul_eq_mul_div]
    gcongr; linarith
  have t₃ : |y| ^ (n + 3 + 1) / (1 - |y|) ≤ q * 0.00065 := by
    rw [div_le_iff₀ (by linarith), show n + 3 + 1 = n + 2 + 2 by ring, pow_add]
    have : |y| ^ 2 ≤ 0.025 ^ 2 := by gcongr
    calc _ ≤ q * 0.025 ^ 2 := by gcongr
      _ ≤ q * (0.00065 * (1 - |y|)) := by gcongr; linarith
      _ = _ := by ring
  have unit : q / (n + 2) * 2 ^ S ≤ 1 / 8 := by
    have l' : ((1 / 40 : ℝ)) ^ (n + 2) / ((n + 2 : ℕ) : ℝ) < 1 / 2 ^ (S + 3) := by
      have : (((1 / 40 : ℚ) ^ (n + 2) / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) := Rat.cast_lt.2 (of_half last)
      push_cast at this ⊢; exact this
    push_cast at l'
    calc _ ≤ (1 / 40 : ℝ) ^ (n + 2) / (n + 2) * 2 ^ S := by rw [hq]; gcongr; linarith
      _ ≤ 1 / 2 ^ (S + 3) * 2 ^ S := by gcongr
      _ = 1 / 8 := by rw [pow_add]; field_simp; norm_num
  have wide : q * 0.00065 ≤ q / (n + 2) * 10.7 := by
    have : (n : ℝ) ≤ 16388 := by exact_mod_cast (by omega : n ≤ 16388)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have total : |-A - log (1 + y)| ≤ q / (n + 2) * 11.8 := by
    set a := (-y) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1)
    set c := (-y) ^ (n + 2 + 1) / (((n + 2 : ℕ) : ℝ) + 1)
    have e : -A - log (1 + y) = -(A + a + c + log (1 + y)) + (a + c) := by ring
    rw [e]
    refine ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans ?_
    rw [abs_neg]
    have : 0 ≤ q / (n + 2) := by positivity
    linarith
  calc _ ≤ q / (n + 2) * 11.8 * 2 ^ S := by gcongr
    _ = q / (n + 2) * 2 ^ S * 11.8 := by ring
    _ ≤ 1 / 8 * 11.8 := by gcongr
    _ ≤ _ := by norm_num

set_option maxHeartbeats 1000000 in
/-- **`log_series` is within 12 units**, for a mantissa within a unit. -/
theorem logSeries_err {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 2 ^ 14) {m : ℤ} {M : ℝ} (h₁ : 0.7071 ≤ M) (h₂ : M ≤ 1.41422)
    (hm : |(m : ℝ) - M * 2 ^ S| ≤ 1) : |(logSeries S m : ℝ) - log M * 2 ^ S| ≤ 12 := by
  have s₁ : (16777216 : ℝ) ≤ 2 ^ S := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₀ : (0 : ℝ) < 2 ^ S := by linarith
  -- the table's index
  have n₁ := nearDiv_err m (d := 2 ^ (S - 5)) (by positivity)
  have e5 : (m : ℝ) / ((2 ^ (S - 5) : ℕ) : ℝ) = 32 * (m / 2 ^ S) := by
    have : (2 : ℝ) ^ S = 2 ^ (S - 5) * 32 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp
  rw [e5] at n₁
  have mS : |(m : ℝ) / 2 ^ S - M| ≤ 0.0000001 := by
    rw [show (m : ℝ) / 2 ^ S - M = (m - M * 2 ^ S) / 2 ^ S by field_simp, abs_div, abs_of_pos s₀, div_le_iff₀ s₀]
    linarith
  unfold logSeries
  dsimp only
  set n := nearDiv m (2 ^ (S - 5))
  have n₂ : |(n : ℝ) - 32 * M| ≤ 0.50001 := by rw [abs_le] at *; constructor <;> linarith [n₁.1, n₁.2, mS.1, mS.2]
  obtain ⟨n₃, n₄⟩ := abs_le.1 n₂
  have b₁ : (22 : ℤ) ≤ n := by
    have : ((21 : ℤ) : ℝ) < n := by push_cast; linarith
    have : (21 : ℤ) < n := by exact_mod_cast this
    omega
  have b₂ : n ≤ 46 := by
    have : (n : ℝ) < ((47 : ℤ) : ℝ) := by push_cast; linarith
    have : n < 47 := by exact_mod_cast this
    omega
  rw [max_eq_left b₁, min_eq_left b₂]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  rw [hj, Int.toNat_natCast]
  rw [hj] at n₂ b₁ b₂
  rw [Int.cast_natCast] at n₂
  have j₁ : 22 ≤ j := by exact_mod_cast b₁
  have j₂ : j ≤ 46 := by exact_mod_cast b₂
  have j₁' : (22 : ℝ) ≤ j := by exact_mod_cast j₁
  have tl := tableLog_err (S := S) hS' j₁ j₂
  have ti := tableInv_err (S := S) j₁
  have td := truncDiv_err (m * tableInv S j) (d := 2 ^ S) (by positivity)
  rw [Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at td
  -- u against M·32/j − 1
  set w := M * (32 / j) - 1 with hw
  have inv₁ : 32 / (j : ℝ) ≤ 1.4546 := by rw [div_le_iff₀ (by linarith)]; linarith
  have inv₀ : 0 < 32 / (j : ℝ) := by positivity
  have wj : w * j = 32 * M - j := by rw [hw]; field_simp
  have w₁ : |w| ≤ 0.02273 := by
    have : |w| * j ≤ 0.50001 := by
      calc |w| * j = |w * j| := by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < j)]
        _ ≤ _ := by rw [wj, abs_sub_comm]; exact n₂
    nlinarith [abs_nonneg w]
  set u := truncDiv (m * tableInv S j) (2 ^ S) - 2 ^ S with hu
  have u₁ : |(u : ℝ) - w * 2 ^ S| ≤ 3.2 := by
    generalize (tableInv S j : ℝ) = q at *
    have e : (u : ℝ) - w * 2 ^ S = ((truncDiv (m * tableInv S j) (2 ^ S) : ℝ) - m * q / 2 ^ S)
        + ((m - M * 2 ^ S) * q + M * 2 ^ S * (q - 32 / j * 2 ^ S)) / 2 ^ S := by
      rw [hu, hw, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]; field_simp; ring
    have q₁ : |q| ≤ 1.455 * 2 ^ S := by
      calc |q| = |(q - 32 / j * 2 ^ S) + 32 / j * 2 ^ S| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 0.51 + 1.4546 * 2 ^ S := by rw [abs_of_pos (by positivity : 0 < 32 / (j : ℝ) * 2 ^ S)]; gcongr
        _ ≤ _ := by linarith
    have c : |((m - M * 2 ^ S) * q + M * 2 ^ S * (q - 32 / j * 2 ^ S)) / 2 ^ S| ≤ 2.2 := by
      rw [abs_div, abs_of_pos s₀, div_le_iff₀ s₀]
      calc _ ≤ |(m - M * 2 ^ S) * q| + |M * 2 ^ S * (q - 32 / j * 2 ^ S)| := abs_add_le _ _
        _ ≤ 1 * (1.455 * 2 ^ S) + 1.41422 * 2 ^ S * 0.51 := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < M * 2 ^ S)]; gcongr
        _ ≤ _ := by linarith
    rw [e]; exact (abs_add_le _ _).trans (by linarith)
  set y : ℝ := u / 2 ^ S with hy
  have uy : (u : ℝ) = y * 2 ^ S := by rw [hy]; field_simp
  have yw : |y - w| * 2 ^ S ≤ 3.2 := by
    have : |y - w| * 2 ^ S = |(u : ℝ) - w * 2 ^ S| := by rw [uy, ← sub_mul, abs_mul, abs_of_pos s₀]
    rw [this]; exact u₁
  have yw' : |y - w| ≤ 0.000001 := by
    by_contra hc
    push Not at hc
    nlinarith
  have y₁ : |y| ≤ 0.025 := by
    calc |y| = |(y - w) + w| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨se, -⟩ := seriesQ_log_err y₁ uy (logTerms S) 0
  have cut := log_cut hS' y₁
  have tr := truncDiv_err (seriesQ (· + 1) u S (logTerms S) 0 * u) (d := 2 ^ S) (by positivity)
  rw [Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at tr
  set c := truncDiv (seriesQ (· + 1) u S (logTerms S) 0 * u) (2 ^ S)
  rw [uy] at tr
  generalize (seriesQ (· + 1) u S (logTerms S) 0 : ℝ) = p at *
  generalize altSum (· + 1) y (logTerms S) 0 = A at *
  rw [show p * (y * 2 ^ S) / 2 ^ S = p * y by field_simp] at tr
  -- ln at u's two values
  have w₀ : 0.97 ≤ 1 + w := by linarith [(abs_le.1 w₁).1]
  have y₀ : 0.97 ≤ 1 + y := by linarith [(abs_le.1 y₁).1]
  have mv : |log (1 + y) - log (1 + w)| * 2 ^ S ≤ 3.4 := by
    set δ := (y - w) / (1 + w) with hδ
    have d : |δ| * 0.97 ≤ |y - w| := by
      rw [hδ, abs_div, abs_of_pos (by linarith : 0 < 1 + w), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; gcongr
    have : log (1 + y) - log (1 + w) = log (1 + δ) := by
      rw [← log_div (by linarith) (by linarith)]; congr 1; rw [hδ]
      have : 1 + w ≠ 0 := by linarith
      field_simp; ring
    rw [this]
    have := abs_log_le (δ := δ) (by linarith)
    calc _ ≤ 1.0011 * |δ| * 2 ^ S := by gcongr
      _ ≤ _ := by nlinarith
  have lM : log M = log (j / 32) + log (1 + w) := by
    rw [← log_mul (by positivity) (by linarith)]; congr 1; rw [hw]; field_simp; ring
  rw [Int.cast_add, lM]
  have e : (tableLog S j : ℝ) + c - (log (j / 32) + log (1 + w)) * 2 ^ S
      = (tableLog S j - log (j / 32) * 2 ^ S) + (c - p * y) + (p - A * 2 ^ S) * y
        + (A * y - log (1 + y)) * 2 ^ S + (log (1 + y) - log (1 + w)) * 2 ^ S := by ring
  have m₁ : |(p - A * 2 ^ S) * y| ≤ 1.6 * 0.025 := by rw [abs_mul]; gcongr
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
  rw [abs_mul _ ((2 : ℝ) ^ S), abs_mul _ ((2 : ℝ) ^ S), abs_of_pos s₀]
  linarith

/-! ## The core -/

theorem toScale_err (x : ℚ) (s : ℤ) : |(toScale x s : ℝ) - x * 2 ^ s| ≤ 1 / 2 := by
  have h := nearDiv_err (x.num * 2 ^ s.toNat) (d := x.den * 2 ^ (-s).toNat) (Nat.mul_pos x.den_pos (by positivity))
  have d₀ : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have z := two_zpow_split (-s)
  rw [neg_neg] at z
  have : ((x.num * 2 ^ s.toNat : ℤ) : ℝ) / ((x.den * 2 ^ (-s).toNat : ℕ) : ℝ) = x * 2 ^ s := by
    rw [z, Rat.cast_def x]; push_cast; field_simp
  rwa [this] at h

/-- **`log_core` stays within its stated error** up to 2^14 bits. -/
theorem logCore_holds {bits W : ℕ} (hW : 16 ≤ W) (hS : W + 8 + bits.size ≤ 2 ^ 14) {x : ℚ} (hx : 0 < x) :
    (logCore bits x W).Holds (log x) := by
  unfold logCore logExact Approx.Holds
  dsimp only
  set S := W + 8 + bits.size
  have s₁ : (16777216 : ℝ) ≤ 2 ^ S := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have s₀ : (0 : ℝ) < 2 ^ S := by linarith
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have l₁ : ((2 : ℝ) ^ Int.log 2 x) ≤ x := by
    have := (Rat.cast_le (K := ℝ)).2 (Int.zpow_log_le_self (b := 2) (by norm_num) hx)
    push_cast at this; exact this
  have l₂ : (x : ℝ) < 2 ^ (Int.log 2 x + 1) := by
    have := (Rat.cast_lt (K := ℝ)).2 (Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x)
    push_cast at this; exact this
  set e₀ := Int.log 2 x
  -- √2 at scale 2^S
  have r₁ := Nat.sqrt_le' (2 * 2 ^ (2 * S))
  have r₂ := Nat.lt_succ_sqrt' (2 * 2 ^ (2 * S))
  set q := Nat.sqrt (2 * 2 ^ (2 * S))
  have r₁ : (q : ℝ) ^ 2 ≤ 2 * (2 ^ S) ^ 2 := by
    have : ((q ^ 2 : ℕ) : ℝ) ≤ ((2 * 2 ^ (2 * S) : ℕ) : ℝ) := Nat.cast_le.2 r₁
    push_cast at this; rwa [mul_comm 2 S, pow_mul] at this
  have r₂ : 2 * (2 ^ S) ^ 2 < ((q : ℝ) + 1) ^ 2 := by
    have : ((2 * 2 ^ (2 * S) : ℕ) : ℝ) < ((q.succ ^ 2 : ℕ) : ℝ) := Nat.cast_lt.2 r₂
    push_cast at this; rwa [mul_comm 2 S, pow_mul] at this
  have q₁ : (q : ℝ) ≤ 1.4142136 * 2 ^ S := by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have q₂ : 1.4142135 * 2 ^ S ≤ (q : ℝ) + 1 := by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  -- whichever exponent, the mantissa lies from √½ to √2
  have done : ∀ e : ℤ, 0.7071 ≤ (x : ℝ) / 2 ^ e → (x : ℝ) / 2 ^ e ≤ 1.41422 →
      |log x * 2 ^ ((S : ℕ) : ℤ) - ((logSeries S (toScale x (S - e)) + e * ln2Q S : ℤ) : ℝ)| ≤ ((15 + e.natAbs + 1 : ℕ) : ℝ) :=
    fun e a b => by
    have p : (0 : ℝ) < 2 ^ e := by positivity
    have t := toScale_err x (S - e)
    have sc : (x : ℝ) * 2 ^ ((S : ℤ) - e) = x / 2 ^ e * 2 ^ S := by rw [zpow_sub₀ (by norm_num), zpow_natCast]; field_simp
    rw [sc] at t
    have s := logSeries_err (by omega : 24 ≤ S) hS a b (t.trans (by norm_num))
    have l := ln2Q_err (W := S) (by omega)
    have lx : log x = log (x / 2 ^ e) + e * log 2 := by
      rw [log_div hx'.ne' p.ne', log_zpow]; ring
    have en : ((e.natAbs : ℕ) : ℝ) = |(e : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [zpow_natCast, lx]; push_cast; rw [en]
    generalize (logSeries S _ : ℝ) = v at *
    have g : (log (x / 2 ^ e) + e * log 2) * 2 ^ S - (v + e * (ln2Q S : ℝ))
        = -(v - log (x / 2 ^ e) * 2 ^ S) - e * (ln2Q S - log 2 * 2 ^ S) := by ring
    rw [g]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have : |(e : ℝ)| * |(ln2Q S : ℝ) - log 2 * 2 ^ S| ≤ |(e : ℝ)| * 1 := by gcongr
    linarith
  have t := abs_le.1 (toScale_err x (S - e₀))
  have p : (0 : ℝ) < 2 ^ e₀ := by positivity
  have sc : (x : ℝ) * 2 ^ ((S : ℤ) - e₀) = x / 2 ^ e₀ * 2 ^ S := by rw [zpow_sub₀ (by norm_num), zpow_natCast]; field_simp
  rw [sc] at t
  have two : (2 : ℝ) ^ (e₀ + 1) = 2 ^ e₀ * 2 := by rw [zpow_add₀ (by norm_num)]; norm_num
  have M₁ : 1 ≤ (x : ℝ) / 2 ^ e₀ := by rw [le_div_iff₀ p]; linarith
  have M₂ : (x : ℝ) / 2 ^ e₀ < 2 := by rw [div_lt_iff₀ p]; linarith
  split_ifs with h
  · have h' : (q : ℝ) + 1 ≤ toScale x (S - e₀) := by exact_mod_cast h
    have a : 1.41421 ≤ (x : ℝ) / 2 ^ e₀ := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc s₀
      linarith [t.2]
    have half : (x : ℝ) / 2 ^ (e₀ + 1) = x / 2 ^ e₀ / 2 := by rw [two]; field_simp
    exact done (e₀ + 1) (by rw [half]; linarith) (by rw [half]; linarith)
  · have h' : (toScale x (S - e₀) : ℝ) ≤ q := by exact_mod_cast not_lt.1 h
    refine done e₀ (by linarith) ?_
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc s₀
    linarith [t.1]

/-- The same of `log_exact` itself, and its error's size. -/
theorem logExact_spec {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 2 ^ 14) {x : ℚ} (hx : 0 < x) :
    |((logExact S x).1 : ℝ) - log x * 2 ^ S| ≤ (logExact S x).2 := by
  have h := logCore_holds (bits := 0) (W := S - 8) (by omega) (by simpa using by omega) hx
  have e : S - 8 + 8 + Nat.size 0 = S := by rw [Nat.size_zero]; omega
  unfold logCore Approx.Holds at h
  dsimp only at h
  rw [e, zpow_natCast] at h
  rwa [abs_sub_comm]

theorem logExact_error {bits : ℕ} {x : ℚ} (hx : 0 < x) (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) (S : ℕ) :
    (logExact S x).2 ≤ 17 + bits := by
  have l : Int.log 2 x ≤ bits := by
    have := (Int.zpow_log_le_self (b := 2) (by norm_num) hx)
    have : ((2 : ℝ) ^ Int.log 2 x) ≤ 2 ^ (bits : ℤ) := by
      have := (Rat.cast_le (K := ℝ)).2 this
      push_cast at this; exact this.trans x₂
    exact (zpow_le_zpow_iff_right₀ (by norm_num)).1 this
  have l' : -(bits : ℤ) ≤ Int.log 2 x + 1 := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) x
    have : (2 : ℝ) ^ (-(bits : ℤ)) < 2 ^ (Int.log 2 x + 1) := by
      have := (Rat.cast_lt (K := ℝ)).2 this
      push_cast at this; exact lt_of_le_of_lt x₁ this
    exact ((zpow_lt_zpow_iff_right₀ (by norm_num)).1 this).le
  unfold logExact; dsimp only
  split_ifs <;> omega

end Libq
