module

public import Libq.Exp
public import Libq.LogKernel

/-!
# log of the integer path

`log_core` (include/q/math/detail/cores.hpp) with `log_exact`, `log_series` and `log_table` (adaptive.hpp): its result is
within the error that it states. The table has 16 guard bits at every precision, so this holds up to 2^14 bits.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- The powers of `odd_series`: `z^(2k+1)` at scale `2^T`, each step truncated. -/
def oddPower (z z2 : ℤ) (T : ℕ) : ℕ → ℤ
  | 0 => |z|
  | k + 1 => truncDiv (oddPower z z2 T k * z2) (2 ^ T)

/-- `odd_series<+1>`; the terms past the code's loop are 0. -/
def oddSeries (z z2 : ℤ) (T : ℕ) : ℤ :=
  let s := ∑ k ∈ range (T / 4 + 1), truncDiv (oddPower z z2 T k) (2 * k + 1)
  if z < 0 then -s else s

/-- `log_table`: ln(j/32) and 32/j. -/
def tableLog (S j : ℕ) : ℤ :=
  let T := S + 16
  let z := truncDiv (((j : ℤ) - 32) * 2 ^ T) (j + 32)
  nearDiv (2 * oddSeries z (truncDiv (z * z) (2 ^ T)) T) (2 ^ 16)
def tableInv (S j : ℕ) : ℤ := nearDiv (truncDiv (32 * 2 ^ (S + 16)) j) (2 ^ 16)

/-- `series_terms` for ln(1 + u): the first term left out, `0.025^(n+2) / (n+2)`, is below `2^-(S+3)`. -/
def logLastTerm (S n : ℕ) : Prop := (1 / 40 : ℚ) ^ (n + 2) / ((n + 2 : ℕ) : ℚ) < 1 / 2 ^ (S + 3)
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

theorem oddPower_err {T : ℕ} {z z2 : ℤ} {y : ℝ} (hy₀ : 0 ≤ y) (hy : y ≤ 0.19) (h₁ : |(|z| : ℤ) - y * 2 ^ T| ≤ (1 : ℝ))
    (h₂ : |(z2 : ℝ) - y ^ 2 * 2 ^ T| ≤ 2) (hT : 24 ≤ T) (k : ℕ) : |(oddPower z z2 T k : ℝ) - y ^ (2 * k + 1) * 2 ^ T| ≤ 1.6 := by
  have s₁ : (16777216 : ℝ) ≤ 2 ^ T := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hT
  have s₀ : (0 : ℝ) < 2 ^ T := by linarith
  induction k with
  | zero => simp only [oddPower, mul_zero, zero_add, pow_one]; linarith
  | succ k ih =>
    have t := truncDiv_err (oddPower z z2 T k * z2) (d := 2 ^ T) (by positivity)
    rw [oddPower]
    push_cast at t
    generalize (oddPower z z2 T k : ℝ) = p at *
    generalize (truncDiv _ _ : ℝ) = c at *
    set Y := y ^ (2 * k + 1) with hY
    have Y₀ : 0 ≤ Y := by positivity
    have Y₁ : Y ≤ 0.19 := by
      calc Y ≤ y ^ 1 := pow_le_pow_of_le_one hy₀ (by linarith) (by omega)
        _ ≤ _ := by rw [pow_one]; exact hy
    have y₂ : y ^ 2 ≤ 0.0361 := by
      calc y ^ 2 ≤ 0.19 ^ 2 := by gcongr
        _ = _ := by norm_num
    have z₂ : |(z2 : ℝ)| ≤ 0.0362 * 2 ^ T := by
      calc |(z2 : ℝ)| = |(z2 - y ^ 2 * 2 ^ T) + y ^ 2 * 2 ^ T| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 + 0.0361 * 2 ^ T := by rw [abs_of_nonneg (by positivity : 0 ≤ y ^ 2 * 2 ^ T)]; gcongr
        _ ≤ _ := by linarith
    have m : |p * z2 / 2 ^ T - y ^ (2 * (k + 1) + 1) * 2 ^ T| ≤ 0.5 := by
      have e : p * z2 / 2 ^ T - y ^ (2 * (k + 1) + 1) * 2 ^ T
          = ((p - Y * 2 ^ T) * z2 + Y * 2 ^ T * (z2 - y ^ 2 * 2 ^ T)) / 2 ^ T := by rw [hY]; field_simp; ring
      rw [e, abs_div, abs_of_pos s₀, div_le_iff₀ s₀]
      calc _ ≤ |(p - Y * 2 ^ T) * z2| + |Y * 2 ^ T * (z2 - y ^ 2 * 2 ^ T)| := abs_add_le _ _
        _ ≤ 1.6 * (0.0362 * 2 ^ T) + 0.19 * 2 ^ T * 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Y * 2 ^ T)]; gcongr
        _ ≤ _ := by linarith
    calc _ = |(c - p * z2 / 2 ^ T) + (p * z2 / 2 ^ T - y ^ (2 * (k + 1) + 1) * 2 ^ T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

/-- The table's ln(j/32) is within a unit. -/
theorem tableLog_err {S j : ℕ} (hS : 8 ≤ S) (hS' : S ≤ 2 ^ 14) (h₁ : 22 ≤ j) (h₂ : j ≤ 46) :
    |(tableLog S j : ℝ) - log (j / 32) * 2 ^ S| ≤ 1 := by
  have j₁ : (22 : ℝ) ≤ j := by exact_mod_cast h₁
  have j₂ : (j : ℝ) ≤ 46 := by exact_mod_cast h₂
  unfold tableLog
  dsimp only
  set T := S + 16 with hT
  have s₁ : (16777216 : ℝ) ≤ 2 ^ T := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have s₀ : (0 : ℝ) < 2 ^ T := by linarith
  set w : ℝ := ((j : ℝ) - 32) / (j + 32) with hw
  have wj : w * (j + 32) = j - 32 := by rw [hw]; field_simp
  have w₁ : |w| ≤ 0.186 := by rw [abs_le]; constructor <;> nlinarith
  have lj : log ((1 + w) / (1 - w)) = log (j / 32) := by
    congr 1
    have : 1 - w ≠ 0 := by have := (abs_le.1 w₁).2; linarith
    rw [div_eq_div_iff this (by norm_num)]; linarith
  have zt : ∀ n : ℤ, n = ((j : ℤ) - 32) * 2 ^ T → (n : ℝ) / ((j + 32 : ℕ) : ℝ) = w * 2 ^ T := fun n hn => by
    rw [hn, hw]; push_cast; ring
  have z₁ := truncDiv_err (((j : ℤ) - 32) * 2 ^ T) (d := j + 32) (by omega)
  rw [zt _ rfl] at z₁
  -- the truncation keeps the sign
  have sign : |((|truncDiv (((j : ℤ) - 32) * 2 ^ T) (j + 32)| : ℤ) : ℝ) - |w| * 2 ^ T| ≤ 1 := by
    have : |w| * 2 ^ T = |w * 2 ^ T| := by rw [abs_mul, abs_of_pos s₀]
    rw [Int.cast_abs, this]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans z₁
  have neg : truncDiv (((j : ℤ) - 32) * 2 ^ T) (j + 32) < 0 ↔ w < 0 := by
    constructor <;> intro h
    · by_contra hc
      push Not at hc
      have : (0 : ℝ) ≤ j - 32 := by rw [← wj]; positivity
      have : (32 : ℤ) ≤ j := by exact_mod_cast (by linarith : (32 : ℝ) ≤ j)
      have : (0 : ℤ) ≤ ((j : ℤ) - 32) * 2 ^ T := mul_nonneg (by omega) (by positivity)
      exact absurd h (not_lt.2 (truncDiv_nonneg this (d := j + 32) (by omega)).1)
    · have : (j : ℝ) < 32 := by nlinarith
      have : j < 32 := by exact_mod_cast this
      have : (j : ℝ) ≤ 31 := by exact_mod_cast (by omega : j ≤ 31)
      have : w ≤ -0.015 := by nlinarith
      have : (truncDiv (((j : ℤ) - 32) * 2 ^ T) (j + 32) : ℝ) < 0 := by
        have := (abs_le.1 z₁).2
        nlinarith
      exact_mod_cast this
  set z := truncDiv (((j : ℤ) - 32) * 2 ^ T) (j + 32)
  have z₂ : |(truncDiv (z * z) (2 ^ T) : ℝ) - |w| ^ 2 * 2 ^ T| ≤ 2 := by
    have h := truncDiv_err (z * z) (d := 2 ^ T) (by positivity)
    push_cast at h
    have e : (z : ℝ) * z / 2 ^ T - |w| ^ 2 * 2 ^ T = (z - w * 2 ^ T) * (z + w * 2 ^ T) / 2 ^ T := by rw [sq_abs]; field_simp; ring
    have : |(z : ℝ) * z / 2 ^ T - |w| ^ 2 * 2 ^ T| ≤ 0.5 := by
      rw [e, abs_div, abs_of_pos s₀, div_le_iff₀ s₀, abs_mul]
      have : |(z : ℝ) + w * 2 ^ T| ≤ 1 + 2 * (0.186 * 2 ^ T) := by
        calc _ = |(z - w * 2 ^ T) + 2 * (w * 2 ^ T)| := by congr 1; ring
          _ ≤ |(z : ℝ) - w * 2 ^ T| + |2 * (w * 2 ^ T)| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_mul, abs_two, abs_of_pos s₀]; gcongr
      exact (mul_le_mul z₁ this (abs_nonneg _) (by norm_num)).trans (by linarith)
    calc _ = |((truncDiv (z * z) (2 ^ T) : ℝ) - z * z / 2 ^ T) + (z * z / 2 ^ T - |w| ^ 2 * 2 ^ T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  set z2 := truncDiv (z * z) (2 ^ T)
  -- the sum: each power within 1.6, each division within 1
  set N := T / 4 + 1 with hN
  set s := ∑ k ∈ range N, truncDiv (oddPower z z2 T k) (2 * k + 1) with hs
  have terms : |(s : ℝ) - atanhSum N |w| * 2 ^ T| ≤ N * 2.6 := by
    rw [hs, atanhSum, sum_mul, Int.cast_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ range N, (2.6 : ℝ) := sum_le_sum fun k _ => ?_
      _ = _ := by simp
    have a := oddPower_err (abs_nonneg w) (by linarith) sign z₂ (by omega) k
    have t := truncDiv_err (oddPower z z2 T k) (d := 2 * k + 1) (by omega)
    have d₁ : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    generalize ((2 * k + 1 : ℕ) : ℝ) = d at *
    set c := truncDiv (oddPower z z2 T k) (2 * k + 1)
    generalize (oddPower z z2 T k : ℝ) = p at *
    have b : |p / d - |w| ^ (2 * k + 1) / d * 2 ^ T| ≤ 1.6 := by
      rw [show p / d - |w| ^ (2 * k + 1) / d * 2 ^ T = (p - |w| ^ (2 * k + 1) * 2 ^ T) / d by field_simp, abs_div,
        abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith)]
      linarith
    calc _ = |(c - p / d) + (p / d - |w| ^ (2 * k + 1) / d * 2 ^ T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have rest := log_sub_atanhSum N (x := |w|) (by rw [abs_abs]; linarith)
  rw [abs_abs] at rest
  have cut : 2 * |w| ^ (2 * N + 1) / (1 - |w|) * 2 ^ T ≤ 1 := by
    have p : |w| ^ (2 * N + 1) * 2 ^ T ≤ 0.186 := by
      have q : |w| ^ (2 * N) ≤ (1 / 4 : ℝ) ^ (2 * N) := by gcongr; linarith
      have r : (1 / 4 : ℝ) ^ (2 * N) * 2 ^ T ≤ 1 := by
        rw [pow_mul, one_div, inv_pow, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
        calc (2 : ℝ) ^ T ≤ 2 ^ (4 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = _ := by rw [pow_mul]; norm_num
      calc _ = |w| * (|w| ^ (2 * N) * 2 ^ T) := by rw [pow_succ]; ring
        _ ≤ 0.186 * ((1 / 4 : ℝ) ^ (2 * N) * 2 ^ T) := by gcongr
        _ ≤ 0.186 * 1 := by gcongr
        _ = _ := by norm_num
    rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
  have all : |2 * (s : ℝ) - log ((1 + |w|) / (1 - |w|)) * 2 ^ T| ≤ 2 * (N * 2.6) + 1 := by
    calc _ = |2 * ((s : ℝ) - atanhSum N |w| * 2 ^ T) - (log ((1 + |w|) / (1 - |w|)) - 2 * atanhSum N |w|) * 2 ^ T| := by
          congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul _ ((2 : ℝ) ^ T), abs_two, abs_of_pos s₀]
        exact add_le_add (by linarith) ((mul_le_mul_of_nonneg_right rest s₀.le).trans cut)
  have flip : log ((1 + |w|) / (1 - |w|)) = if w < 0 then -log (j / 32) else log (j / 32) := by
    have b := abs_le.1 w₁
    split_ifs with h
    · rw [abs_of_neg h, ← lj, ← log_inv]; congr 1; rw [inv_div]; ring
    · rw [abs_of_nonneg (not_lt.1 h), lj]
  -- with its sign, and rounded from 16 guard bits
  have signed : |2 * ((if z < 0 then -s else s : ℤ) : ℝ) - log (j / 32) * 2 ^ T| ≤ 2 * (N * 2.6) + 1 := by
    rw [flip] at all
    by_cases h : w < 0
    · rw [ite_eq_left (neg.2 h)]
      rw [ite_eq_left h] at all
      rw [← abs_neg]; convert all using 2; push_cast; ring
    · rw [ite_eq_right (fun h' => h (neg.1 h'))]
      rwa [ite_eq_right h] at all
  have near := nearDiv_err (2 * (if z < 0 then -s else s)) (d := 2 ^ 16) (by norm_num)
  unfold oddSeries
  dsimp only
  rw [← hs]
  set r := nearDiv (2 * (if z < 0 then -s else s)) (2 ^ 16)
  have N₁ : (N : ℝ) ≤ 4101 := by exact_mod_cast (by omega : N ≤ 4101)
  rw [Int.cast_mul] at near
  generalize ((if z < 0 then -s else s : ℤ) : ℝ) = o at *
  push_cast at near
  have split : (2 : ℝ) ^ T = 2 ^ S * 65536 := by rw [hT, pow_add]; norm_num
  rw [split] at signed
  have c : |2 * o / 65536 - log (j / 32) * 2 ^ S| ≤ 0.33 := by
    rw [show 2 * o / 65536 - log (j / 32) * 2 ^ S = (2 * o - log (j / 32) * (2 ^ S * 65536)) / 65536 by field_simp,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 65536), div_le_iff₀ (by norm_num)]
    linarith
  norm_num at near
  calc _ = |((r : ℝ) - 2 * o / 65536) + (2 * o / 65536 - log (j / 32) * 2 ^ S)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

theorem tableInv_err {S j : ℕ} (h₁ : 22 ≤ j) : |(tableInv S j : ℝ) - 32 / j * 2 ^ S| ≤ 0.51 := by
  have j₁ : (22 : ℝ) ≤ j := by exact_mod_cast h₁
  have a := truncDiv_err (32 * 2 ^ (S + 16)) (d := j) (by omega)
  have b := nearDiv_err (truncDiv (32 * 2 ^ (S + 16)) j) (d := 2 ^ 16) (by norm_num)
  unfold tableInv
  set r := nearDiv (truncDiv (32 * 2 ^ (S + 16)) j) (2 ^ 16)
  set t := truncDiv (32 * 2 ^ (S + 16)) j
  push_cast at a b
  have e : (32 : ℝ) * 2 ^ (S + 16) / j = 32 / j * 2 ^ S * 65536 := by rw [pow_add]; norm_num; ring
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
      _ < 1 / 2 ^ (S + 3) := by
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
      have : (((1 / 40 : ℚ) ^ (n + 2) / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) := Rat.cast_lt.2 last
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
  have tl := tableLog_err (S := S) (by omega) hS' j₁ j₂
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

end Libq
