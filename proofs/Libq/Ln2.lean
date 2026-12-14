module

public import Libq.Pi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# ln 2 at any precision

`ln2_q` and `log2e_q` (include/q/math/detail/adaptive.hpp), from 2·atanh(1/3), within one unit at every precision; and
the two doubles of the kernels' reduction.
-/

@[expose] public section

namespace Libq
open Finset Real

/-- The first `n` terms of the series of atanh. -/
def atanhSum {α : Type} [Field α] (n : ℕ) (x : α) : α := ∑ k ∈ range n, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : α)

/-- ln((1+x)/(1−x)) against twice a partial sum. -/
theorem log_sub_atanhSum (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    |log ((1 + x) / (1 - x)) - 2 * atanhSum n x| ≤ 2 * |x| ^ (2 * n + 1) / (1 - |x|) := by
  obtain ⟨a, b⟩ := abs_lt.1 hx
  have h₁ := abs_log_sub_add_sum_range_le hx (2 * n)
  have h₂ := abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg]) (2 * n)
  rw [abs_neg, sub_neg_eq_add] at h₂
  have e : 2 * atanhSum n x = (∑ i ∈ range (2 * n), x ^ (i + 1) / (i + 1)) - ∑ i ∈ range (2 * n), (-x) ^ (i + 1) / (i + 1) := by
    induction n with
    | zero => simp [atanhSum]
    | succ n ih =>
      have ih := ih (abs_log_sub_add_sum_range_le hx (2 * n))
        (by have := abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg]) (2 * n)
            rwa [abs_neg, sub_neg_eq_add] at this)
      rw [atanhSum, sum_range_succ, ← atanhSum, mul_add, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        sum_range_succ _ (2 * n + 1), sum_range_succ _ (2 * n), sum_range_succ _ (2 * n + 1), sum_range_succ _ (2 * n),
        Odd.neg_pow ⟨n, rfl⟩, Even.neg_pow ⟨n + 1, by ring⟩]
      push_cast; ring
  rw [log_div (by linarith) (by linarith), e]
  calc _ = |(∑ i ∈ range (2 * n), (-x) ^ (i + 1) / (i + 1) + log (1 + x))
        - (∑ i ∈ range (2 * n), x ^ (i + 1) / (i + 1) + log (1 - x))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := (add_le_add h₂ h₁).trans (le_of_eq (by ring))

/-- `ln2_hi` and `ln2_lo` (math/detail/fp.hpp). -/
def ln2Hi : ℚ := 0x162e42fee / 2 ^ 33
def ln2Lo : ℚ := 0x1a39ef35793c76 / 2 ^ 85

/-- `ln2_res`: together they miss ln 2 by at most 2^-86. -/
theorem log_two_near : |log 2 - (ln2Hi + ln2Lo : ℚ)| ≤ 2 ^ (-86 : ℤ) := by
  have h := log_sub_atanhSum 40 (x := 1 / 3) (by rw [abs_of_pos] <;> norm_num)
  have e : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  have c : (atanhSum 40 (1 / 3 : ℝ)) = ((atanhSum 40 (1 / 3 : ℚ) : ℚ) : ℝ) := by
    unfold atanhSum; push_cast; rfl
  rw [e, c, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have r : |2 * atanhSum 40 (1 / 3 : ℚ) - (ln2Hi + ln2Lo)| ≤ 1 / 2 ^ 86 - 1 / 2 ^ 120 := by decide +kernel
  have r' : |((2 * atanhSum 40 (1 / 3 : ℚ) - (ln2Hi + ln2Lo) : ℚ) : ℝ)| ≤ ((1 / 2 ^ 86 - 1 / 2 ^ 120 : ℚ) : ℝ) := by
    exact_mod_cast r
  have t : (2 : ℝ) * (1 / 3) ^ (2 * 40 + 1) / (1 - 1 / 3) ≤ 1 / 2 ^ 120 := by norm_num
  have z : (2 : ℝ) ^ (-86 : ℤ) = 1 / 2 ^ 86 := by norm_num
  rw [z]
  calc _ = |(log 2 - 2 * ((atanhSum 40 (1 / 3 : ℚ) : ℚ) : ℝ))
        + ((2 * atanhSum 40 (1 / 3 : ℚ) - (ln2Hi + ln2Lo) : ℚ) : ℝ)| := by congr 1; push_cast; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / 2 ^ 120 + (1 / 2 ^ 86 - 1 / 2 ^ 120) := add_le_add (h.trans t) (by push_cast at r' ⊢; exact r')
    _ = _ := by ring

/-- `inverse_series` for atanh(1/n) at scale `2^G`; the terms past the code's loop are 0. -/
def atanhInv (n G : ℕ) : ℤ := ∑ k ∈ range (G / 2 + 1), ((2 ^ G / n ^ (2 * k + 1) / (2 * k + 1) : ℕ) : ℤ)

theorem atanhInv_err {n : ℕ} (hn : 3 ≤ n) (G : ℕ) :
    |2 * (atanhInv n G : ℝ) - log ((1 + 1 / n) / (1 - 1 / n)) * 2 ^ G| ≤ G + 5 := by
  have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have x₁ : (1 : ℝ) / n ≤ 1 / 3 := by gcongr
  have x₀ : (0 : ℝ) < 1 / n := by positivity
  set N := G / 2 + 1 with hN
  have terms : |(atanhInv n G : ℝ) - atanhSum N (1 / n : ℝ) * 2 ^ G| ≤ N := by
    rw [atanhInv, atanhSum, sum_mul, Int.cast_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ range N, (1 : ℝ) := sum_le_sum fun k _ => ?_
      _ = N := by simp
    rw [Nat.div_div_eq_div_mul, Int.cast_natCast]
    have d : 0 < n ^ (2 * k + 1) * (2 * k + 1) := by have : 0 < n := by omega
                                                     positivity
    have e : (1 / n : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) * 2 ^ G
        = 2 ^ G / ((n ^ (2 * k + 1) * (2 * k + 1) : ℕ) : ℝ) := by push_cast; rw [one_div, inv_pow]; field_simp
    rw [e]
    have d₀ : (0 : ℝ) < ((n ^ (2 * k + 1) * (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast d
    generalize n ^ (2 * k + 1) * (2 * k + 1) = m at *
    have h₁ : ((2 ^ G / m : ℕ) : ℝ) * m ≤ 2 ^ G := by exact_mod_cast Nat.div_mul_le_self (2 ^ G) m
    have h₂ : (2 : ℝ) ^ G < ((2 ^ G / m : ℕ) : ℝ) * m + m := by
      exact_mod_cast Nat.lt_div_mul_add (a := 2 ^ G) (b := m) (by omega)
    have h₃ : ((2 ^ G / m : ℕ) : ℝ) ≤ 2 ^ G / m := by rw [le_div_iff₀ d₀]; exact h₁
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ d₀]; linarith
    · linarith
  have rest := log_sub_atanhSum N (x := 1 / n) (by rw [abs_of_pos x₀]; linarith)
  have small : 2 * |(1 : ℝ) / n| ^ (2 * N + 1) / (1 - |(1 : ℝ) / n|) * 2 ^ G ≤ 1 := by
    rw [abs_of_pos x₀]
    have p : (2 : ℝ) ^ G * 4 ≤ n ^ (2 * N + 1) := by
      calc (2 : ℝ) ^ G * 4 = 2 ^ (G + 2) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ (2 * N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := by gcongr; linarith
    have q : (1 / n : ℝ) ^ (2 * N + 1) * n ^ (2 * N + 1) = 1 := by rw [← mul_pow]; field_simp; simp
    have q₀ : 0 < (1 / n : ℝ) ^ (2 * N + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_one (by linarith)]
    have : (1 / n : ℝ) ^ (2 * N + 1) * (2 ^ G * 4) ≤ 1 := by
      calc _ ≤ (1 / n : ℝ) ^ (2 * N + 1) * n ^ (2 * N + 1) := by gcongr
        _ = 1 := q
    linarith
  have hN' : (N : ℝ) ≤ G / 2 + 1 := by
    have : ((G / 2 : ℕ) : ℝ) ≤ G / 2 := Nat.cast_div_le
    rw [hN]; push_cast; linarith
  calc _ = |2 * ((atanhInv n G : ℝ) - atanhSum N (1 / n : ℝ) * 2 ^ G)
        - (log ((1 + 1 / n) / (1 - 1 / n)) - 2 * atanhSum N (1 / n : ℝ)) * 2 ^ G| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ 2 * N + 1 := by
      rw [abs_mul, abs_mul _ ((2 : ℝ) ^ G), abs_two, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ G)]
      exact add_le_add (by linarith) ((mul_le_mul_of_nonneg_right rest (by positivity)).trans small)
    _ ≤ _ := by linarith

/-- `ln2_q`. -/
def ln2Q (W : ℕ) : ℤ := nearDiv (2 * atanhInv 3 (W + W.size + 4)) (2 ^ (W.size + 4))

theorem ln2Q_err {W : ℕ} (hW : 1 ≤ W) : |(ln2Q W : ℝ) - log 2 * 2 ^ W| ≤ 1 := by
  have h := atanhInv_err (n := 3) le_rfl (W + W.size + 4)
  rw [show ((1 : ℝ) + 1 / (3 : ℕ)) / (1 - 1 / (3 : ℕ)) = 2 by norm_num] at h
  have near := nearDiv_err (2 * atanhInv 3 (W + W.size + 4)) (d := 2 ^ (W.size + 4)) (by positivity)
  unfold ln2Q
  set n := nearDiv (2 * atanhInv 3 (W + W.size + 4)) (2 ^ (W.size + 4))
  push_cast at near h
  set P : ℝ := 2 ^ (W.size + 4) with hP
  have P₀ : 0 < P := by positivity
  have guard : (W : ℝ) + W.size + 4 + 5 ≤ P / 2 := by
    have s₁ : W + 1 ≤ 2 ^ W.size := W.lt_size_self
    have s₂ : W.size + 1 ≤ 2 ^ W.size := Nat.lt_two_pow_self
    have : W + W.size + 9 ≤ 2 ^ W.size * 8 := by omega
    have : (W + W.size + 9 : ℝ) ≤ 2 ^ W.size * 8 := by exact_mod_cast this
    rw [hP, pow_add]; norm_num; linarith
  have split : (2 : ℝ) ^ (W + W.size + 4) = 2 ^ W * P := by rw [hP, ← pow_add]; congr 1
  rw [split] at h
  have scaled : |2 * (atanhInv 3 (W + W.size + 4) : ℝ) / P - log 2 * 2 ^ W| ≤ 1 / 2 := by
    have e : 2 * (atanhInv 3 (W + W.size + 4) : ℝ) / P - log 2 * 2 ^ W
        = (2 * (atanhInv 3 (W + W.size + 4) : ℝ) - log 2 * (2 ^ W * P)) / P := by field_simp
    rw [e, abs_div, abs_of_pos P₀, div_le_iff₀ P₀]; linarith
  calc |(n : ℝ) - log 2 * 2 ^ W| = |((n : ℝ) - 2 * (atanhInv 3 (W + W.size + 4) : ℝ) / P)
        + (2 * (atanhInv 3 (W + W.size + 4) : ℝ) / P - log 2 * 2 ^ W)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- `log2e_q`. -/
def log2eQ (S : ℕ) : ℤ := truncDiv (2 ^ (2 * S + 16)) (ln2Q (S + 16)).toNat

theorem log2eQ_err (S : ℕ) : |(log2eQ S : ℝ) - 1 / log 2 * 2 ^ S| ≤ 1.1 := by
  have h := abs_le.1 (ln2Q_err (W := S + 16) (by omega))
  have l₁ := log_two_gt_d9
  have l₀ : 0 < log 2 := by linarith
  have D₁ : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
  rw [pow_add] at h
  set D : ℝ := 2 ^ S with hD
  have big : 0.69 * (D * 65536) - 1 ≤ (ln2Q (S + 16) : ℝ) := by nlinarith [h.1]
  have pos : (0 : ℝ) < (ln2Q (S + 16) : ℝ) := by linarith
  have pos' : 0 < ln2Q (S + 16) := by exact_mod_cast pos
  have cast : (((ln2Q (S + 16)).toNat : ℕ) : ℝ) = (ln2Q (S + 16) : ℝ) := by
    exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg pos'.le)
  have t := truncDiv_err (2 ^ (2 * S + 16)) (d := (ln2Q (S + 16)).toNat) (by omega)
  rw [cast] at t
  unfold log2eQ
  have e : ((2 ^ (2 * S + 16) : ℤ) : ℝ) = 65536 * D ^ 2 := by
    push_cast; rw [pow_add, mul_comm 2 S, pow_mul]; norm_num; ring
  rw [e] at t
  set p : ℝ := (ln2Q (S + 16) : ℝ)
  have close : |65536 * D ^ 2 / p - 1 / log 2 * D| ≤ 0.1 := by
    have e : 65536 * D ^ 2 / p - 1 / log 2 * D = D * (log 2 * (D * 2 ^ 16) - p) / (log 2 * p) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < D), abs_of_pos (by positivity : 0 < log 2 * p),
      div_le_iff₀ (by positivity)]
    have : |log 2 * (D * 2 ^ 16) - p| ≤ 1 := abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
    calc D * |log 2 * (D * 2 ^ 16) - p| ≤ D * 1 := by gcongr
      _ ≤ 0.1 * (0.69 * (0.69 * (D * 65536) - 1)) := by linarith
      _ ≤ _ := by gcongr <;> linarith
  calc _ = |((truncDiv (2 ^ (2 * S + 16)) (ln2Q (S + 16)).toNat : ℝ) - 65536 * D ^ 2 / p)
        + (65536 * D ^ 2 / p - 1 / log 2 * D)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

end Libq
