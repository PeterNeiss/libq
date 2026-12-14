module

public import Libq.Round
public import Libq.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.Nat.Size

/-!
# Fixed point, and π at any precision

The integer path's divisions, and `pi_q` and `two_over_pi_q` (include/q/math/detail/adaptive.hpp): π from Machin's
formula, within one unit of the last place at every precision.
-/

@[expose] public section

namespace Libq
open Finset Real

/-- A division that truncates (`mul_q`, `mul_unit`, `div_small`), and one to nearest (`nearest_div`, `round_shift`). -/
def truncDiv (n : ℤ) (d : ℕ) : ℤ := roundedDiv .trunc n d
def nearDiv (n : ℤ) (d : ℕ) : ℤ := roundedDiv .nearest n d

theorem truncDiv_err (n : ℤ) {d : ℕ} (hd : 0 < d) : |(truncDiv n d : ℝ) - n / d| ≤ 1 := by
  rw [truncDiv, roundedDiv_eq _ _ hd, round, abs_le]
  have h₁ := Int.floor_le ((n : ℝ) / d); have h₂ := Int.lt_floor_add_one ((n : ℝ) / d)
  have h₃ := Int.le_ceil ((n : ℝ) / d); have h₄ := Int.ceil_lt_add_one ((n : ℝ) / d)
  split_ifs <;> constructor <;> linarith

theorem truncDiv_nonneg {n : ℤ} (hn : 0 ≤ n) {d : ℕ} (hd : 0 < d) :
    0 ≤ truncDiv n d ∧ (truncDiv n d : ℝ) ≤ n / d := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  rw [truncDiv, roundedDiv_eq _ _ hd, round, ite_eq_left h₀]
  exact ⟨Int.floor_nonneg.2 h₀, Int.floor_le _⟩

theorem nearDiv_err (n : ℤ) {d : ℕ} (hd : 0 < d) : |(nearDiv n d : ℝ) - n / d| ≤ 1 / 2 := by
  rw [nearDiv, roundedDiv_eq _ _ hd, round, abs_le]
  have h₁ := Int.floor_le ((n : ℝ) / d + 1 / 2); have h₂ := Int.lt_floor_add_one ((n : ℝ) / d + 1 / 2)
  have h₃ := Int.le_ceil ((n : ℝ) / d - 1 / 2); have h₄ := Int.ceil_lt_add_one ((n : ℝ) / d - 1 / 2)
  split_ifs <;> constructor <;> linarith

/-! ## arctan's series -/

/-- The first `n` terms of the series of arctan. -/
noncomputable def atanSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1)

theorem atanSum_deriv (n : ℕ) (x : ℝ) : HasDerivAt (atanSum n) (∑ k ∈ range n, (-x ^ 2) ^ k) x := by
  unfold atanSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const (2 * (k : ℝ) + 1))
  convert h using 1
  have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [neg_pow, ← pow_mul]; push_cast
  field_simp

/-- A partial sum errs by at most the first term left out. -/
theorem atan_sub_atanSum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : |arctan x - atanSum n x| ≤ x ^ (2 * n + 1) / (2 * n + 1) := by
  have geo : ∀ y : ℝ, (1 + y ^ 2)⁻¹ - ∑ k ∈ range n, (-y ^ 2) ^ k = (-1) ^ n * (y ^ (2 * n) * (1 + y ^ 2)⁻¹) := fun y => by
    have h₀ : (1 + y ^ 2) ≠ 0 := by positivity
    have h := mul_neg_geom_sum (-y ^ 2) n
    have e : (∑ k ∈ range n, (-y ^ 2) ^ k) = (1 - (-y ^ 2) ^ n) * (1 + y ^ 2)⁻¹ := by
      rw [← h]; field_simp; ring
    rw [e, neg_pow, ← pow_mul]; ring
  have d₁ : ∀ y, HasDerivAt (fun y => (-1) ^ n * (arctan y - atanSum n y)) (y ^ (2 * n) * (1 + y ^ 2)⁻¹) y := fun y => by
    have h := ((hasDerivAt_arctan' y).sub (atanSum_deriv n y)).const_mul ((-1 : ℝ) ^ n)
    rw [geo, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul] at h
    exact h
  have z : atanSum n 0 = 0 := by simp [atanSum]
  have h₁ := nonneg_of_deriv (f := fun y => (-1) ^ n * (arctan y - atanSum n y)) (by simp [z]) d₁
    (fun y _ => by positivity) hx
  have d₂ : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (2 * n + 1) / (2 * n + 1) - (-1) ^ n * (arctan y - atanSum n y))
      (y ^ (2 * n) - y ^ (2 * n) * (1 + y ^ 2)⁻¹) y := fun y => by
    have h := ((hasDerivAt_pow (2 * n + 1) y).div_const (2 * (n : ℝ) + 1)).sub (d₁ y)
    convert h using 1
    have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  have h₂ := nonneg_of_deriv (f := fun y => y ^ (2 * n + 1) / (2 * n + 1) - (-1) ^ n * (arctan y - atanSum n y))
    (by simp [z]) d₂ (fun y _ => by
      have : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
      have : y ^ (2 * n) * (1 + y ^ 2)⁻¹ ≤ y ^ (2 * n) * 1 := by
        gcongr
      linarith) hx
  rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] at h₁ h₂ <;> rw [abs_le] <;> constructor <;> linarith

/-! ## π -/

/-- `inverse_series` for arctan(1/n) at scale `2^G`. The code's loop ends at the first power that truncates to 0, before
the `G/4 + 1` terms here; the rest are 0. -/
def atanInv (n G : ℕ) : ℤ := ∑ k ∈ range (G / 4 + 1), (-1) ^ k * ((2 ^ G / n ^ (2 * k + 1) / (2 * k + 1) : ℕ) : ℤ)

theorem atanInv_err {n : ℕ} (hn : 5 ≤ n) (G : ℕ) : |(atanInv n G : ℝ) - arctan (n : ℝ)⁻¹ * 2 ^ G| ≤ G / 4 + 2 := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set N := G / 4 + 1 with hN
  -- each term truncates once
  have terms : |(atanInv n G : ℝ) - atanSum N (n : ℝ)⁻¹ * 2 ^ G| ≤ N := by
    rw [atanInv, atanSum, sum_mul, Int.cast_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ range N, (1 : ℝ) := sum_le_sum fun k _ => ?_
      _ = N := by simp
    rw [Nat.div_div_eq_div_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    have e : (-1 : ℝ) ^ k * (n : ℝ)⁻¹ ^ (2 * k + 1) / (2 * k + 1) * 2 ^ G
        = (-1) ^ k * (2 ^ G / ((n ^ (2 * k + 1) * (2 * k + 1) : ℕ) : ℝ)) := by
      push_cast; rw [inv_pow]; field_simp
    rw [e, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have d₀ : (0 : ℝ) < ((n ^ (2 * k + 1) * (2 * k + 1) : ℕ) : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast (by positivity : 0 < n ^ (2 * k + 1) * (2 * k + 1))
    generalize n ^ (2 * k + 1) * (2 * k + 1) = d at *
    have h₁ := Nat.div_mul_le_self (2 ^ G) d
    have h₂ := Nat.lt_div_mul_add (a := 2 ^ G) (b := d) (by exact_mod_cast d₀)
    have h₁ : ((2 ^ G / d : ℕ) : ℝ) * d ≤ 2 ^ G := by exact_mod_cast h₁
    have h₂ : (2 : ℝ) ^ G < ((2 ^ G / d : ℕ) : ℝ) * d + d := by exact_mod_cast h₂
    have h₃ : (2 : ℝ) ^ G / d = ((2 : ℝ) ^ G / d) := rfl
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ d₀]; linarith
    · rw [sub_le_iff_le_add]
      have : ((2 ^ G / d : ℕ) : ℝ) ≤ 2 ^ G / d := by rw [le_div_iff₀ d₀]; exact h₁
      linarith
  -- and the terms left out are below one unit
  have rest : |arctan (n : ℝ)⁻¹ - atanSum N (n : ℝ)⁻¹| * 2 ^ G ≤ 1 := by
    have h := atan_sub_atanSum N (x := (n : ℝ)⁻¹) (by positivity)
    have p : (2 : ℝ) ^ G ≤ n ^ (2 * N + 1) := by
      calc (2 : ℝ) ^ G ≤ 2 ^ (2 * (2 * N + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 ^ (2 * N + 1) := by rw [pow_mul]; norm_num
        _ ≤ _ := by gcongr; exact_mod_cast (by omega : 4 ≤ n)
    have q : ((n : ℝ)⁻¹) ^ (2 * N + 1) / (2 * N + 1) ≤ ((n : ℝ) ^ (2 * N + 1))⁻¹ := by
      rw [inv_pow]
      exact div_le_self (by positivity) (by have : (0 : ℝ) ≤ N := by positivity
                                            linarith)
    calc _ ≤ ((n : ℝ) ^ (2 * N + 1))⁻¹ * n ^ (2 * N + 1) := by gcongr; exact h.trans q
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : (N : ℝ) ≤ G / 4 + 1 := by
    have : ((G / 4 : ℕ) : ℝ) ≤ G / 4 := Nat.cast_div_le
    rw [hN]; push_cast; linarith
  calc _ = |((atanInv n G : ℝ) - atanSum N (n : ℝ)⁻¹ * 2 ^ G) - (arctan (n : ℝ)⁻¹ - atanSum N (n : ℝ)⁻¹) * 2 ^ G| := by
        congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ N + 1 := by
      rw [abs_mul _ ((2 : ℝ) ^ G), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ G)]; exact add_le_add terms rest
    _ ≤ _ := by linarith

/-- `pi_q`: π at scale `2^W`, by Machin's formula with guard bits. -/
def piQ (W : ℕ) : ℤ :=
  let G := W + W.size + 8
  nearDiv (16 * atanInv 5 G - 4 * atanInv 239 G) (2 ^ (G - W))

/-- **π is within one unit** at every precision. -/
theorem piQ_err (W : ℕ) : |(piQ W : ℝ) - π * 2 ^ W| ≤ 1 := by
  unfold piQ
  dsimp only
  set G := W + W.size + 8 with hG
  have h₁ := atanInv_err (n := 5) le_rfl G
  have h₂ := atanInv_err (n := 239) (by norm_num) G
  have machin := four_mul_arctan_inv_5_sub_arctan_inv_239
  push_cast at h₁ h₂
  have hg : G - W = W.size + 8 := by omega
  rw [hg]
  have near := nearDiv_err (16 * atanInv 5 G - 4 * atanInv 239 G) (d := 2 ^ (W.size + 8)) (by positivity)
  set n := nearDiv (16 * atanInv 5 G - 4 * atanInv 239 G) (2 ^ (W.size + 8))
  push_cast at near
  set P : ℝ := 2 ^ (W.size + 8) with hP
  have P₀ : 0 < P := by positivity
  -- the guard bits cover the terms' truncations
  have guard : 5 * (G : ℝ) + 40 ≤ P / 2 := by
    have s₁ : W + 1 ≤ 2 ^ W.size := W.lt_size_self
    have s₂ : W.size + 1 ≤ 2 ^ W.size := Nat.lt_two_pow_self
    have : 5 * G + 40 ≤ 2 ^ W.size * 128 := by omega
    have : (5 * G + 40 : ℝ) ≤ 2 ^ W.size * 128 := by exact_mod_cast this
    rw [hP, pow_add]; norm_num; linarith
  have split : (2 : ℝ) ^ G = 2 ^ W * P := by rw [hP, ← pow_add]; congr 1
  have sum : |(16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) - π * 2 ^ G| ≤ P / 2 := by
    have e : (16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) - π * 2 ^ G
        = 16 * ((atanInv 5 G : ℝ) - arctan 5⁻¹ * 2 ^ G) - 4 * ((atanInv 239 G : ℝ) - arctan 239⁻¹ * 2 ^ G) := by
      have : π = 16 * arctan 5⁻¹ - 4 * arctan 239⁻¹ := by linarith
      rw [this]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have scaled : |(16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) / P - π * 2 ^ W| ≤ 1 / 2 := by
    have e : (16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) / P - π * 2 ^ W
        = ((16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) - π * 2 ^ G) / P := by rw [split]; field_simp
    rw [e, abs_div, abs_of_pos P₀, div_le_iff₀ P₀]; linarith
  calc |(n : ℝ) - π * 2 ^ W| = |((n : ℝ) - (16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) / P)
        + ((16 * (atanInv 5 G : ℝ) - 4 * atanInv 239 G) / P - π * 2 ^ W)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- `two_over_pi_q`. -/
def twoOverPiQ (T : ℕ) : ℤ := truncDiv (2 ^ (2 * T + 17)) (piQ (T + 16)).toNat

theorem twoOverPiQ_err (T : ℕ) : |(twoOverPiQ T : ℝ) - 2 / π * 2 ^ T| ≤ 1.1 := by
  have h := abs_le.1 (piQ_err (T + 16))
  have π₁ := pi_gt_three
  have π₀ := pi_pos
  have D₁ : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  rw [pow_add] at h
  set D : ℝ := 2 ^ T with hD
  have big : 3 * (D * 65536) - 1 ≤ (piQ (T + 16) : ℝ) := by nlinarith [h.1]
  have pos : (0 : ℝ) < (piQ (T + 16) : ℝ) := by linarith
  have pos' : 0 < piQ (T + 16) := by exact_mod_cast pos
  have cast : (((piQ (T + 16)).toNat : ℕ) : ℝ) = (piQ (T + 16) : ℝ) := by
    exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg pos'.le)
  have t := truncDiv_err (2 ^ (2 * T + 17)) (d := (piQ (T + 16)).toNat) (by omega)
  rw [cast] at t
  unfold twoOverPiQ
  have e : ((2 ^ (2 * T + 17) : ℤ) : ℝ) = 131072 * D ^ 2 := by
    push_cast; rw [pow_add, mul_comm 2 T, pow_mul]; norm_num; ring
  rw [e] at t
  set p : ℝ := (piQ (T + 16) : ℝ)
  have close : |131072 * D ^ 2 / p - 2 / π * D| ≤ 0.1 := by
    have e : 131072 * D ^ 2 / p - 2 / π * D = 2 * D * (π * (D * 2 ^ 16) - p) / (π * p) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * D), abs_of_pos (by positivity : 0 < π * p),
      div_le_iff₀ (by positivity)]
    have : |π * (D * 2 ^ 16) - p| ≤ 1 := abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
    calc 2 * D * |π * (D * 2 ^ 16) - p| ≤ 2 * D * 1 := by gcongr
      _ ≤ 0.1 * (3 * (3 * (D * 65536) - 1)) := by linarith
      _ ≤ 0.1 * (π * p) := by gcongr; linarith
  calc _ = |((truncDiv (2 ^ (2 * T + 17)) (piQ (T + 16)).toNat : ℝ) - 131072 * D ^ 2 / p)
        + (131072 * D ^ 2 / p - 2 / π * D)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

end Libq
