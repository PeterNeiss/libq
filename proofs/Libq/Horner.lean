module

public import Libq.Float
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.GCongr

/-!
# Horner's rule and its error

`horner` and `horner_error` (include/q/math/detail/fp.hpp): the polynomial `Σ a_k z^k` from its highest coefficient down,
one fma per step, and a bound of its error that is computed along the same steps, in exact rationals.
-/

@[expose] public section

namespace Libq
open Finset

/-- `horner`: `Σ_{i<n} c (j + i) · z^i`, each step rounded once. -/
def Machine.horner {α : Type} [Field α] (b : Machine α) (c : ℕ → α) (z : α) : ℕ → ℕ → α
  | 0, _ => 0
  | 1, j => c j
  | n + 2, j => b.rnd (b.horner c z (n + 1) (j + 1) * z + c j)

/-- The same without rounding. -/
def polyFrom {α : Type} [Field α] (a : ℕ → α) (z : α) : ℕ → ℕ → α
  | 0, _ => 0
  | n + 1, j => polyFrom a z n (j + 1) * z + a j

theorem polyFrom_eq (a : ℕ → ℝ) (z : ℝ) (n j : ℕ) : polyFrom a z n j = ∑ i ∈ range n, a (j + i) * z ^ i := by
  induction n generalizing j with
  | zero => simp [polyFrom]
  | succ n ih =>
    rw [polyFrom, ih, sum_range_succ', sum_mul]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by ring, pow_succ]; ring
    · simp

/-- `U` as a rational. -/
def u : ℚ := 1 / 2 ^ 53
theorem u_cast : ((u : ℚ) : ℝ) = U := by rw [U_val, u]; norm_num

/-- `horner_error`: bounds of the polynomial's magnitude and of the computed value's error for `|z| ≤ Z`, where the code
has `z` within `Dz·Z`, and coefficient `k` within `e k` of itself. The last term covers the subnormal range. -/
def hornerBound (a e : ℕ → ℚ) (Z Dz : ℚ) : ℕ → ℕ → ℚ × ℚ
  | 0, _ => (0, 0)
  | 1, j => (|a j|, |a j| * e j)
  | n + 2, j =>
    let r := hornerBound a e Z Dz (n + 1) (j + 1)
    let P := r.1 * Z + |a j|
    let E := r.2 * Z * (1 + Dz) + r.1 * Z * Dz + |a j| * e j
    (P, E + u * (P + E) + 1 / 2 ^ 200)

theorem η_le_tiny : η ≤ ((1 / 2 ^ 200 : ℚ) : ℝ) := by
  have : ((1 / 2 ^ 200 : ℚ) : ℝ) = 2 ^ (-200 : ℤ) := by norm_num
  rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem hornerBound_nonneg (a e : ℕ → ℚ) {Z Dz : ℚ} (hZ : 0 ≤ Z) (hD : 0 ≤ Dz) (he : ∀ k, 0 ≤ e k) (n j : ℕ) :
    0 ≤ (hornerBound a e Z Dz n j).1 ∧ 0 ≤ (hornerBound a e Z Dz n j).2 := by
  have hu : (0 : ℚ) ≤ u := by unfold u; norm_num
  induction n generalizing j with
  | zero => simp [hornerBound]
  | succ n ih =>
    cases n with
    | zero => exact ⟨abs_nonneg _, mul_nonneg (abs_nonneg _) (he j)⟩
    | succ n =>
      obtain ⟨h₁, h₂⟩ := ih (j + 1)
      have := he j
      simp only [hornerBound]
      constructor <;> positivity

/-- **Horner's error**: the computed value lies within the bound of the exact polynomial at the exact argument. -/
theorem horner_err (b : Build) {c : ℕ → ℝ} {a e : ℕ → ℚ} {Z Dz : ℚ} (hZ : 0 ≤ Z) (hD : 0 ≤ Dz) (he : ∀ k, 0 ≤ e k)
    {z z' : ℝ} (hz : |z| ≤ Z) (hz' : |z' - z| ≤ Dz * Z) (n j : ℕ)
    (hc : ∀ i < n, |c (j + i) - a (j + i)| ≤ e (j + i) * |(a (j + i) : ℝ)|) :
    |polyFrom (fun k => (a k : ℝ)) z n j| ≤ ((hornerBound a e Z Dz n j).1 : ℚ)
      ∧ |b.horner c z' n j - polyFrom (fun k => (a k : ℝ)) z n j| ≤ ((hornerBound a e Z Dz n j).2 : ℚ) := by
  induction n generalizing j with
  | zero => simp [Machine.horner, polyFrom, hornerBound]
  | succ n ih =>
    cases n with
    | zero =>
      have := hc 0 (by norm_num)
      simp only [add_zero] at this
      simp only [Machine.horner, polyFrom, hornerBound, zero_mul, zero_add]
      push_cast
      exact ⟨le_rfl, by linarith⟩
    | succ n =>
      obtain ⟨p₁, p₂⟩ := ih (j + 1) fun i hi => by
        have := hc (i + 1) (by omega)
        rwa [show j + (i + 1) = j + 1 + i by ring] at this
      have c₀ := hc 0 (by omega)
      simp only [add_zero] at c₀
      obtain ⟨n₁, n₂⟩ := hornerBound_nonneg a e hZ hD he (n + 1) (j + 1)
      have n₁' : (0 : ℝ) ≤ ((hornerBound a e Z Dz (n + 1) (j + 1)).1 : ℚ) := by exact_mod_cast n₁
      have n₂' : (0 : ℝ) ≤ ((hornerBound a e Z Dz (n + 1) (j + 1)).2 : ℚ) := by exact_mod_cast n₂
      rw [Machine.horner, polyFrom]
      simp only [hornerBound]
      push_cast
      rw [u_cast]
      have tiny := η_le_tiny
      push_cast at tiny
      generalize ((hornerBound a e Z Dz (n + 1) (j + 1)).1 : ℝ) = P at *
      generalize ((hornerBound a e Z Dz (n + 1) (j + 1)).2 : ℝ) = E at *
      generalize b.horner c z' (n + 1) (j + 1) = h at *
      generalize polyFrom (fun k => (a k : ℝ)) z (n + 1) (j + 1) = p at *
      have z₁ : |z'| ≤ Z * (1 + Dz) := by
        calc |z'| = |z + (z' - z)| := by congr 1; ring
          _ ≤ |z| + |z' - z| := abs_add_le _ _
          _ ≤ Z + Dz * Z := add_le_add hz hz'
          _ = _ := by ring
      have mag : |p * z + a j| ≤ P * Z + |(a j : ℝ)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; gcongr
      -- the sum before its rounding
      have err : |(h * z' + c j) - (p * z + a j)| ≤ E * Z * (1 + Dz) + P * Z * Dz + |(a j : ℝ)| * e j := by
        calc _ = |(h - p) * z' + p * (z' - z) + (c j - a j)| := by congr 1; ring
          _ ≤ |(h - p) * z'| + |p * (z' - z)| + |c j - a j| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
          _ = |h - p| * |z'| + |p| * |z' - z| + |c j - a j| := by rw [abs_mul, abs_mul]
          _ ≤ E * (Z * (1 + Dz)) + P * (Dz * Z) + e j * |(a j : ℝ)| := by gcongr
          _ = _ := by ring
      refine ⟨mag, ?_⟩
      set S := h * z' + c j
      set T := p * z + (a j : ℝ)
      set B := E * Z * (1 + Dz) + P * Z * Dz + |(a j : ℝ)| * e j
      have hS : |S| ≤ P * Z + |(a j : ℝ)| + B := by
        calc |S| = |T + (S - T)| := by congr 1; ring
          _ ≤ |T| + |S - T| := abs_add_le _ _
          _ ≤ _ := add_le_add mag err
      calc |b.rnd S - T| = |(b.rnd S - S) + (S - T)| := by congr 1; ring
        _ ≤ |b.rnd S - S| + |S - T| := abs_add_le _ _
        _ ≤ (U * |S| + η) + B := add_le_add (b.rnd_err S) err
        _ ≤ (U * (P * Z + |(a j : ℝ)| + B) + 1 / 2 ^ 200) + B := by have := U_pos; gcongr
        _ = _ := by ring

/-- `horner_err` with its two bounds computed: `a` for the magnitude, `e·u` for the error. -/
theorem horner_le {P Q a' e' : ℝ} {A B : ℚ} (h : |P| ≤ A ∧ |Q| ≤ B) (a e : ℚ) (v : A ≤ a ∧ B ≤ e * u)
    (ha : (a : ℝ) ≤ a' := by norm_num) (he : (e : ℝ) ≤ e' := by norm_num) : |P| ≤ a' ∧ |Q| ≤ e' * U := by
  have w₁ := (Rat.cast_le (K := ℝ)).2 v.1
  have w₂ := (Rat.cast_le (K := ℝ)).2 v.2
  rw [Rat.cast_mul, u_cast] at w₂
  exact ⟨h.1.trans (w₁.trans ha), h.2.trans (w₂.trans (mul_le_mul_of_nonneg_right he U_pos.le))⟩

end Libq
