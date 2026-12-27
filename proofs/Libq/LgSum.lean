module

public import Libq.LogB

/-!
# The sum of two levels

`lg_sum_core` (include/q/units/levels.hpp): lg(10^x + 10^y) = max(x, y) + lg(1 + 10^-|x-y|). `units::power_sum` has no fast
tier, so every build runs this integer path, and `decide_sound` (Decide.lean) makes its answers the correctly rounded ones.
-/

@[expose] public section

namespace Libq
open Real

/-- `rescale` to a scale at or below the approx's: its value and its error there. -/
def rescaleTo (a : Approx) (S : ℕ) : ℤ × ℕ :=
  let sh := (a.scale - S).toNat
  if sh = 0 then (a.value, a.error) else (nearDiv a.value (2 ^ sh), a.error / 2 ^ sh + 1)

/-- `lg_sum_core::run<W>`. -/
def lgSumCore (x y : ℚ) (W : ℕ) : Approx :=
  let S := W + 16
  let d := |x - y|
  let e := rescaleTo (expFixed 1 S (⌊d⌋.toNat + 3) (-truncDiv (toScale d S * ln10Q S) (2 ^ S))) S
  let l := logExact S ((2 ^ S + e.1) / 2 ^ S)
  ⟨toScale (max x y) S + truncDiv (l.1 * log10eQ S) (2 ^ S), S, l.2 + e.2 + 3⟩

/-- The true level. -/
noncomputable def lgSum (x y : ℝ) : ℝ := log ((10 : ℝ) ^ x + (10 : ℝ) ^ y) / log 10

theorem lgSum_eq (x y : ℝ) : lgSum x y = max x y + log (1 + exp (-(|x - y| * log 10))) / log 10 := by
  have l : 0 < log 10 := log_pos (by norm_num)
  have key : ∀ a c : ℝ, c ≤ a → log ((10 : ℝ) ^ a + (10 : ℝ) ^ c) / log 10 = a + log (1 + exp (-((a - c) * log 10))) / log 10 :=
    fun a c _ => by
    have e : (10 : ℝ) ^ a + (10 : ℝ) ^ c = (10 : ℝ) ^ a * (1 + exp (-((a - c) * log 10))) := by
      rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num), mul_add, mul_one, ← exp_add]; congr 2; ring
    rw [e, log_mul (by positivity) (by positivity), log_rpow (by norm_num)]; field_simp
  unfold lgSum
  rcases le_total y x with h | h
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; exact key x y h
  · rw [max_eq_right h, abs_of_nonpos (by linarith), add_comm ((10 : ℝ) ^ x)]
    have := key y x h; rwa [show -(x - y) = y - x by ring]

theorem log_ten_ge : 2.3025 ≤ log 10 := by
  have q : |(ln10Q 40 : ℚ) / 2 ^ 40 - 23025850929 / 10 ^ 10| ≤ 1 / 10 ^ 9 := by decide +kernel
  have q' := (Rat.cast_le (K := ℝ)).2 q
  push_cast at q'
  obtain ⟨e₁, e₂⟩ := abs_le.1 (ln10Q_err (W := 40) (by norm_num))
  obtain ⟨q₁, q₂⟩ := abs_le.1 q'
  norm_num at *; linarith

/-- 10^-d at scale S, within the stated error and half a unit. -/
theorem lgSum_exp {S : ℕ} (hS : 32 ≤ S) {d : ℚ} (d₀ : 0 ≤ d) (d₁ : (d : ℝ) ≤ 290) :
    let e := rescaleTo (expFixed 1 S (⌊d⌋.toNat + 3) (-truncDiv (toScale d S * ln10Q S) (2 ^ S))) S
    |(e.1 : ℝ) - exp (-(d * log 10)) * 2 ^ S| ≤ e.2 + 1 / 2 ∧ e.2 ≤ 15 + 2 * 293 + 2 * S := by
  have l₁ : 2.3025 ≤ log 10 ∧ log 10 ≤ 2.3026 := ⟨by have := log_ten_ge; exact this, (lnB_range true).2.1⟩
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have P₁ : (4294967296 : ℝ) ≤ 2 ^ S := by
    calc (4294967296 : ℝ) = 2 ^ 32 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have dr : (0 : ℝ) ≤ d := by exact_mod_cast d₀
  set k := ⌊d⌋.toNat with hk
  have kf : ((k : ℕ) : ℤ) = ⌊d⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 d₀)
  have k₁ : (k : ℝ) ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 (Int.floor_le d); rw [← kf] at this; exact_mod_cast this
  have k₂ : (d : ℝ) < k + 1 := by
    have := (Rat.cast_lt (K := ℝ)).2 (Int.lt_floor_add_one d); rw [← kf] at this; exact_mod_cast this
  have k₃ : k ≤ 290 := by
    have : (k : ℝ) ≤ 290 := k₁.trans d₁
    exact_mod_cast this
  -- the argument
  have t₁ := toScale_err d (S : ℤ)
  rw [zpow_natCast] at t₁
  have t₂ := ln10Q_close hS
  have t₃ := truncDiv_err (toScale d S * ln10Q S) (d := 2 ^ S) (by positivity)
  set D := toScale d S
  set Λ := ln10Q S
  set t := truncDiv (D * Λ) (2 ^ S)
  push_cast at t₃
  have arg : |((-t : ℤ) : ℝ) - -(d * log 10) * 2 ^ S| ≤ ((k + 3 : ℕ) : ℝ) := by
    have Λ₁ : |(Λ : ℝ) / 2 ^ S| ≤ 2.3027 := by
      rw [abs_div, abs_of_pos P, div_le_iff₀ P]
      have := abs_sub_abs_le_abs_sub (Λ : ℝ) (log 10 * 2 ^ S)
      rw [abs_of_pos (by have := l₁.1; positivity : 0 < log 10 * 2 ^ S)] at this
      nlinarith [l₁.2]
    have e : ((-t : ℤ) : ℝ) - -(d * log 10) * 2 ^ S = -(t - D * Λ / 2 ^ S) - (D - d * 2 ^ S) * (Λ / 2 ^ S)
        - d * (Λ - log 10 * 2 ^ S) := by push_cast; field_simp; ring
    have m₁ := abs_mul_le t₁ Λ₁
    have m₂ := abs_mul_le (le_of_eq (abs_of_nonneg dr)) t₂
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_neg]; push_cast; linarith
  have x₁ : |(-(d * log 10) : ℝ)| ≤ 65536 := by
    rw [abs_neg, abs_of_nonneg (by have := l₁.1; positivity)]; nlinarith [l₁.1, l₁.2]
  have x₂ : exp (-(d * log 10)) ≤ 1 := exp_le_one_iff.2 (by have := l₁.1; nlinarith)
  have x₃ := exp_pos (-(d * log 10))
  unfold rescaleTo
  dsimp only
  rcases expFixed_cases (KMax := 1) (S := S) (dt := k + 3) (by omega) x₁ (by omega) arg with ⟨-, h⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, -, -, h₅⟩
  · norm_num at h; linarith
  · rw [h₁]
    dsimp only
    have s : ((S : ℤ) + 2 - S).toNat = 2 := by omega
    rw [s, ite_eq_right (by norm_num)]
    have n : nearDiv 1 (2 ^ 2) = 0 := by decide
    rw [n]
    dsimp only
    constructor
    · have : exp (-(d * log 10)) * 2 ^ S ≤ 1 / 4 := by
        calc _ ≤ 2 ^ (-(S + 2 : ℤ)) * (2 : ℝ) ^ S := by gcongr
          _ = 2 ^ (-2 : ℤ) := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
          _ = _ := by norm_num
      rw [Int.cast_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
      norm_num; linarith
    · norm_num; omega
  · set g := expFixed 1 S (k + 3) (-t)
    have sc : (S : ℤ) ≤ g.scale := by
      by_contra hc
      push Not at hc
      have : (2 : ℝ) ^ (-(S : ℤ) + 1) ≤ 2 ^ (-g.scale) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_add₀ (by norm_num), zpow_one] at this
      have q : (0 : ℝ) < 2 ^ (-(S : ℤ)) := by positivity
      nlinarith
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g.scale = S + n := ⟨(g.scale - S).toNat, by omega⟩
    unfold Approx.Holds at h₁
    rw [hn] at h₁ ⊢
    rw [show ((S : ℤ) + n - S).toNat = n by omega]
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_assoc, abs_sub_comm] at h₁
    split_ifs with hz
    · subst hz
      simp only [pow_zero, mul_one] at h₁
      exact ⟨by dsimp only; linarith, by dsimp only; omega⟩
    · dsimp only
      have N : (0 : ℝ) < 2 ^ n := by positivity
      have r := nearDiv_err g.value (d := 2 ^ n) (by positivity)
      push_cast at r
      constructor
      · have q : (g.error : ℝ) / 2 ^ n ≤ ((g.error / 2 ^ n : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ N]
          have := Nat.lt_div_mul_add (a := g.error) (b := 2 ^ n) (by positivity)
          have : g.error ≤ (g.error / 2 ^ n + 1) * 2 ^ n := by rw [add_mul, one_mul]; omega
          exact_mod_cast this
        have h : |(g.value : ℝ) / 2 ^ n - exp (-(d * log 10)) * 2 ^ S| ≤ (g.error : ℝ) / 2 ^ n := by
          rw [div_sub' N.ne', abs_div, abs_of_pos N]; gcongr
          rw [mul_comm ((2 : ℝ) ^ n)]; exact h₁
        have := abs_sub_le ((nearDiv g.value (2 ^ n) : ℤ) : ℝ) (g.value / 2 ^ n) (exp (-(d * log 10)) * 2 ^ S)
        push_cast at this ⊢; linarith
      · have := Nat.div_le_self g.error (2 ^ n)
        omega

set_option maxHeartbeats 1000000 in
/-- **`lg_sum_core` stays within its stated error**, for levels up to 290 apart (2900 dB) and precisions up to 2^14 bits. -/
theorem lgSumCore_holds {x y : ℚ} (h : |(x : ℝ) - y| ≤ 290) {W : ℕ} (hW : 16 ≤ W) (hW' : W + 16 ≤ 2 ^ 14) :
    (lgSumCore x y W).Holds (lgSum x y) := by
  have dq : ((|x - y| : ℚ) : ℝ) = |(x : ℝ) - y| := by push_cast; rfl
  obtain ⟨e₁, e₂⟩ := lgSum_exp (S := W + 16) (by omega) (abs_nonneg (x - y)) (by rw [dq]; exact h)
  rw [lgSum_eq]
  unfold lgSumCore Approx.Holds
  dsimp only
  set S := W + 16
  set e := rescaleTo (expFixed 1 S (⌊|x - y|⌋.toNat + 3) (-truncDiv (toScale |x - y| S * ln10Q S) (2 ^ S))) S
  rw [dq] at e₁
  have l₁ : 2.3025 ≤ log 10 ∧ log 10 ≤ 2.3026 := ⟨log_ten_ge, (lnB_range true).2.1⟩
  have l₀ : 0 < log 10 := by linarith [l₁.1]
  have P : (0 : ℝ) < 2 ^ S := by positivity
  set E := exp (-(|(x : ℝ) - y| * log 10)) with hE
  have E₀ : 0 < E := exp_pos _
  have E₁ : E ≤ 1 := exp_le_one_iff.2 (by have := abs_nonneg ((x : ℝ) - y); nlinarith)
  -- the error against one unit
  have tiny : ((e.2 : ℕ) : ℝ) + 1 / 2 ≤ 1e-6 * 2 ^ S := by
    have grow : ∀ n : ℕ, 32 ≤ n → ((602 + 2 * n : ℕ) : ℝ) ≤ 1e-6 * 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n _ ih => rw [pow_succ]; push_cast at ih ⊢; linarith
    have := grow S (by omega)
    have : ((e.2 : ℕ) : ℝ) + 1 ≤ ((602 + 2 * S : ℕ) : ℝ) := by exact_mod_cast (by omega : e.2 + 1 ≤ 602 + 2 * S)
    linarith
  set u : ℚ := (2 ^ S + (e.1 : ℚ)) / 2 ^ S with hu
  have ur : (u : ℝ) = 1 + e.1 / 2 ^ S := by rw [hu]; push_cast; field_simp
  have du : |(u : ℝ) - (1 + E)| ≤ (e.2 + 1 / 2) / 2 ^ S := by
    rw [ur, le_div_iff₀ P, ← abs_of_pos P, ← abs_mul, abs_of_pos P]
    refine le_trans (le_of_eq ?_) e₁
    congr 1; field_simp; ring
  have du' : |(u : ℝ) - (1 + E)| ≤ 1e-6 := du.trans (by rw [div_le_iff₀ P]; exact tiny)
  obtain ⟨u₁, u₂⟩ := abs_le.1 du'
  have uq : 0 < u := by
    have : (0 : ℝ) < u := by linarith
    exact_mod_cast this
  have L := logExact_spec (S := S) (by omega) hW' uq
  set l := logExact S u
  -- ln u against ln(1 + E)
  have move : |log u - log (1 + E)| ≤ 1.01 * ((e.2 + 1 / 2) / 2 ^ S) := by
    have q : log u - log (1 + E) = log (1 + (u - (1 + E)) / (1 + E)) := by
      rw [← log_div (by linarith) (by linarith)]; congr 1; field_simp; ring
    have s : |((u : ℝ) - (1 + E)) / (1 + E)| ≤ |(u : ℝ) - (1 + E)| := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + E)]
      exact div_le_self (abs_nonneg _) (by linarith)
    rw [q]
    refine (abs_log_le (s.trans (du'.trans (by norm_num)))).trans ?_
    have := s.trans du
    linarith [abs_nonneg (((u : ℝ) - (1 + E)) / (1 + E))]
  have size : |log u| ≤ 0.6932 := by
    have up : log u ≤ log 2 + 1e-6 := by
      have := log_le_log (by linarith : (0 : ℝ) < u) (by linarith : (u : ℝ) ≤ 2 * (1 + 5e-7))
      rw [log_mul (by norm_num) (by norm_num)] at this
      have t := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 5e-7)
      linarith
    have lo : -(2e-6) ≤ log u := by
      have := one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < u)
      have i : (u : ℝ)⁻¹ ≤ 1 + 2e-6 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    have := log_two_lt_d9
    rw [abs_le]; constructor <;> linarith
  have κ := log10eQ_err S
  have τ := truncDiv_err (l.1 * log10eQ S) (d := 2 ^ S) (by positivity)
  have μ := toScale_err (max x y) (S : ℤ)
  have mx : ((max x y : ℚ) : ℝ) = max (x : ℝ) y := by push_cast; rfl
  rw [zpow_natCast, mx] at μ
  rw [zpow_natCast]
  push_cast at τ ⊢
  set Q := truncDiv (l.1 * log10eQ S) (2 ^ S)
  set M := toScale (max x y) S
  have c₁ : |1 / log 10| ≤ 0.4344 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ l₀]; linarith [l₁.1]
  have l₂ : ((l.2 : ℕ) : ℝ) ≤ 1e-6 * 2 ^ S := by
    have := logExact_error (bits := 2) uq (by norm_num; linarith) (by norm_num; linarith) S
    have : ((l.2 : ℕ) : ℝ) ≤ 19 := by exact_mod_cast this
    have : (4294967296 : ℝ) ≤ 2 ^ S := by
      calc (4294967296 : ℝ) = 2 ^ 32 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have big : |(l.1 : ℝ) / 2 ^ S| ≤ 0.6933 := by
    have := abs_sub_abs_le_abs_sub (l.1 : ℝ) (log u * 2 ^ S)
    rw [abs_div, abs_of_pos P, div_le_iff₀ P]
    rw [abs_mul, abs_of_pos P] at this
    have : |log (u : ℝ)| * 2 ^ S ≤ 0.6932 * 2 ^ S := by gcongr
    linarith
  -- the parts of the error
  have p₁ := abs_mul_le big κ
  have p₂ := abs_mul_le c₁ L
  have p₃ : |1 / log 10 * ((log u - log (1 + E)) * 2 ^ S)| ≤ 0.4344 * (1.01 * (e.2 + 1 / 2)) := by
    refine abs_mul_le c₁ ?_
    rw [abs_mul, abs_of_pos P]
    calc |log (u : ℝ) - log (1 + E)| * 2 ^ S ≤ (1.01 : ℝ) * (((e.2 : ℝ) + 1 / 2) / 2 ^ S) * 2 ^ S := by gcongr
      _ = _ := by field_simp
  have split : (max (x : ℝ) y + log (1 + E) / log 10) * 2 ^ S - (M + Q)
      = -((M - max (x : ℝ) y * 2 ^ S) + (Q - l.1 * log10eQ S / 2 ^ S) + l.1 / 2 ^ S * (log10eQ S - 1 / log 10 * 2 ^ S)
        + 1 / log 10 * (l.1 - log u * 2 ^ S) + 1 / log 10 * ((log u - log (1 + E)) * 2 ^ S)) := by
    field_simp; ring
  rw [split, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
  have n₁ : (0 : ℝ) ≤ l.2 := by positivity
  have n₂ : (0 : ℝ) ≤ e.2 := by positivity
  linarith

end Libq
