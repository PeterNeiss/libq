module

public import Libq.RootCore
public import Libq.LogCore
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The inverse hyperbolics' integer core

`ahyp_core` (include/q/math/detail/cores.hpp): asinh, acosh and atanh as logarithms in fixed point, with `log_fixed`, the
logarithm of a value that is known within some units, and `rsqrt_q`, 1/√m by multiplications.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `log_fixed`: ln of `a ≥ 1` at scale `2^S`, known within `da` units, and its error. -/
def logFixed (S : ℕ) (a da : ℕ) : ℤ × ℕ :=
  let b := a.size - 1 - S
  let b := if Nat.sqrt (2 * 2 ^ (2 * S)) < a / 2 ^ b then b + 1 else b
  (logSeries S ((a / 2 ^ b : ℕ) : ℤ) + b * ln2Q S, 3 * (da / 2 ^ b + 1) + 12 + b + 1)

/-- `rsqrt_q`: 1/√m, from a seed of 29 bits by Newton's steps. All of its values are positive. -/
def rsqrtSeed (S m : ℕ) : ℕ := 2 ^ (S + 30) / Nat.sqrt (if 60 ≤ S then m / 2 ^ (S - 60) else m * 2 ^ (60 - S))
def rsqrtStep (S m y : ℕ) : ℕ := y * (3 * 2 ^ S - m * (y * y / 2 ^ S) / 2 ^ S) / 2 ^ S / 2
def rsqrtSteps (S : ℕ) : ℕ := Nat.clog 2 ((S + 32) / 29)
def rsqrtQ (S m : ℕ) : ℕ := (rsqrtStep S m)^[rsqrtSteps S] (rsqrtSeed S m)

/-- The scale of `ahyp_core::run<W>`, for an input of `bits` bits below 2^mag. -/
def ahypScale (bits mag W : ℕ) : ℕ := W + 12 + (2 * bits + mag).size

/-- `ahyp_core::run<W>`: asinh, with x² + 1 = m·4^h, √m = m·(1/√m), and the logarithm of (|x| + √(x² + 1))/2^h. -/
def asinhCore (bits mag : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := ahypScale bits mag W
  let a := (toScale |x| S).toNat
  let c := a * a / 2 ^ S + 2 ^ S
  let h := (c.size - 1 - S) / 2
  let m := c / 2 ^ (2 * h)
  let l := logFixed S (a / 2 ^ h + m * rsqrtQ S m / 2 ^ S) 30
  let r := l.1 + h * ln2Q S
  ⟨if x < 0 then -r else r, S, l.2 + h + 1⟩
/-- acosh, for `x ≥ 1`: the root of the exact x² − 1. -/
def acoshCore (bits mag : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := ahypScale bits mag W
  let r := x ^ 2 - 1
  let l := logFixed S ((toScale x S).toNat + iroot 2 (r.num.natAbs * r.den * 2 ^ (2 * S)) / r.den) 2
  ⟨l.1, S, l.2⟩
/-- atanh, for `|x| < 1`: the logarithm of an exact fraction, halved. -/
def atanhCore (bits mag : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := ahypScale bits mag W
  let l := logExact S ((1 + |x|) / (1 - |x|))
  ⟨if x < 0 then -(l.1 / 2) else l.1 / 2, S, l.2 / 2 + 1⟩

/-! ## The logarithm of a value with an error -/

/-- `log_series` for a mantissa within `dm` units. -/
theorem logSeries_err' {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 2 ^ 14) {m : ℤ} {M dm : ℝ} (h₁ : 0.7071 ≤ (m : ℝ) / 2 ^ S)
    (h₂ : (m : ℝ) / 2 ^ S ≤ 1.41422) (M₀ : 0.7 ≤ M) (hm : |(m : ℝ) - M * 2 ^ S| ≤ dm) :
    |(logSeries S m : ℝ) - log M * 2 ^ S| ≤ 12 + 1.43 * dm := by
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have s := logSeries_err hS hS' h₁ h₂ (m := m) (by rw [div_mul_cancel₀ _ P.ne', sub_self, abs_zero]; norm_num)
  set X := (m : ℝ) / 2 ^ S with hX
  have mX : (m : ℝ) = X * 2 ^ S := by rw [hX]; field_simp
  have X₀ : 0 < X := by linarith
  have M₁ : 0 < M := by linarith
  have l : |log X - log M| * 2 ^ S ≤ 1.43 * dm := by
    have d : |X - M| * 2 ^ S ≤ dm := by
      rw [mX, ← sub_mul, abs_mul, abs_of_pos P] at hm; exact hm
    have one : ∀ {x y : ℝ}, 0 < x → 0.7 ≤ y → log x - log y ≤ 1.43 * |x - y| := fun {x y} hx hy => by
      have y₀ : 0 < y := by linarith
      rw [← log_div hx.ne' y₀.ne']
      have := log_le_sub_one_of_pos (div_pos hx y₀)
      have e : x / y - 1 = (x - y) / y := by field_simp
      rw [e] at this
      refine this.trans ?_
      calc (x - y) / y ≤ |x - y| / y := by gcongr; exact le_abs_self _
        _ ≤ 1.43 * |x - y| := by
          rw [div_le_iff₀ y₀]
          have := abs_nonneg (x - y)
          nlinarith
    have a := one X₀ M₀
    have c := one M₁ (by linarith : 0.7 ≤ X)
    rw [abs_sub_comm M X] at c
    calc _ ≤ 1.43 * |X - M| * 2 ^ S := by gcongr; exact abs_le.2 ⟨by linarith, a⟩
      _ ≤ _ := by linarith
  calc |(logSeries S m : ℝ) - log M * 2 ^ S| = |((logSeries S m : ℝ) - log X * 2 ^ S) + (log X - log M) * 2 ^ S| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul (log X - log M), abs_of_pos P]; linarith

/-- **`log_fixed`** within its stated error, for a value of at least 1 that is known to a hundredth. -/
theorem logFixed_spec {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 2 ^ 14) {a da : ℕ} {A : ℝ} (ha : 2 ^ S ≤ a)
    (hA : |(a : ℝ) - A * 2 ^ S| ≤ da) (hd : 1000 * da ≤ 2 ^ S) :
    |((logFixed S a da).1 : ℝ) - log A * 2 ^ S| ≤ (logFixed S a da).2 := by
  have s₁ : (16777216 : ℝ) ≤ 2 ^ S := by
    calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₀ : (0 : ℝ) < 2 ^ S := by linarith
  have a₀ : (2 : ℝ) ^ S ≤ a := by exact_mod_cast ha
  have hd' : 1000 * (da : ℝ) ≤ 2 ^ S := by exact_mod_cast hd
  have z : S + 1 ≤ a.size := Nat.lt_size.2 ha
  obtain ⟨b, hb⟩ : ∃ b, a.size = S + 1 + b := ⟨a.size - (S + 1), by omega⟩
  have l₁ : 2 ^ (S + b) ≤ a := Nat.lt_size.1 (by omega)
  have l₂ : a < 2 ^ (S + b + 1) := by
    have := Nat.lt_size_self a; rw [hb] at this; convert this using 2; ring
  -- √2 at scale 2^S
  have r₁ := Nat.sqrt_le' (2 * 2 ^ (2 * S))
  have r₂ := Nat.lt_succ_sqrt' (2 * 2 ^ (2 * S))
  unfold logFixed
  dsimp only
  rw [show a.size - 1 - S = b by omega]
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
  have done : ∀ k : ℕ, 0.7071 ≤ ((a / 2 ^ k : ℕ) : ℝ) / 2 ^ S → ((a / 2 ^ k : ℕ) : ℝ) / 2 ^ S ≤ 1.41422 →
      |((logSeries S ((a / 2 ^ k : ℕ) : ℤ) + k * ln2Q S : ℤ) : ℝ) - log A * 2 ^ S|
        ≤ ((3 * (da / 2 ^ k + 1) + 12 + k + 1 : ℕ) : ℝ) := fun k h₁ h₂ => by
    have p : (0 : ℝ) < 2 ^ k := by positivity
    have p₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have f₁ : ((a / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ a := by exact_mod_cast Nat.div_mul_le_self a (2 ^ k)
    have f₂ : (a : ℝ) < ((a / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k := by
      exact_mod_cast Nat.lt_div_mul_add (a := a) (b := 2 ^ k) (by positivity)
    have g : (da : ℝ) / 2 ^ k ≤ ((da / 2 ^ k : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ p]
      have : (da : ℝ) < ((da / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k := by
        exact_mod_cast Nat.lt_div_mul_add (a := da) (b := 2 ^ k) (by positivity)
      linarith
    set m : ℕ := a / 2 ^ k
    set M := A / 2 ^ k with hM
    have near : |((m : ℤ) : ℝ) - M * 2 ^ S| ≤ da / 2 ^ k + 1 := by
      have e : ((m : ℤ) : ℝ) - M * 2 ^ S = -((a - m * 2 ^ k) / 2 ^ k) + (a - A * 2 ^ S) / 2 ^ k := by
        rw [hM, Int.cast_natCast]; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_div, abs_of_pos p, abs_of_nonneg (by linarith)]
      have : (a - m * 2 ^ k : ℝ) / 2 ^ k ≤ 1 := by rw [div_le_one p]; linarith
      have : |(a : ℝ) - A * 2 ^ S| / 2 ^ k ≤ da / 2 ^ k := by gcongr
      linarith
    have dk : (da : ℝ) / 2 ^ k ≤ da := div_le_self (by positivity) p₁
    have M₀ : 0.7 ≤ M := by
      have a₁ := (abs_le.1 near).2
      rw [Int.cast_natCast] at a₁
      rw [le_div_iff₀ s₀] at h₁
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc s₀
      linarith
    have s := logSeries_err' hS hS' (m := (m : ℤ)) (by rw [Int.cast_natCast]; exact h₁) (by rw [Int.cast_natCast]; exact h₂) M₀ near
    have l := ln2Q_err (W := S) (by omega)
    have A₀ : 0 < A := by rw [hM, le_div_iff₀ p] at M₀; have : 0 < 0.7 * (2 : ℝ) ^ k := by positivity
                          linarith
    have lA : log A = log M + k * log 2 := by rw [hM, log_div A₀.ne' p.ne', log_pow]; ring
    rw [lA]; push_cast
    have e : (logSeries S (m : ℤ) : ℝ) + k * (ln2Q S : ℝ) - (log M + k * log 2) * 2 ^ S
        = (logSeries S (m : ℤ) - log M * 2 ^ S) + k * (ln2Q S - log 2 * 2 ^ S) := by ring
    have kk : |(k : ℝ) * ((ln2Q S : ℝ) - log 2 * 2 ^ S)| ≤ k * 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]; gcongr
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := (Nat.cast_nonneg (da / 2 ^ k) : (0 : ℝ) ≤ ((da / 2 ^ k : ℕ) : ℝ))
    linarith
  have pb : (0 : ℝ) < 2 ^ b := by positivity
  have f₁ : ((a / 2 ^ b : ℕ) : ℝ) * 2 ^ b ≤ a := by exact_mod_cast Nat.div_mul_le_self a (2 ^ b)
  have f₂ : (a : ℝ) < ((a / 2 ^ b : ℕ) : ℝ) * 2 ^ b + 2 ^ b := by
    exact_mod_cast Nat.lt_div_mul_add (a := a) (b := 2 ^ b) (by positivity)
  have l₁' : (2 : ℝ) ^ S ≤ ((a / 2 ^ b : ℕ) : ℝ) := by
    have : 2 ^ S ≤ a / 2 ^ b := by rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]; exact l₁
    exact_mod_cast this
  split_ifs with h
  · have h' : (q : ℝ) + 1 ≤ ((a / 2 ^ b : ℕ) : ℝ) := by exact_mod_cast h
    have half : a / 2 ^ (b + 1) = a / 2 ^ b / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have e₁ : ((a / 2 ^ b : ℕ) : ℝ) ≤ 2 * ((a / 2 ^ (b + 1) : ℕ) : ℝ) + 1 := by
      rw [half]; exact_mod_cast (by omega : a / 2 ^ b ≤ 2 * (a / 2 ^ b / 2) + 1)
    have e₂ : ((a / 2 ^ (b + 1) : ℕ) : ℝ) ≤ 2 ^ S := by
      have : a / 2 ^ (b + 1) < 2 ^ S := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact l₂
      exact_mod_cast this.le
    exact done (b + 1) (by rw [le_div_iff₀ s₀]; linarith) (by rw [div_le_iff₀ s₀]; linarith)
  · have h' : ((a / 2 ^ b : ℕ) : ℝ) ≤ q := by exact_mod_cast not_lt.1 h
    exact done b (by rw [le_div_iff₀ s₀]; linarith) (by rw [div_le_iff₀ s₀]; linarith)

/-! ## The reciprocal root -/

theorem natDiv_near (a : ℕ) {d : ℕ} (hd : 0 < d) : ((a / d : ℕ) : ℝ) ≤ a / d ∧ (a : ℝ) / d < ((a / d : ℕ) : ℝ) + 1 := by
  have d₀ : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ d₀]; exact_mod_cast Nat.div_mul_le_self a d
  · rw [div_lt_iff₀ d₀, add_mul, one_mul]; exact_mod_cast Nat.lt_div_mul_add (a := a) (b := d) hd

/-- Newton's step squares the relative error, and its three floors add a few units. -/
theorem rsqrtStep_err {S m y : ℕ} {M ρ : ℝ} (hm : (m : ℝ) = M * 2 ^ S) (M₀ : 0.7 ≤ M) (M₁ : M ≤ 4)
    (hy : |(y : ℝ) * √M / 2 ^ S - 1| ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 20) :
    |(rsqrtStep S m y : ℝ) * √M / 2 ^ S - 1| ≤ 1.51 * ρ ^ 2 + 2.6 / 2 ^ S := by
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have hP : 0 < 2 ^ S := by positivity
  have s₂ : √M * √M = M := mul_self_sqrt (by linarith)
  have s₀ : 0 < √M := sqrt_pos.2 (by linarith)
  have s₁ : √M ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have y₀ : (0 : ℝ) ≤ y := by positivity
  set s := √M
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = y / 2 ^ S := ⟨_, rfl⟩
  have yY : (y : ℝ) = Y * 2 ^ S := by rw [hY]; field_simp
  have Y₀ : 0 ≤ Y := by rw [hY]; positivity
  have z : (y : ℝ) * s / 2 ^ S = Y * s := by rw [hY]; ring
  rw [z] at hy
  set Z := Y * s with hZ
  obtain ⟨z₁, z₂⟩ := abs_le.1 hy
  have Z₀ : 0 ≤ Z := by positivity
  have Z₁ : Z ≤ 1.000001 := by norm_num at hρ; linarith
  have Z₂ : 0.999999 ≤ Z := by norm_num at hρ; linarith
  -- the three floors
  obtain ⟨a₁, a₂⟩ := natDiv_near (y * y) hP
  obtain ⟨c₁, c₂⟩ := natDiv_near (m * (y * y / 2 ^ S)) hP
  push_cast at a₁ a₂ c₁ c₂
  unfold rsqrtStep
  generalize y * y / 2 ^ S = a at *
  set c := m * a / 2 ^ S
  have ea : (y : ℝ) * y / 2 ^ S = Y * Y * 2 ^ S := by rw [yY]; field_simp
  have ec : (m : ℝ) * a / 2 ^ S = M * a := by rw [hm]; field_simp
  rw [ea] at a₁ a₂
  rw [ec] at c₁ c₂
  have ZZ : M * (Y * Y * 2 ^ S) = Z * Z * 2 ^ S := by rw [← s₂, hZ]; ring
  have c₃ : (c : ℝ) ≤ Z * Z * 2 ^ S := by
    rw [← ZZ]; exact c₁.trans (by gcongr)
  have c₄ : Z * Z * 2 ^ S - 5 ≤ c := by
    have : M * (Y * Y * 2 ^ S) ≤ M * (a + 1) := by gcongr
    rw [ZZ] at this; linarith
  have c₅ : c ≤ 3 * 2 ^ S := by
    have : (c : ℝ) ≤ ((3 * 2 ^ S : ℕ) : ℝ) := by
      push_cast; refine c₃.trans ?_; gcongr; nlinarith
    exact_mod_cast this
  obtain ⟨e₁, e₂⟩ := natDiv_near (y * (3 * 2 ^ S - c)) hP
  rw [Nat.cast_mul, Nat.cast_sub c₅] at e₁ e₂
  push_cast at e₁ e₂
  set e := y * (3 * 2 ^ S - c) / 2 ^ S
  obtain ⟨f₁, f₂⟩ := natDiv_near e (by norm_num : 0 < 2)
  push_cast at f₁ f₂
  have f₃ : (e : ℝ) / 2 - 1 / 2 ≤ ((e / 2 : ℕ) : ℝ) := by
    have : e ≤ 2 * (e / 2) + 1 := by omega
    have : (e : ℝ) ≤ 2 * ((e / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have ee : (y : ℝ) * (3 * 2 ^ S - c) / 2 ^ S = Y * (3 * 2 ^ S - c) := by rw [yY]; field_simp
  rw [ee] at e₁ e₂
  set f := ((e / 2 : ℕ) : ℝ)
  have up : f * s ≤ (Z * (3 - Z * Z) / 2) * 2 ^ S + 2.51 := by
    have h₁ : f * s ≤ Y * (3 * 2 ^ S - c) / 2 * s := by gcongr; linarith
    have h₂ : Y * (3 * 2 ^ S - c) / 2 * s = Z * (3 * 2 ^ S - c) / 2 := by rw [hZ]; ring
    have h₃ : Z * (3 * 2 ^ S - c) ≤ Z * (3 * 2 ^ S - (Z * Z * 2 ^ S - 5)) := by gcongr
    have h₄ : Z * 5 ≤ 1.000001 * 5 := by gcongr
    rw [h₂] at h₁; linarith
  have low : (Z * (3 - Z * Z) / 2) * 2 ^ S - 2 ≤ f * s := by
    have h₁ : (Y * (3 * 2 ^ S - c) / 2 - 1) * s ≤ f * s := by gcongr; linarith
    have h₂ : (Y * (3 * 2 ^ S - c) / 2 - 1) * s = Z * (3 * 2 ^ S - c) / 2 - s := by rw [hZ]; ring
    have h₃ : Z * (3 * 2 ^ S - Z * Z * 2 ^ S) ≤ Z * (3 * 2 ^ S - c) := by gcongr
    rw [h₂] at h₁; linarith
  -- and the step itself
  set ε := Z - 1 with hε
  have ez : Z = 1 + ε := by rw [hε]; ring
  have sq : ε ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; gcongr
  have ε₁ : |ε| ≤ 0.000001 := hy.trans (by norm_num at hρ ⊢; linarith)
  obtain ⟨ε₂, ε₃⟩ := abs_le.1 ε₁
  have newton : Z * (3 - Z * Z) / 2 = 1 - ε ^ 2 * ((3 + ε) / 2) := by rw [ez]; ring
  have E₀ : 0 ≤ ε ^ 2 * ((3 + ε) / 2) := by have : 0 ≤ (3 + ε) / 2 := by linarith
                                            positivity
  have E₁ : ε ^ 2 * ((3 + ε) / 2) ≤ ρ ^ 2 * 1.51 := mul_le_mul sq (by linarith) (by linarith) (sq_nonneg ρ)
  rw [newton] at up low
  have fin : f * s / 2 ^ S - 1 = (f * s - 2 ^ S) / 2 ^ S := by field_simp
  rw [fin, abs_div, abs_of_pos P, div_le_iff₀ P, add_mul, div_mul_cancel₀ _ P.ne', abs_le]
  have E₂ := mul_le_mul_of_nonneg_right E₁ P.le
  have E₃ := mul_nonneg E₀ P.le
  constructor <;> linarith

/-- The seed: 1/√m to 29 bits. -/
theorem rsqrtSeed_err {S m : ℕ} (hS : 24 ≤ S) {M : ℝ} (hm : (m : ℝ) = M * 2 ^ S) (M₀ : 0.7 ≤ M) (M₁ : M ≤ 4) :
    |(rsqrtSeed S m : ℝ) * √M / 2 ^ S - 1| ≤ 1.2 / 2 ^ 30 + 2 / 2 ^ S := by
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have s₂ : √M * √M = M := mul_self_sqrt (by linarith)
  have s₀ : 0.836 ≤ √M := le_sqrt_of_sq_le (by norm_num; linarith)
  have s₁ : √M ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  unfold rsqrtSeed
  -- the top 60 bits after the point
  obtain ⟨t, ht, t₁, t₂⟩ : ∃ t : ℕ, t = (if 60 ≤ S then m / 2 ^ (S - 60) else m * 2 ^ (60 - S)) ∧ (t : ℝ) ≤ M * 2 ^ 60
      ∧ M * 2 ^ 60 ≤ t + 1 := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with h
    · obtain ⟨d₁, d₂⟩ := natDiv_near m (d := 2 ^ (S - 60)) (by positivity)
      have e : (m : ℝ) / ((2 ^ (S - 60) : ℕ) : ℝ) = M * 2 ^ 60 := by
        have : (2 : ℝ) ^ S = 2 ^ (S - 60) * 2 ^ 60 := by rw [← pow_add]; congr 1; omega
        rw [hm, this]; push_cast; field_simp
      rw [e] at d₁ d₂; exact ⟨d₁, d₂.le⟩
    · have e : ((m * 2 ^ (60 - S) : ℕ) : ℝ) = M * 2 ^ 60 := by
        have : (2 : ℝ) ^ 60 = 2 ^ S * 2 ^ (60 - S) := by rw [← pow_add]; congr 1; omega
        push_cast; rw [hm, this]; ring
      rw [e]; exact ⟨le_rfl, by linarith⟩
  rw [← ht]
  have r₁ := Nat.sqrt_le' t
  have r₂ := Nat.lt_succ_sqrt' t
  set q := Nat.sqrt t
  have r₁ : (q : ℝ) ^ 2 ≤ t := by exact_mod_cast r₁
  have r₂ : (t : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ 2 := by
    have : t + 1 ≤ (q + 1) ^ 2 := r₂
    exact_mod_cast this
  set s := √M
  have Q₀ : (0 : ℝ) ≤ q := by positivity
  have q₁ : (q : ℝ) ≤ s * 2 ^ 30 := by
    refine (pow_le_pow_iff_left₀ Q₀ (by positivity) two_ne_zero).1 ?_
    calc (q : ℝ) ^ 2 ≤ M * 2 ^ 60 := r₁.trans t₁
      _ = _ := by rw [← s₂]; ring
  have q₂ : s * 2 ^ 30 ≤ q + 1 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (s * 2 ^ 30) ^ 2 = M * 2 ^ 60 := by rw [← s₂]; ring
      _ ≤ _ := t₂.trans r₂
  have q₃ : 0.835 * 2 ^ 30 ≤ (q : ℝ) := by norm_num at q₂ ⊢; linarith
  have q₀ : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) q₃
  obtain ⟨d₁, d₂⟩ := natDiv_near (2 ^ (S + 30)) (d := q) (by exact_mod_cast q₀)
  push_cast at d₁ d₂
  set y := ((2 ^ (S + 30) / q : ℕ) : ℝ)
  rw [pow_add] at d₁ d₂
  have fin : y * s / 2 ^ S - 1 = (y * s - 2 ^ S) / 2 ^ S := by field_simp
  have e : (1.2 : ℝ) / 2 ^ 30 + 2 / 2 ^ S = (1.2 / 2 ^ 30 * 2 ^ S + 2) / 2 ^ S := by field_simp
  rw [fin, abs_div, abs_of_pos P, e]
  gcongr
  -- the quotient against 2^S/s
  have u₁ : y * s ≤ 2 ^ S + 1.2 / 2 ^ 30 * 2 ^ S := by
    have h₁ : y * s ≤ 2 ^ S * 2 ^ 30 / q * s := by gcongr
    have h₂ : 2 ^ S * 2 ^ 30 / q * s = 2 ^ S * (s * 2 ^ 30 / q) := by ring
    have h₃ : s * 2 ^ 30 / q ≤ 1 + 1.2 / 2 ^ 30 := by
      rw [div_le_iff₀ q₀]; norm_num at q₂ q₃ ⊢; linarith
    calc y * s ≤ 2 ^ S * (s * 2 ^ 30 / q) := by rw [← h₂]; exact h₁
      _ ≤ 2 ^ S * (1 + 1.2 / 2 ^ 30) := by gcongr
      _ = _ := by ring
  have u₂ : 2 ^ S - 2 ≤ y * s := by
    have h₁ : (2 ^ S * 2 ^ 30 / q - 1) * s ≤ y * s := by gcongr; linarith
    have h₂ : 2 ^ S * 2 ^ 30 / q * s = 2 ^ S * (s * 2 ^ 30 / q) := by ring
    have h₃ : 1 ≤ s * 2 ^ 30 / q := by rw [le_div_iff₀ q₀]; linarith
    have h₄ : 2 ^ S * 1 ≤ 2 ^ S * (s * 2 ^ 30 / q) := by gcongr
    have h₅ : (2 ^ S * 2 ^ 30 / q - 1) * s = 2 ^ S * (s * 2 ^ 30 / q) - s := by ring
    rw [h₅] at h₁; linarith
  have : (0 : ℝ) ≤ 1.2 / 2 ^ 30 * 2 ^ S := by positivity
  rw [abs_le]; constructor <;> linarith

/-- **`rsqrt_q`** for m from 0.7 to 4: within 2.7 units of 1/√m, relatively. -/
theorem rsqrtQ_err {S m : ℕ} (hS : 24 ≤ S) {M : ℝ} (hm : (m : ℝ) = M * 2 ^ S) (M₀ : 0.7 ≤ M) (M₁ : M ≤ 4) :
    |(rsqrtQ S m : ℝ) * √M / 2 ^ S - 1| ≤ 2.7 / 2 ^ S := by
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have P₁ : (4 : ℝ) / 2 ^ S ≤ 1 / 2 ^ 22 := by
    rw [div_le_div_iff₀ P (by positivity)]
    calc (4 : ℝ) * 2 ^ 22 = 2 ^ 24 := by norm_num
      _ ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) hS
      _ = _ := (one_mul _).symm
  have P₀ : (0 : ℝ) < 4 / 2 ^ S := by positivity
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 4 / 2 ^ S := ⟨_, rfl⟩
  have key : ∀ k : ℕ, 1.51 * |((rsqrtStep S m)^[k] (rsqrtSeed S m) : ℝ) * √M / 2 ^ S - 1| ≤ (1 / 2) ^ (29 * 2 ^ k) + p := fun k => by
    induction k with
    | zero =>
      have h := rsqrtSeed_err hS hm M₀ M₁
      have e : (2 : ℝ) / 2 ^ S = p / 2 := by rw [hp]; ring
      rw [e] at h
      rw [← hp] at P₀
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      norm_num at h ⊢; linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set y := (rsqrtStep S m)^[k] (rsqrtSeed S m)
      set ρ := |(y : ℝ) * √M / 2 ^ S - 1|
      set q : ℝ := (1 / 2) ^ (29 * 2 ^ k) with hq
      have q₀ : 0 ≤ q := by positivity
      have q₁ : q ≤ (1 / 2) ^ 29 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith [Nat.one_le_two_pow (n := k)])
      have ρ₀ : 0 ≤ ρ := abs_nonneg _
      rw [← hp] at P₀ P₁
      norm_num at q₁ P₁
      have h := rsqrtStep_err hm M₀ M₁ (le_refl ρ) (by norm_num; linarith)
      have e : (2.6 : ℝ) / 2 ^ S = 0.65 * p := by rw [hp]; ring
      rw [e] at h
      have sq : (1 / 2 : ℝ) ^ (29 * 2 ^ (k + 1)) = q * q := by rw [hq, ← pow_add]; congr 1; ring
      rw [sq]
      have h₂ : (1.51 * ρ) * (1.51 * ρ) ≤ (q + p) * (q + p) := by gcongr
      have h₃ : q * p ≤ 1 / 536870912 * p := by gcongr
      have h₄ : p * p ≤ 1 / 4194304 * p := by gcongr
      have h₅ : 1.51 * (1.51 * ρ ^ 2) = 1.51 * ρ * (1.51 * ρ) := by ring
      linarith
  have last := key (rsqrtSteps S)
  have n : S + 4 ≤ 29 * 2 ^ rsqrtSteps S := by
    have : (S + 32) / 29 ≤ 2 ^ rsqrtSteps S := Nat.le_pow_clog (by norm_num) _
    omega
  have q₁ : (1 / 2 : ℝ) ^ (29 * 2 ^ rsqrtSteps S) ≤ 0.0625 / 2 ^ S := by
    calc (1 / 2 : ℝ) ^ (29 * 2 ^ rsqrtSteps S) ≤ (1 / 2) ^ (S + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) n
      _ = _ := by rw [pow_add, one_div, inv_pow]; norm_num; ring
  change |((rsqrtStep S m)^[rsqrtSteps S] (rsqrtSeed S m) : ℝ) * √M / 2 ^ S - 1| ≤ _
  rw [hp] at last
  have e₁ : (4 : ℝ) / 2 ^ S = 4 * (1 / 2 ^ S) := by ring
  have e₂ : (0.0625 : ℝ) / 2 ^ S = 0.0625 * (1 / 2 ^ S) := by ring
  have e₃ : (2.7 : ℝ) / 2 ^ S = 2.7 * (1 / 2 ^ S) := by ring
  have : (0 : ℝ) < 1 / 2 ^ S := by positivity
  rw [e₁] at last; rw [e₂] at q₁; rw [e₃]
  linarith

/-! ## The scale -/

theorem ahypScale_ge (bits mag W : ℕ) : W + 12 ≤ ahypScale bits mag W ∧ 2 * bits + mag < 2 ^ (2 * bits + mag).size
    ∧ ahypScale bits mag W = W + 12 + (2 * bits + mag).size := ⟨by unfold ahypScale; omega, Nat.lt_size_self _, rfl⟩

theorem ahypScale_le {bits mag W : ℕ} (hb : 2 * bits + mag ≤ 2 ^ 12) (hW : W ≤ 4096) : ahypScale bits mag W ≤ 2 ^ 14 := by
  have : (2 * bits + mag).size ≤ 13 := Nat.size_le.2 (by omega)
  unfold ahypScale; omega

theorem scale_big {S : ℕ} (hS : 24 ≤ S) : (16777216 : ℝ) ≤ 2 ^ S := by
  calc (16777216 : ℝ) = 2 ^ 24 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS

/-- A scaled input that is at least 0. -/
theorem toScale_nat {x : ℚ} (hx : 0 ≤ x) (S : ℕ) : |(((toScale x S).toNat : ℕ) : ℝ) - x * 2 ^ S| ≤ 1 / 2 := by
  have h := toScale_err x S
  rw [zpow_natCast] at h
  have x₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have n : 0 ≤ toScale x S := by
    have : (-1 : ℝ) < toScale x S := by
      have := (abs_le.1 h).1
      have : 0 ≤ (x : ℝ) * 2 ^ S := by positivity
      linarith
    have : (-1 : ℤ) < toScale x S := by exact_mod_cast this
    omega
  have e : (((toScale x S).toNat : ℕ) : ℝ) = toScale x S := by
    have := Int.toNat_of_nonneg n
    exact_mod_cast this
  rw [e]; exact h

/-! ## asinh -/

theorem arsinh_split {A : ℝ} (hA : 0 ≤ A) (h : ℕ) :
    0 < (A + √(1 + A ^ 2)) / 2 ^ h ∧ arsinh A = log ((A + √(1 + A ^ 2)) / 2 ^ h) + h * log 2 := by
  have : 0 < √(1 + A ^ 2) := sqrt_pos.2 (by positivity)
  have w : 0 < A + √(1 + A ^ 2) := by linarith
  refine ⟨by positivity, ?_⟩
  rw [log_div w.ne' (by positivity), log_pow, arsinh]; ring

set_option maxHeartbeats 1000000 in
/-- The argument of asinh's logarithm, (|x| + √(x² + 1))/2^h, within 11 units, and the exponent h. -/
theorem asinhArg_err {S a : ℕ} (hS : 24 ≤ S) {A : ℝ} (hA : 0 ≤ A) (ha : |(a : ℝ) - A * 2 ^ S| ≤ 1 / 2) {mag : ℕ} (A₁ : A ≤ 2 ^ mag) :
    let c := a * a / 2 ^ S + 2 ^ S
    let h := (c.size - 1 - S) / 2
    let v := a / 2 ^ h + c / 2 ^ (2 * h) * rsqrtQ S (c / 2 ^ (2 * h)) / 2 ^ S
    |(v : ℝ) - (A + √(1 + A ^ 2)) / 2 ^ h * 2 ^ S| ≤ 11 ∧ 2 ^ S ≤ v ∧ v < 2 ^ (S + 3) ∧ h ≤ mag + 1 := by
  intro c h v
  have s₁ := scale_big hS
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have hP : 0 < 2 ^ S := by positivity
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨d₁, d₂⟩ := natDiv_near (a * a) hP
  have cv : (c : ℝ) = ((a * a / 2 ^ S : ℕ) : ℝ) + 2 ^ S := by push_cast [c]; rfl
  push_cast at d₁ d₂
  set q := ((a * a / 2 ^ S : ℕ) : ℝ)
  -- c against (A² + 1)·2^S
  have aa : |(a : ℝ) * a / 2 ^ S - A ^ 2 * 2 ^ S| ≤ A + 0.001 := by
    have e : (a : ℝ) * a / 2 ^ S - A ^ 2 * 2 ^ S = (a - A * 2 ^ S) * (2 * A) + (a - A * 2 ^ S) ^ 2 / 2 ^ S := by field_simp; ring
    have h₁ : |(a - A * 2 ^ S) * (2 * A)| ≤ 1 / 2 * (2 * A) := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * A)]; gcongr
    have h₂ : |(a - A * 2 ^ S) ^ 2 / 2 ^ S| ≤ 0.001 := by
      rw [abs_div, abs_of_pos P, div_le_iff₀ P, abs_pow]
      calc |(a : ℝ) - A * 2 ^ S| ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
        _ ≤ _ := by linarith
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  set C := 1 + A ^ 2 with hC
  have C₁ : 1 ≤ C := by rw [hC]; linarith [sq_nonneg A]
  have cC : |(c : ℝ) - C * 2 ^ S| ≤ A + 1.001 := by
    obtain ⟨e₁, e₂⟩ := abs_le.1 aa
    rw [cv, hC, abs_le]; constructor <;> linarith
  have AC : A + 1.001 ≤ 1.21 * C := by rw [hC]; nlinarith [sq_nonneg (A - 0.42)]
  have c₀ : 2 ^ S ≤ c := Nat.le_add_left _ _
  -- the exponent
  have z : S + 1 ≤ c.size := Nat.lt_size.2 c₀
  obtain ⟨k, hk⟩ : ∃ k, c.size = S + 1 + k := ⟨c.size - (S + 1), by omega⟩
  have hh : h = k / 2 := by change (c.size - 1 - S) / 2 = _; congr 1; omega
  have l₁ : 2 ^ (S + k) ≤ c := Nat.lt_size.1 (by omega)
  have l₂ : c < 2 ^ (S + k + 1) := by
    have := Nat.lt_size_self c; rw [hk] at this; convert this using 2; ring
  have l₁ : (2 : ℝ) ^ S * 2 ^ (2 * h) ≤ c := by
    rw [← pow_add]
    have : 2 ^ (S + 2 * h) ≤ c := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) l₁
    exact_mod_cast this
  have l₂ : (c : ℝ) ≤ 4 * 2 ^ S * 2 ^ (2 * h) := by
    have : c ≤ 2 ^ (S + 2 * h + 2) := l₂.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have : (c : ℝ) ≤ 2 ^ (S + 2 * h + 2) := by exact_mod_cast this
    rw [pow_add, pow_add] at this; linarith
  have Q : (0 : ℝ) < 2 ^ (2 * h) := by positivity
  have H : (0 : ℝ) < 2 ^ h := by positivity
  have HH : (2 : ℝ) ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [← pow_add]; congr 1; ring
  have H₁ : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  -- the mantissa
  obtain ⟨m₁, m₂⟩ := natDiv_near c (d := 2 ^ (2 * h)) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m, m = c / 2 ^ (2 * h) := ⟨_, rfl⟩
  have vm : v = a / 2 ^ h + m * rsqrtQ S m / 2 ^ S := by rw [hm]
  rw [← hm] at m₁ m₂
  push_cast at m₁ m₂
  have mP : 2 ^ S ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le (by positivity)]; exact_mod_cast l₁
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m / 2 ^ S := ⟨_, rfl⟩
  have mM : (m : ℝ) = M * 2 ^ S := by rw [hM]; field_simp
  have M₁ : 1 ≤ M := by rw [hM, le_div_iff₀ P, one_mul]; exact_mod_cast mP
  have M₂ : M ≤ 4 := by
    rw [hM, div_le_iff₀ P]; refine m₁.trans ?_; rw [div_le_iff₀ Q]; exact l₂
  have r := rsqrtQ_err hS mM (by linarith) M₂
  -- √m against √C/2^h
  have T₀ : 0 < √C := sqrt_pos.2 (by linarith)
  set T := √C / 2 ^ h with hT
  have Tp : 0 < T := by positivity
  have TT : T * T = C / 2 ^ (2 * h) := by rw [hT, HH, div_mul_div_comm, mul_self_sqrt (by linarith)]
  have Mn : |M * 2 ^ S - T * T * 2 ^ S| ≤ 1.21 * (T * T) + 1 := by
    have e : M * 2 ^ S - T * T * 2 ^ S = (m - c / 2 ^ (2 * h)) + (c - C * 2 ^ S) / 2 ^ (2 * h) := by rw [TT, mM]; field_simp; ring
    have h₁ : |(c - C * 2 ^ S) / 2 ^ (2 * h)| ≤ 1.21 * (T * T) := by
      rw [abs_div, abs_of_pos Q, TT, ← mul_div_assoc]; gcongr; exact cC.trans AC
    have h₂ : |(m : ℝ) - c / 2 ^ (2 * h)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have sM : √M * √M = M := mul_self_sqrt (by linarith)
  have s₀ : 1 ≤ √M := one_le_sqrt.2 M₁
  have s₂ : √M ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have T₁ : 0.99 ≤ T := by
    by_contra hc
    push Not at hc
    have : T * T ≤ 0.99 * 0.99 := by gcongr
    have := (abs_le.1 Mn).2
    nlinarith
  have T₂ : T ≤ 2.01 := by
    by_contra hc
    push Not at hc
    have : 2.01 * 2.01 ≤ T * T := by gcongr
    have := (abs_le.1 Mn).1
    nlinarith
  have root : |√M * 2 ^ S - T * 2 ^ S| ≤ 2.2 := by
    have e : (√M * 2 ^ S - T * 2 ^ S) * (√M + T) = M * 2 ^ S - T * T * 2 ^ S := by linear_combination 2 ^ S * sM
    have h₁ : |√M * 2 ^ S - T * 2 ^ S| * (√M + T) ≤ 1.21 * (T * T) + 1 := by
      rw [← abs_of_pos (by linarith : 0 < √M + T), ← abs_mul, e]; exact Mn
    have h₂ : 1.21 * (T * T) + 1 ≤ 2.2 * (√M + T) := by nlinarith
    exact le_of_mul_le_mul_right (h₁.trans h₂) (by linarith)
  -- the product
  obtain ⟨p₁, p₂⟩ := natDiv_near (m * rsqrtQ S m) hP
  push_cast at p₁ p₂
  set y := (rsqrtQ S m : ℝ)
  have prod : |(m : ℝ) * y / 2 ^ S - √M * 2 ^ S| ≤ 5.4 := by
    have e : (m : ℝ) * y / 2 ^ S - √M * 2 ^ S = √M * (2 ^ S * (y * √M / 2 ^ S - 1)) := by
      rw [mM]; field_simp; linear_combination (-y) * sM
    rw [e, abs_mul, abs_mul, abs_of_pos P, abs_of_pos (by linarith : 0 < √M)]
    calc √M * (2 ^ S * |y * √M / 2 ^ S - 1|) ≤ 2 * (2 ^ S * (2.7 / 2 ^ S)) := by gcongr
      _ = _ := by field_simp; norm_num
  -- the first summand
  obtain ⟨b₁, b₂⟩ := natDiv_near a (d := 2 ^ h) (by positivity)
  push_cast at b₁ b₂
  have first : |((a / 2 ^ h : ℕ) : ℝ) - A / 2 ^ h * 2 ^ S| ≤ 1.5 := by
    have e : ((a / 2 ^ h : ℕ) : ℝ) - A / 2 ^ h * 2 ^ S = (((a / 2 ^ h : ℕ) : ℝ) - a / 2 ^ h) + (a - A * 2 ^ S) / 2 ^ h := by
      field_simp; ring
    have h₁ : |(a - A * 2 ^ S) / 2 ^ h| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos H, div_le_iff₀ H]; linarith
    have h₂ : |((a / 2 ^ h : ℕ) : ℝ) - a / 2 ^ h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith
  have total : |(v : ℝ) - (A + √C) / 2 ^ h * 2 ^ S| ≤ 11 := by
    have e : (v : ℝ) - (A + √C) / 2 ^ h * 2 ^ S = (((a / 2 ^ h : ℕ) : ℝ) - A / 2 ^ h * 2 ^ S)
        + (((m * rsqrtQ S m / 2 ^ S : ℕ) : ℝ) - m * y / 2 ^ S) + (m * y / 2 ^ S - √M * 2 ^ S) + (√M * 2 ^ S - T * 2 ^ S) := by
      rw [vm, hT]; push_cast; ring
    have h₂ : |((m * rsqrtQ S m / 2 ^ S : ℕ) : ℝ) - m * y / 2 ^ S| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    linarith
  have AT : A / 2 ^ h ≤ T := by rw [hT]; gcongr; exact le_sqrt_of_sq_le (by rw [hC]; linarith)
  refine ⟨total, ?_, ?_, ?_⟩
  · -- the argument is at least 1: √m is 1 exactly where x² is below a unit
    by_cases hz : a * a / 2 ^ S = 0
    · have c₁ : c = 2 ^ S := by change a * a / 2 ^ S + 2 ^ S = _; rw [hz, zero_add]
      have h₀ : h = 0 := by
        have : c.size = S + 1 := by rw [c₁, Nat.size_pow]
        change (c.size - 1 - S) / 2 = 0; rw [this]; omega
      have m₀ : m = 2 ^ S := by rw [hm, c₁, h₀]; simp
      have seed : rsqrtSeed S (2 ^ S) = 2 ^ S := by
        have e : (if 60 ≤ S then 2 ^ S / 2 ^ (S - 60) else 2 ^ S * 2 ^ (60 - S)) = 2 ^ 30 * 2 ^ 30 := by
          split_ifs with h
          · rw [Nat.pow_div (by omega) (by norm_num), ← pow_add]; congr 1; omega
          · rw [← pow_add, ← pow_add]; congr 1; omega
        unfold rsqrtSeed
        rw [e, Nat.sqrt_eq, pow_add, Nat.mul_div_cancel _ (by positivity)]
      have step : rsqrtStep S (2 ^ S) (2 ^ S) = 2 ^ S := by
        unfold rsqrtStep
        rw [Nat.mul_div_cancel _ hP, Nat.mul_div_cancel _ hP, Nat.mul_div_cancel_left _ hP]; omega
      have fix : rsqrtQ S (2 ^ S) = 2 ^ S := by
        unfold rsqrtQ; rw [seed]; exact Function.iterate_fixed step _
      rw [vm, m₀, fix, Nat.mul_div_cancel _ hP]; exact Nat.le_add_left _ _
    · -- past it, x itself outweighs every error
      have aP : 2 ^ S ≤ a * a := by
        by_contra hc
        exact hz (Nat.div_eq_of_lt (not_le.1 hc))
      have aP' : (2 : ℝ) ^ S ≤ a * a := by exact_mod_cast aP
      have a₃ : (4096 : ℝ) ≤ a := by
        by_contra hc
        push Not at hc
        have : (a : ℝ) * a < 4096 * 4096 := by gcongr
        linarith
      have A₂ : 4095 ≤ A * 2 ^ S := by linarith
      have : (2 : ℝ) ^ S ≤ v := by
        have low := (abs_le.1 total).1
        rcases Nat.eq_zero_or_pos h with h₀ | h₀
        · rw [h₀, pow_zero, div_one] at low
          have : 1 ≤ √C := one_le_sqrt.2 C₁
          have : 1 * 2 ^ S ≤ √C * 2 ^ S := by gcongr
          linarith
        · -- with h ≥ 1, x² + 1 ≥ 4 up to a unit, and x ≥ √3
          have H₂ : (2 : ℝ) ≤ 2 ^ h := by calc (2 : ℝ) = 2 ^ 1 := by norm_num
                                              _ ≤ _ := pow_le_pow_right₀ (by norm_num) h₀
          have A₃ : 0.5 ≤ A / 2 ^ h := by
            rw [le_div_iff₀ H]
            have t : 0.99 * 2 ^ h ≤ √C := by rw [hT, le_div_iff₀ H] at T₁; exact T₁
            have : (0.99 * 2 ^ h) ^ 2 ≤ C := by rw [← sq_sqrt (by linarith : 0 ≤ C)]; gcongr
            by_contra hc
            push Not at hc
            have : A ^ 2 ≤ (0.5 * 2 ^ h) ^ 2 := by gcongr
            nlinarith
          have : (0.5 + 0.99) * 2 ^ S ≤ (A + √C) / 2 ^ h * 2 ^ S := by
            rw [add_div]; gcongr
          linarith
      exact_mod_cast this
  · have : (v : ℝ) < 2 ^ (S + 3) := by
      have up := (abs_le.1 total).2
      have : (A + √C) / 2 ^ h * 2 ^ S ≤ 4.02 * 2 ^ S := by rw [add_div]; gcongr; linarith
      rw [pow_add]; linarith
    exact_mod_cast this
  · -- 4^h ≤ c/2^S, about A² + 1
    have : (2 : ℝ) ^ (2 * h) ≤ 2 ^ (2 * mag + 2) := by
      have h₁ : (c : ℝ) ≤ 1.5 * C * 2 ^ S := by
        have := (abs_le.1 cC).2
        have : C * 16777216 ≤ C * 2 ^ S := by gcongr
        linarith
      have h₂ : (2 : ℝ) ^ (2 * h) * 2 ^ S ≤ 1.5 * C * 2 ^ S := by linarith
      have h₃ := le_of_mul_le_mul_right h₂ P
      have h₄ : A ^ 2 ≤ (2 ^ mag) ^ 2 := by gcongr
      have h₅ : (1 : ℝ) ≤ (2 ^ mag) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have h₆ : (2 : ℝ) ^ (2 * mag + 2) = (2 ^ mag) ^ 2 * 4 := by rw [← pow_mul, pow_add, mul_comm mag 2]; norm_num
      rw [h₆]; linarith
    have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega

/-- The error of `log_fixed`, by the size of its argument. -/
theorem logFixed_error {S a k : ℕ} (ha : a < 2 ^ (S + k + 1)) (da : ℕ) : (logFixed S a da).2 ≤ 3 * da + 17 + k := by
  have z : a.size ≤ S + k + 1 := Nat.size_le.2 ha
  have d : ∀ n : ℕ, da / 2 ^ n ≤ da := fun n => Nat.div_le_self _ _
  unfold logFixed
  dsimp only
  split_ifs
  · have := d (a.size - 1 - S + 1); omega
  · have := d (a.size - 1 - S); omega

/-- What the three have in common: within the stated error, which leaves an interval of 2^-(W + 4). -/
structure CoreSpec (a : Approx) (y : ℝ) (W : ℕ) : Prop where
  holds : a.Holds y
  error : a.error ≠ 2 ^ 64 - 1
  width : 2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 1 / 2 ^ (W + 4)

theorem coreSpec_of {bits mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) {v : ℤ} {e : ℕ} {y : ℝ}
    (h : |(v : ℝ) - y * 2 ^ ahypScale bits mag W| ≤ e) (he : e ≤ 111 + mag + bits) :
    CoreSpec ⟨v, ahypScale bits mag W, e⟩ y W := by
  obtain ⟨-, z, hS⟩ := ahypScale_ge bits mag W
  refine ⟨?_, ?_, ?_⟩
  · unfold Approx.Holds; dsimp only; rw [zpow_natCast, abs_sub_comm]; exact h
  · dsimp only; omega
  · dsimp only
    rw [zpow_neg, zpow_natCast, hS, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 2 * e * 2 ^ (W + 4) ≤ 2 ^ (W + 12 + (2 * bits + mag).size) := by
      have split : 2 ^ (W + 12 + (2 * bits + mag).size) = 256 * 2 ^ (2 * bits + mag).size * 2 ^ (W + 4) := by
        rw [show W + 12 + (2 * bits + mag).size = 8 + (2 * bits + mag).size + (W + 4) by ring, pow_add, pow_add]; norm_num
      rw [split]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this

/-- **asinh's core.** -/
theorem asinhCore_spec {bits mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) (hW : 16 ≤ W) (hW' : W ≤ 4096) {x : ℚ}
    (hx : |(x : ℝ)| ≤ 2 ^ mag) : CoreSpec (asinhCore bits mag x W) (arsinh x) W := by
  obtain ⟨g₁, g₂, -⟩ := ahypScale_ge bits mag W
  have hS' := ahypScale_le hb' hW'
  have hS : 24 ≤ ahypScale bits mag W := by omega
  have A₀ := abs_nonneg (x : ℝ)
  have ha := toScale_nat (abs_nonneg x) (ahypScale bits mag W)
  rw [Rat.cast_abs] at ha
  obtain ⟨t₁, t₂, t₃, t₄⟩ := asinhArg_err hS A₀ ha hx
  unfold asinhCore
  dsimp only
  set S := ahypScale bits mag W
  set a := (toScale |x| S).toNat
  set c := a * a / 2 ^ S + 2 ^ S
  set h := (c.size - 1 - S) / 2
  set v := a / 2 ^ h + c / 2 ^ (2 * h) * rsqrtQ S (c / 2 ^ (2 * h)) / 2 ^ S
  have big : 1000 * 30 ≤ 2 ^ S := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hS : 2 ^ 24 ≤ 2 ^ S)
  have l := logFixed_spec hS hS' t₂ (da := 30) (t₁.trans (by norm_num)) big
  have le := logFixed_error (k := 2) t₃ 30
  obtain ⟨-, e⟩ := arsinh_split A₀ h
  have n := ln2Q_err (W := S) (by omega)
  have near : |(((logFixed S v 30).1 + h * ln2Q S : ℤ) : ℝ) - arsinh |(x : ℝ)| * 2 ^ S| ≤ ((logFixed S v 30).2 + h + 1 : ℕ) := by
    rw [e]; push_cast
    have d : ((logFixed S v 30).1 : ℝ) + h * (ln2Q S : ℝ) - (log ((|(x : ℝ)| + √(1 + |(x : ℝ)| ^ 2)) / 2 ^ h) + h * log 2) * 2 ^ S
        = ((logFixed S v 30).1 - log ((|(x : ℝ)| + √(1 + |(x : ℝ)| ^ 2)) / 2 ^ h) * 2 ^ S) + h * (ln2Q S - log 2 * 2 ^ S) := by ring
    have : |(h : ℝ) * ((ln2Q S : ℝ) - log 2 * 2 ^ S)| ≤ h * 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h)]; gcongr
    rw [d]; exact (abs_add_le _ _).trans (by linarith)
  refine coreSpec_of hb hb' ?_ (by omega)
  split_ifs with hn
  · have xn : (x : ℝ) < 0 := by exact_mod_cast hn
    rw [abs_of_neg xn, arsinh_neg] at near
    rw [← abs_neg]; push_cast at near ⊢; convert near using 2; ring
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 hn : (0 : ℝ) ≤ x)] at near; exact near

/-- **acosh's core.** -/
theorem acoshCore_spec {bits mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) (hW : 16 ≤ W) (hW' : W ≤ 4096) {x : ℚ}
    (x₁ : 1 ≤ x) (hx : (x : ℝ) ≤ 2 ^ mag) : CoreSpec (acoshCore bits mag x W) (arcosh x) W := by
  obtain ⟨g₁, g₂, -⟩ := ahypScale_ge bits mag W
  have hS' := ahypScale_le hb' hW'
  have hS : 24 ≤ ahypScale bits mag W := by omega
  have ha := toScale_nat (by linarith : 0 ≤ x) (ahypScale bits mag W)
  have x₁' : (1 : ℝ) ≤ x := by exact_mod_cast x₁
  have r₀ : 0 ≤ x ^ 2 - 1 := by nlinarith
  have r₀' : (0 : ℝ) ≤ (x : ℝ) ^ 2 - 1 := by nlinarith
  unfold acoshCore
  dsimp only
  set S := ahypScale bits mag W
  have s₁ := scale_big hS
  have key : (√((x : ℝ) ^ 2 - 1) * 2 ^ S * (x ^ 2 - 1).den) ^ 2
      = (((x ^ 2 - 1).num.natAbs * (x ^ 2 - 1).den * 2 ^ (2 * S) : ℕ) : ℝ) := by
    push_cast
    have e : (((x ^ 2 - 1 : ℚ)) : ℝ) = (x : ℝ) ^ 2 - 1 := by push_cast; rfl
    rw [num_den, e, abs_of_nonneg r₀', mul_pow, mul_pow, sq_sqrt r₀', ← pow_mul, mul_comm S 2]; ring
  obtain ⟨q₁, q₂⟩ := floor_root (by norm_num) (iroot_spec (.inl rfl) _) (x ^ 2 - 1).den_pos (by positivity) key
  set q := iroot 2 ((x ^ 2 - 1).num.natAbs * (x ^ 2 - 1).den * 2 ^ (2 * S)) / (x ^ 2 - 1).den
  set a := (toScale x S).toNat
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  have v₁ : |((a + q : ℕ) : ℝ) - (x + √((x : ℝ) ^ 2 - 1)) * 2 ^ S| ≤ (2 : ℕ) := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have v₂ : 2 ^ S ≤ a + q := by
    have : (2 : ℝ) ^ S < a + 1 := by
      have : 1 * 2 ^ S ≤ (x : ℝ) * 2 ^ S := by gcongr
      linarith
    have : 2 ^ S < a + 1 := by exact_mod_cast this
    exact (Nat.lt_succ_iff.1 this).trans (Nat.le_add_right _ _)
  have v₃ : a + q < 2 ^ (S + (mag + 1) + 1) := by
    have r : √((x : ℝ) ^ 2 - 1) ≤ x := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
    have h₁ : √((x : ℝ) ^ 2 - 1) * 2 ^ S ≤ 2 ^ mag * 2 ^ S := by gcongr; exact r.trans hx
    have h₂ : (x : ℝ) * 2 ^ S ≤ 2 ^ mag * 2 ^ S := by gcongr
    have h₃ : 1 * 2 ^ S ≤ (2 : ℝ) ^ mag * 2 ^ S := by gcongr; exact one_le_pow₀ (by norm_num)
    have : (((a + q : ℕ)) : ℝ) < 2 ^ (S + (mag + 1) + 1) := by
      have e : (2 : ℝ) ^ (S + (mag + 1) + 1) = 4 * (2 ^ mag * 2 ^ S) := by rw [pow_add, pow_add, pow_add]; norm_num; ring
      push_cast; rw [e]; linarith
    exact_mod_cast this
  have big : 1000 * 2 ≤ 2 ^ S := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hS : 2 ^ 24 ≤ 2 ^ S)
  have l := logFixed_spec hS hS' v₂ v₁ big
  have le := logFixed_error v₃ 2
  exact coreSpec_of hb hb' l (by omega)

theorem artanh_neg' (x : ℝ) : artanh (-x) = -artanh x := by
  unfold artanh
  rw [← log_inv, ← sqrt_inv, inv_div, sub_neg_eq_add, ← sub_eq_add_neg]

/-- **atanh's core.** -/
theorem atanhCore_spec {bits mag W : ℕ} (hb : 1 ≤ bits) (hb' : 2 * bits + mag ≤ 2 ^ 12) (hW : 16 ≤ W) (hW' : W ≤ 4096) {x : ℚ}
    (hx : |x| < 1) (hd : x.den ≤ 2 ^ bits) : CoreSpec (atanhCore bits mag x W) (artanh x) W := by
  obtain ⟨g₁, g₂, -⟩ := ahypScale_ge bits mag W
  have hS' := ahypScale_le hb' hW'
  have hS : 24 ≤ ahypScale bits mag W := by omega
  have x₀ := abs_nonneg x
  have hx' : |(x : ℝ)| < 1 := by rw [← Rat.cast_abs]; exact_mod_cast hx
  have x₀' := abs_nonneg (x : ℝ)
  have q₀ : 0 < (1 + |x|) / (1 - |x|) := div_pos (by linarith) (by linarith)
  have qe : (((1 + |x|) / (1 - |x|) : ℚ) : ℝ) = (1 + |(x : ℝ)|) / (1 - |(x : ℝ)|) := by push_cast; rfl
  unfold atanhCore
  dsimp only
  set S := ahypScale bits mag W
  have l := logExact_spec hS hS' q₀
  have q₁ : (2 : ℝ) ^ (-((bits + 1 : ℕ) : ℤ)) ≤ (((1 + |x|) / (1 - |x|) : ℚ) : ℝ) := by
    rw [qe, le_div_iff₀ (by linarith)]
    have : (2 : ℝ) ^ (-((bits + 1 : ℕ) : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    calc _ ≤ 1 * (1 - |(x : ℝ)|) := by gcongr
      _ ≤ _ := by linarith
  -- 1 − |x| is at least a unit of the denominator
  have far : 1 / (2 : ℝ) ^ bits ≤ 1 - |(x : ℝ)| := by
    have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
    have n := num_den x
    have : x.num.natAbs + 1 ≤ x.den := by
      have : ((x.num.natAbs : ℕ) : ℝ) < x.den := by rw [n]; nlinarith
      exact_mod_cast this
    have : ((x.num.natAbs : ℕ) : ℝ) + 1 ≤ x.den := by exact_mod_cast this
    have h₁ : 1 / (x.den : ℝ) ≤ 1 - |(x : ℝ)| := by rw [div_le_iff₀ d₀]; rw [n] at this; linarith
    refine le_trans ?_ h₁
    gcongr; exact_mod_cast hd
  have q₂ : (((1 + |x|) / (1 - |x|) : ℚ) : ℝ) ≤ 2 ^ ((bits + 1 : ℕ) : ℤ) := by
    rw [qe, div_le_iff₀ (by linarith), zpow_natCast, pow_succ]
    have : 1 ≤ 2 ^ bits * (1 - |(x : ℝ)|) := by rw [div_le_iff₀ (by positivity)] at far; linarith
    linarith
  have le := logExact_error q₀ q₁ q₂ S
  set v := logExact S ((1 + |x|) / (1 - |x|))
  have half : ((v.1 / 2 : ℤ) : ℝ) ≤ v.1 / 2 ∧ (v.1 : ℝ) / 2 - 1 / 2 ≤ ((v.1 / 2 : ℤ) : ℝ) := by
    have : 2 * (v.1 / 2) ≤ v.1 ∧ v.1 ≤ 2 * (v.1 / 2) + 1 := by omega
    obtain ⟨h₁, h₂⟩ := this
    have h₁ : 2 * ((v.1 / 2 : ℤ) : ℝ) ≤ v.1 := by exact_mod_cast h₁
    have h₂ : (v.1 : ℝ) ≤ 2 * ((v.1 / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h₂
    constructor <;> linarith
  have he : (v.2 : ℝ) / 2 + 1 / 2 ≤ ((v.2 / 2 + 1 : ℕ) : ℝ) := by
    have : v.2 + 1 ≤ 2 * (v.2 / 2 + 1) := by omega
    have : (v.2 : ℝ) + 1 ≤ 2 * ((v.2 / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have near : |((v.1 / 2 : ℤ) : ℝ) - artanh |(x : ℝ)| * 2 ^ S| ≤ ((v.2 / 2 + 1 : ℕ) : ℝ) := by
    rw [artanh_eq_half_log ⟨by linarith, hx'.le⟩, ← qe]
    obtain ⟨l₁, l₂⟩ := abs_le.1 l
    rw [abs_le]; constructor <;> linarith [half.1, half.2]
  refine coreSpec_of hb hb' ?_ (by omega)
  split_ifs with hn
  · have xn : (x : ℝ) < 0 := by exact_mod_cast hn
    rw [abs_of_neg xn, artanh_neg'] at near
    rw [← abs_neg]; push_cast at near ⊢; convert near using 2; ring
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 hn : (0 : ℝ) ≤ x)] at near; exact near

end Libq
