module

public import Libq.PowDouble
public import Libq.LogCore

/-!
# pow's integer core

`pow_core` (include/q/math/detail/cores.hpp): e·ln b in fixed point, then `exp_fixed`; and `exact_pow`, whose result is the
true value.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `pow_core::run<W>` for an exponent below `2^MagE` and a base whose fraction has `bits` bits. -/
def powCore (MagE KMax bits : ℕ) (x e : ℚ) (W : ℕ) : Approx :=
  let S := W + 12 + KMax
  let l := logExact (S + MagE + bits.size) x
  expFixed KMax S (l.2 / 2 ^ bits.size + 2) (nearDiv (truncDiv (l.1 * e.num) e.den) (2 ^ (MagE + bits.size)))

/-- `exact_root`: the largest r with r^q ≤ n, bit by bit, where r^q = n. -/
def rootBits (n q : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | i + 1, r => rootBits n q i (if (r + 2 ^ i) ^ q ≤ n then r + 2 ^ i else r)
def exactRoot (n q : ℕ) : Option ℕ :=
  if q = 1 ∨ n = 0 ∨ n = 1 then some n
  else let r := rootBits n q ((n.size + q - 1) / q) 0; if r ^ q = n then some r else none

/-- `exact_pow` with a result of `PL` limbs. -/
def exactPow (PL : ℕ) (x e : ℚ) : Option ℚ :=
  if e = 0 ∨ x = 1 then some 1
  else if 31 < e.den.size ∨ max x.num.natAbs.size x.den.size < e.den then none
  else match exactRoot x.num.natAbs e.den, exactRoot x.den e.den with
  | some n, some d =>
    if 31 < e.num.natAbs.size ∨ 64 * PL - 8 < e.num.natAbs * (n.size + d.size) then none
    else some (if e < 0 then d ^ e.num.natAbs / n ^ e.num.natAbs else n ^ e.num.natAbs / d ^ e.num.natAbs)
  | _, _ => none

/-! ## The exact results -/

theorem exactRoot_spec {n q r : ℕ} (hq : q ≠ 0) (h : exactRoot n q = some r) : r ^ q = n := by
  unfold exactRoot at h
  split_ifs at h with h₁
  · rw [Option.some.injEq] at h
    rcases h₁ with rfl | rfl | rfl <;> subst h
    · exact pow_one _
    · exact zero_pow hq
    · exact one_pow _
  · dsimp only at h
    split_ifs at h with h₃
    rw [Option.some.injEq] at h
    rw [← h]; exact h₃

/-- **`exact_pow` gives the true value.** -/
theorem exactPow_spec {PL : ℕ} {x e r : ℚ} (hx : 0 < x) (h : exactPow PL x e = some r) : exp (e * log x) = r := by
  unfold exactPow at h
  by_cases h₁ : e = 0 ∨ x = 1
  · rw [ite_eq_left h₁, Option.some.injEq] at h
    rcases h₁ with rfl | rfl <;> simp [← h]
  rw [ite_eq_right h₁] at h
  by_cases h₂ : 31 < e.den.size ∨ max x.num.natAbs.size x.den.size < e.den
  · rw [ite_eq_left h₂] at h; cases h
  rw [ite_eq_right h₂] at h
  split at h
  · next n d hn hd =>
    by_cases h₃ : 31 < e.num.natAbs.size ∨ 64 * PL - 8 < e.num.natAbs * (n.size + d.size)
    · rw [ite_eq_left h₃] at h; cases h
    rw [ite_eq_right h₃, Option.some.injEq] at h
    have q₀ : e.den ≠ 0 := e.den_nz
    have n₁ := exactRoot_spec q₀ hn
    have d₁ := exactRoot_spec q₀ hd
    have num : 0 < x.num := Rat.num_pos.2 hx
    have n₀ : (0 : ℝ) < n := by
      have : n ≠ 0 := fun h => by rw [h, zero_pow q₀] at n₁; omega
      exact_mod_cast Nat.pos_of_ne_zero this
    have d₀ : (0 : ℝ) < d := by
      have : d ≠ 0 := fun h => by rw [h, zero_pow q₀] at d₁; exact x.den_nz d₁.symm
      exact_mod_cast Nat.pos_of_ne_zero this
    have xe : (x : ℝ) = ((n : ℝ) / d) ^ e.den := by
      have a : (x.num : ℝ) = (n : ℝ) ^ e.den := by
        have : ((n ^ e.den : ℕ) : ℤ) = x.num := by rw [n₁]; omega
        rw [← this]; push_cast; ring
      have c : (x.den : ℝ) = (d : ℝ) ^ e.den := by exact_mod_cast d₁.symm
      rw [Rat.cast_def x, a, c, div_pow]
    have ee : (e : ℝ) * e.den = e.num := by
      have := Rat.cast_def (K := ℝ) e
      rw [this]; field_simp
    have key : (e : ℝ) * log x = e.num * log ((n : ℝ) / d) := by
      rw [xe, log_pow, ← mul_assoc, ee]
    have nd : (0 : ℝ) < (n : ℝ) / d := by positivity
    rw [key, ← h]
    split_ifs with sg
    · have k : (e.num : ℝ) = -((e.num.natAbs : ℕ) : ℝ) := by
        have : e.num = -(e.num.natAbs : ℤ) := by have := Rat.num_neg.2 sg; omega
        exact_mod_cast this
      generalize e.num.natAbs = k' at *
      rw [k, neg_mul, exp_neg, mul_comm, exp_mul, exp_log nd, rpow_natCast, div_pow, inv_div]; push_cast; rfl
    · have k : (e.num : ℝ) = ((e.num.natAbs : ℕ) : ℝ) := by
        have : e.num = (e.num.natAbs : ℤ) := by have := Rat.num_nonneg.2 (not_lt.1 sg); omega
        exact (congrArg (Int.cast (R := ℝ)) this).trans (Int.cast_natCast _)
      generalize e.num.natAbs = k' at *
      rw [k, mul_comm, exp_mul, exp_log nd, rpow_natCast, div_pow]; push_cast; rfl
  · exact absurd h (by simp)

/-! ## The core -/

/-- What a precision gives for the value `y`: a stand-in past `2^KMax`, one below the scale, or a value within its error. -/
def PowCase (KMax W : ℕ) (a : Approx) (y : ℝ) : Prop :=
  a = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ y
    ∨ a = ⟨1, (W + 12 + KMax : ℕ) + 2, 1⟩ ∧ y ≤ 2 ^ (-((W + 12 + KMax : ℕ) + 2 : ℤ))
    ∨ a.Holds y ∧ a.error ≤ 58 + 2 * (W + 12 + KMax) ∧ a.error ≠ 2 ^ 64 - 1 ∧ y ≤ 2 ^ (KMax + 1)
      ∧ 2 ^ (-a.scale) ≤ 1.5 * 2 ^ (-((W + 12 + KMax : ℕ) : ℤ)) * y

/-- **`pow_core`** up to |e·ln b| = 2^16. -/
theorem powCore_spec {MagE KMax bits W : ℕ} (hW : 16 ≤ W) (hb : 1 ≤ bits) (hS : W + 12 + KMax + MagE + bits.size ≤ 2 ^ 14)
    {x e : ℚ} (hx : 0 < x) (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) (he : |(e : ℝ)| ≤ 2 ^ MagE)
    (hy : |(e : ℝ) * log x| ≤ 65536) : PowCase KMax W (powCore MagE KMax bits x e W) (exp (e * log x)) := by
  unfold PowCase
  unfold powCore
  dsimp only
  set S := W + 12 + KMax with hS'
  have l := logExact_spec (S := S + MagE + bits.size) (by omega) hS hx
  have E := logExact_error hx x₁ x₂ (S + MagE + bits.size)
  set L := logExact (S + MagE + bits.size) x
  set d := bits.size with hd
  have d₀ : bits < 2 ^ d := Nat.lt_size_self bits
  have dt : L.2 / 2 ^ d + 2 ≤ 22 := by
    have : L.2 / 2 ^ d ≤ 18 := by
      refine Nat.div_le_of_le_mul ?_
      have : 2 ≤ 2 ^ d := by omega
      nlinarith
    omega
  have D : (0 : ℝ) < 2 ^ (MagE + d) := by positivity
  have q := truncDiv_err (L.1 * e.num) e.den_pos
  have t := nearDiv_err (truncDiv (L.1 * e.num) e.den) (d := 2 ^ (MagE + d)) (by positivity)
  set Q := truncDiv (L.1 * e.num) e.den
  set T := nearDiv Q (2 ^ (MagE + d))
  have de : (0 : ℝ) < e.den := by exact_mod_cast e.den_pos
  have qe : ((L.1 * e.num : ℤ) : ℝ) / e.den = L.1 * e := by rw [Rat.cast_def e]; push_cast; ring
  rw [qe] at q
  push_cast at t
  -- the product, scaled back
  have key : |(T : ℝ) - e * log x * 2 ^ S| ≤ ((L.2 / 2 ^ d + 2 : ℕ) : ℝ) := by
    have e₁ : (T : ℝ) - e * log x * 2 ^ S
        = (T - Q / 2 ^ (MagE + d)) + ((Q - L.1 * e) + e * (L.1 - log x * 2 ^ (S + MagE + d))) / 2 ^ (MagE + d) := by
      have : (2 : ℝ) ^ (S + MagE + d) = 2 ^ S * 2 ^ (MagE + d) := by rw [add_assoc, pow_add]
      rw [this]; field_simp; ring
    have a : |((Q : ℝ) - L.1 * e) + e * (L.1 - log x * 2 ^ (S + MagE + d))| ≤ 1 + 2 ^ MagE * L.2 := by
      refine (abs_add_le _ _).trans (add_le_add q ?_)
      rw [abs_mul]; gcongr
    have c : (1 + 2 ^ MagE * (L.2 : ℝ)) / 2 ^ (MagE + d) ≤ 1 / 2 + (L.2 : ℝ) / 2 ^ d := by
      have p₁ : (1 : ℝ) ≤ 2 ^ MagE := one_le_pow₀ (by norm_num)
      have p₂ : (2 : ℝ) ≤ 2 ^ d := by
        have : 2 ≤ 2 ^ d := by omega
        exact_mod_cast this
      rw [add_div, pow_add]
      refine add_le_add ?_ (le_of_eq (by field_simp))
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have f : (L.2 : ℝ) / 2 ^ d ≤ ((L.2 / 2 ^ d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := L.2) (b := 2 ^ d) (by positivity)
      have : L.2 ≤ (L.2 / 2 ^ d + 1) * 2 ^ d := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
    rw [e₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos D]
    have : |((Q : ℝ) - L.1 * e) + e * (L.1 - log x * 2 ^ (S + MagE + d))| / 2 ^ (MagE + d)
        ≤ (1 + 2 ^ MagE * (L.2 : ℝ)) / 2 ^ (MagE + d) := by gcongr
    push_cast; linarith
  rcases expFixed_cases (KMax := KMax) (by omega) hy (by omega) key with h | h | ⟨h₁, h₂, h₃⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h₁, by omega, h₃⟩)

end Libq
