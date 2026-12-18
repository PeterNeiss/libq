module

public import Libq.Relative
public import Libq.LogHL
public import Libq.InvHypCore

/-!
# asinh, acosh and atanh on the double tier

`log_k::asinh`, `acosh` and `atanh` (include/q/math/detail/fp.hpp). The plain forms are sums of logarithms; the sharp ones
of asinh and acosh are ln(1 + u) with u as a pair of doubles, so that small results keep their relative error.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- asinh's plain form, for `a = |x|`. -/
def asinhPlain (N : ℕ) (a : α) : α :=
  if a ≤ 1 then b.logValue N (b.rnd (a + b.root (b.rnd (a * a + 1))))
  else b.rnd (b.logValue N a + b.logValue N (b.rnd (1 + b.root (b.rnd (1 + b.rnd (1 / b.rnd (a * a)))))))
/-- acosh's: the root s of 1 − 1/x², and ln x + ln(1 + s). -/
def acoshRoot (x : α) : α := b.root (b.rnd (1 - b.rnd (1 / b.rnd (x * x))))
def acoshPlain (N : ℕ) (x : α) : α := b.rnd (b.logValue N x + b.logValue N (b.rnd (1 + b.acoshRoot x)))
/-- atanh, for `a = |x|`. -/
def atanhValue (N : ℕ) (a : α) : α := b.rnd (1 / 2 * b.logValue N (b.rnd (b.rnd (1 + a) / b.rnd (1 - a))))

/-- `log1p_hl`: ln(1 + u) for u = uh + ul. -/
def log1p (uh ul : α) : α :=
  let w := b.twoSum 1 uh
  let v := b.logHL w.hi
  b.rnd (v.hi + b.rnd (v.lo + b.rnd (b.rnd (w.lo + ul) / w.hi)))
def asinhSharp (a : α) : α :=
  let u := b.twoSum a (b.rnd (b.rnd (a * a) / b.rnd (1 + b.root (b.rnd (a * a + 1)))))
  b.log1p u.hi u.lo
def acoshSharp (x : α) : α :=
  let y := b.rnd (x - 1)
  let u := b.twoSum y (b.root (b.rnd (y * y + b.rnd (y + y))))
  b.log1p u.hi u.lo

/-- The bounds `Rel·v + Abs + tiny`, and acosh's with the root's part. -/
def logAbsBound (Rel Abs v : α) : α := b.rnd (b.rnd (b.prod 80 Rel v + Abs) + 1 / 2 ^ 500)
def acoshBound (Rel Abs C v s : α) : α := b.rnd (b.rnd (b.rnd (b.prod 81 Rel v + Abs) + b.rnd (C / s)) + 1 / 2 ^ 500)
end Machine

/-! ## Small facts -/

theorem low_900 {y : ℝ} (h : 1 / 2 ^ 250 ≤ y) : 2 ^ (-900 : ℤ) ≤ y := by
  have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (e ▸ h)
theorem low_1800 {y : ℝ} (h : 1 / 2 ^ 250 ≤ y) : 2 ^ (-1800 : ℤ) ≤ y :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (low_900 h)

/-- A double past 1 is at least a unit of 2^-52 past it. -/
theorem IsDouble.past_one {x : ℝ} (hx : IsDouble x) (h : 1 < x) : 1 + 2 * U ≤ x := by
  obtain ⟨n, hn⟩ := hx.multiple_of (t := -52) (by rw [abs_of_pos (by linarith)]; norm_num; exact h.le)
  have z : (2 : ℝ) ^ (-52 : ℤ) = 1 / 4503599627370496 := by norm_num
  rw [z] at hn
  have : ((4503599627370496 : ℤ) : ℝ) < n := by push_cast; linarith
  have : (4503599627370496 : ℤ) < n := by exact_mod_cast this
  have : ((4503599627370497 : ℤ) : ℝ) ≤ n := by exact_mod_cast this
  rw [U_val, hn]; push_cast at this; linarith

/-- And one below 1 at least 2^-53 below it. -/
theorem IsDouble.below_one {x : ℝ} (hx : IsDouble x) (h : x < 1) : x ≤ 1 - U := by
  rcases le_total x (1 / 2) with h' | h'
  · rw [U_val]; linarith
  obtain ⟨n, hn⟩ := hx.multiple_of (t := -53) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  have z : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
  rw [z] at hn
  have : (n : ℝ) < ((9007199254740992 : ℤ) : ℝ) := by push_cast; linarith
  have : n < (9007199254740992 : ℤ) := by exact_mod_cast this
  have : (n : ℝ) ≤ ((9007199254740991 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ 9007199254740991)
  rw [U_val, hn]; push_cast at this; linarith

theorem Rel.add_left {x y k c : ℝ} (hc : 0 ≤ c) (h : Rel x y k) : Rel (c + x) (c + y) k := by
  have := h.pos; have := h.nonneg; have := U_pos
  refine ⟨by linarith, ?_⟩
  rw [show c + x - (c + y) = x - y by ring]
  exact h.err.trans (by gcongr; linarith)

/-- `ln(1 + q)` to second order. -/
theorem log_one_add_near {q : ℝ} (h : |q| ≤ 1e-9) : |log (1 + q) - q| ≤ 0.50001 * q ^ 2 := by
  have e := abs_log_sub_add_sum_range_le (x := -q) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at e
  norm_num at e
  have q₀ := abs_nonneg q
  have c : |q| ^ 3 / (1 - |q|) ≤ 0.000001 * q ^ 2 := by
    rw [div_le_iff₀ (by linarith), ← sq_abs q]
    have : 0 ≤ |q| ^ 2 := by positivity
    calc |q| ^ 3 = |q| ^ 2 * |q| := by ring
      _ ≤ |q| ^ 2 * 1e-9 := by gcongr
      _ ≤ 0.000001 * |q| ^ 2 * (1 - 1e-9) := by linarith
      _ ≤ _ := by gcongr
  have sq := sq_nonneg q
  obtain ⟨e₁, e₂⟩ := abs_le.1 (e.trans c)
  rw [abs_le]; constructor <;> linarith

/-! ## ln(1 + u) -/

theorem hlRel_bounds : 0 ≤ ((hlRel : ℚ) : ℝ) ∧ ((hlRel : ℚ) : ℝ) ≤ 14 / 100 * U := by
  obtain ⟨R₁, R₂, R₃, -⟩ := splitRel_facts
  have R₁' : ((splitRel : ℚ) : ℝ) ≤ ((hlRel : ℚ) : ℝ) := by exact_mod_cast R₁
  have R₂' : ((10 / 100 * u : ℚ) : ℝ) ≤ ((splitRel : ℚ) : ℝ) := by exact_mod_cast R₂
  have R₃' : ((hlRel : ℚ) : ℝ) ≤ ((14 / 100 * u : ℚ) : ℝ) := by exact_mod_cast R₃
  push_cast at R₂' R₃'
  rw [u_cast] at R₂' R₃'
  exact ⟨by have := U_pos; linarith, R₃'⟩

set_option maxHeartbeats 1000000 in
/-- **`log1p_hl`**: ln(1 + u) for a pair u = uh + ul ≥ 0, relatively. -/
theorem log1p_err (b : Build) {uh ul : ℝ} (o : (⟨uh, ul⟩ : DD ℝ).Ok) (h₀ : 0 ≤ uh) (h₁ : uh ≤ 2 ^ 200) :
    |b.log1p uh ul - log (1 + (uh + ul))| ≤ (2.1 * ((hlRel : ℚ) : ℝ) + 5.02 * U) * log (1 + (uh + ul)) + 100 * η
      ∧ 0 ≤ log (1 + (uh + ul)) ∧ 0 ≤ uh + ul := by
  have hU := U_val
  have hη := η_pos
  have U₀ := U_pos
  have one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
  have du : IsDouble uh := o.hi
  have dl : IsDouble ul := o.lo
  have l : |ul| ≤ U * uh := by have := o.small; rwa [abs_of_nonneg h₀] at this
  obtain ⟨w₁, w₂, w₃⟩ := b.twoSum_spec one du
  unfold Machine.log1p
  dsimp only
  set w := b.twoSum 1 uh
  have H₁ : 1 ≤ w.hi := by
    rw [w₃]; calc (1 : ℝ) = b.rnd 1 := (b.rnd_eq one).symm
               _ ≤ _ := b.rnd_mono (by linarith)
  have H₀ : 0 < w.hi := by linarith
  have wv : w.hi + w.lo = 1 + uh := w₂
  -- what 1 + uh loses: below uh, and below a last bit
  have e₁ : |w.lo| ≤ uh := by
    have := b.rnd_nearest (1 + uh) 1 one
    rw [← w₃, show (1 : ℝ) - (1 + uh) = -uh by ring, abs_neg, abs_of_nonneg h₀] at this
    have e : w.lo = -(w.hi - (1 + uh)) := by linarith
    rw [e, abs_neg]; exact this
  have e₂ : |w.lo| ≤ U * w.hi := by have := w₁.small; rwa [abs_of_pos H₀] at this
  set z := w.lo + ul with hz
  set u := uh + ul with hu
  have u₀ : 0 ≤ u := by have := (abs_le.1 l).1; rw [hU] at this; linarith
  have split : 1 + u = w.hi + z := by rw [hu, hz]; linarith
  have z₁ : |z| ≤ 1.000001 * uh := (abs_add_le _ _).trans (by rw [hU] at l; linarith)
  have uw : uh ≤ 1.000001 * w.hi := by have := (abs_le.1 e₂).2; rw [hU] at this; linarith
  have z₂ : |z| ≤ 2.00001 * U * w.hi := by
    refine (abs_add_le _ _).trans ?_
    have : U * uh ≤ U * (1.000001 * w.hi) := by gcongr
    have : 0 ≤ U * w.hi := by positivity
    linarith
  set q := z / w.hi with hq
  have q₁ : |q| ≤ 2.00001 * U := by rw [hq, abs_div, abs_of_pos H₀, div_le_iff₀ H₀]; exact z₂
  have q₂ : |q| ≤ |z| := by rw [hq, abs_div, abs_of_pos H₀]; exact div_le_self (abs_nonneg _) H₁
  have qs : |q| ≤ 1e-9 := q₁.trans (by rw [hU]; norm_num)
  obtain ⟨qa, qb⟩ := abs_le.1 qs
  set A := log (1 + u) with hA
  have As : A = log w.hi + log (1 + q) := by
    rw [hA, split, ← log_mul H₀.ne' (by linarith)]; congr 1; rw [hq]; field_simp
  have ln := log_one_add_near qs
  -- against the result: |q| ≤ A and ln w ≤ 2A
  have A₁ : u / (1 + u) ≤ A := by
    have := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + u)
    have e : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    rw [e] at this; exact this
  have A₀ : 0 ≤ A := le_trans (by positivity) A₁
  have qA : |q| ≤ 1.00001 * A := by
    rcases le_total uh (1 / 2 ^ 20) with h | h
    · have u₁ : 0.9999999 * uh ≤ u := by have := (abs_le.1 l).1; rw [hU] at this; linarith
      have u₂ : u ≤ 1e-6 := by have := (abs_le.1 l).2; rw [hU] at this; norm_num at h; linarith
      have : 0.999999 * u ≤ u / (1 + u) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    · have u₁ : 9e-7 ≤ u := by have := (abs_le.1 l).1; rw [hU] at this; norm_num at h; linarith
      have : 1e-7 ≤ u / (1 + u) := by rw [le_div_iff₀ (by linarith)]; linarith
      refine q₁.trans ?_
      rw [hU]; linarith
  have q2 : q ^ 2 ≤ 2.00002 * U * |q| := by rw [← sq_abs, sq]; gcongr; linarith
  have q2' : q ^ 2 ≤ 1e-9 * |q| := by rw [← sq_abs, sq]; gcongr
  have qn := abs_nonneg q
  have Uq₀ : 0 ≤ U * |q| := by positivity
  have L₀ : 0 ≤ log w.hi := log_nonneg H₁
  have lw : log w.hi ≤ 2.0001 * A := by
    have := (abs_le.1 ln).1; have := neg_abs_le q; linarith
  -- the pair of ln w
  have dw : IsDouble w.hi := w₁.hi
  have size : |log w.hi| ≤ 300000 := by
    rw [abs_of_nonneg L₀]
    have : w.hi ≤ 2 ^ 201 := by
      have := (abs_le.1 e₁).1
      have e : (2 : ℝ) ^ 201 = 2 * 2 ^ 200 := by norm_num
      have : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
      have := (abs_le.1 e₂).1
      have hh : w.hi ≤ 2 ^ 199 ∨ 2 ^ 199 ≤ w.hi := le_total _ _
      rw [hU] at this
      rcases hh with hh | hh
      · exact hh.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
      · norm_num at hh ⊢ h₁; linarith
    calc log w.hi ≤ log (2 ^ 201) := log_le_log H₀ this
      _ = 201 * log 2 := by rw [log_pow]; norm_num
      _ ≤ _ := by have := log_two_lt_d9; linarith
  obtain ⟨R₀, R₁⟩ := hlRel_bounds
  obtain ⟨v₁, v₂⟩ := logHL_err b H₀ dw size
  rw [abs_of_nonneg L₀] at v₂
  set v := b.logHL w.hi
  set R := ((hlRel : ℚ) : ℝ)
  have RL : R * log w.hi ≤ R * (2.0001 * A) := by gcongr
  have RA : R * A ≤ 14 / 100 * U * A := by gcongr
  have UA : 0 ≤ U * A := by positivity
  have RA₀ : 0 ≤ R * A := by positivity
  -- the remaining roundings
  have r₁ := (b.sum_err w₁.lo dl).1
  rw [← hz] at r₁
  set wl := b.rnd z
  have r₂ := b.rnd_err (wl / w.hi)
  set y := b.rnd (wl / w.hi)
  have wq : |wl / w.hi - q| ≤ U * |q| := by
    have : wl / w.hi - q = (wl - z) / w.hi := by rw [hq]; ring
    rw [this, abs_div, abs_of_pos H₀, div_le_iff₀ H₀]
    refine r₁.trans (le_of_eq ?_)
    rw [hq, abs_div, abs_of_pos H₀]; field_simp
  have Uq : U * |q| ≤ 1e-9 * |q| := by gcongr; rw [hU]; norm_num
  have yq : |y - q| ≤ 2.00001 * (U * |q|) + η := by
    have a : |wl / w.hi| ≤ 1.000001 * |q| := by
      calc |wl / w.hi| = |q + (wl / w.hi - q)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith
    have a' : U * |wl / w.hi| ≤ U * (1.000001 * |q|) := by gcongr
    calc |y - q| = |(y - wl / w.hi) + (wl / w.hi - q)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have r₃ := (b.sum_err v₁.lo (b.rnd_double _ : IsDouble y)).1
  set p := b.rnd (v.lo + y)
  have r₄ := (b.sum_err v₁.hi (b.rnd_double _ : IsDouble p)).1
  have vh := v₁.hi_le
  have vl := v₁.small
  have vv : |v.val| ≤ log w.hi + |v.val - log w.hi| := by
    calc |v.val| = |log w.hi + (v.val - log w.hi)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg L₀])
  have UqA : U * |q| ≤ U * (1.00001 * A) := by gcongr
  have RAU : R * A ≤ 1e-9 * A := by gcongr; rw [hU] at R₁; linarith
  have UAs : U * A ≤ 1e-9 * A := by gcongr; rw [hU]; norm_num
  have vh' : |v.hi| ≤ 2.001 * A + 100 * η := by rw [hU] at vh; linarith
  have vl' : |v.lo| ≤ U * (2.001 * A + 100 * η) := vl.trans (by gcongr)
  have Uη : U * η ≤ 1e-9 * η := by gcongr; rw [hU]; norm_num
  have ya : |y| ≤ |q| + |y - q| := by
    calc |y| = |q + (y - q)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have r₃' : |p - (v.lo + y)| ≤ 1.0001 * (U * A) + η := by
    refine r₃.trans ?_
    have a := abs_add_le v.lo y
    have t : |v.lo + y| ≤ 1.00002 * A + 2 * η := by linarith
    calc U * |v.lo + y| ≤ U * (1.00002 * A + 2 * η) := by gcongr
      _ ≤ _ := by linarith
  -- everything but the last rounding
  have parts : |v.hi + p - A| ≤ 2.0602 * (R * A) + 4.002 * (U * A) + 70 * η := by
    have e : v.hi + p - A = (p - (v.lo + y)) + (v.val - log w.hi) + (y - q) - (log (1 + q) - q) := by
      rw [As]; unfold DD.val; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    have q3 : 0.50001 * q ^ 2 ≤ 1.0001 * (U * |q|) := by linarith
    linarith
  have last : |v.hi + p| ≤ 1.0001 * A + 70 * η := by
    calc |v.hi + p| = |A + (v.hi + p - A)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg A₀]; linarith
  have last' : U * |v.hi + p| ≤ U * (1.0001 * A + 70 * η) := by gcongr
  refine ⟨?_, A₀, u₀⟩
  calc |b.rnd (v.hi + p) - A| = |(b.rnd (v.hi + p) - (v.hi + p)) + (v.hi + p - A)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-! ## The plain forms -/

theorem low_one {y : ℝ} (h : 1 ≤ y) : 1 / 2 ^ 250 ≤ y := le_trans (by norm_num) h
theorem isDouble_one : IsDouble (1 : ℝ) := by simpa using isDouble_int (n := 1) (by norm_num)
theorem rnd_ge_one (b : Build) {x : ℝ} (h : 1 ≤ x) : 1 ≤ b.rnd x := by
  calc (1 : ℝ) = b.rnd 1 := (b.rnd_eq isDouble_one).symm
    _ ≤ _ := b.rnd_mono h

theorem logRel_bounds {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) : 0 ≤ ((logRel N : ℚ) : ℝ) ∧ ((logRel N : ℚ) : ℝ) ≤ 1 / 5000 := by
  obtain ⟨a, -, c⟩ := logRel_facts h₁ h₂
  have d := (atanhFit_facts h₁ h₂).2.1
  have z : (0 : ℚ) ≤ u + 2 * u / (1 - zLog) + 2 * u + 3 / 2 ^ 86 := by decide +kernel
  have : 0 ≤ logRel N := by unfold logRel; linarith
  constructor
  · exact_mod_cast this
  · have : ((logRel N : ℚ) : ℝ) ≤ ((1 / 5000 : ℚ) : ℝ) := by exact_mod_cast c
    push_cast at this; exact this

theorem logValue_double (b : Build) (N : ℕ) (x : ℝ) : IsDouble (b.logValue N x) := b.rnd_double _

/-- A logarithm that is at least 0, but for the least doubles. -/
theorem logValue_nonneg (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {x : ℝ} (hx : IsDouble x) (x₁ : 1 ≤ x) :
    |b.logValue N x| ≤ b.logValue N x + 11 * η := by
  have e := logValue_err b h₁ h₂ hx (by linarith)
  obtain ⟨L₀, L₁⟩ := logRel_bounds h₁ h₂
  have l := log_nonneg x₁
  have hη := η_pos
  set v := b.logValue N x
  have : 1.17 * ((logRel N : ℚ) : ℝ) * |v| ≤ 1.17 * (1 / 5000) * |v| := by gcongr
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]; linarith
  · have := (abs_le.1 e).1
    rw [abs_of_nonpos h] at *; linarith

/-- A sum of two logarithms that are at least 0. -/
theorem logSum_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {x y : ℝ} (hx : IsDouble x) (hy : IsDouble y) (x₁ : 1 ≤ x) (y₁ : 1 ≤ y) :
    |b.rnd (b.logValue N x + b.logValue N y) - (log x + log y)|
      ≤ (1.1701 * ((logRel N : ℚ) : ℝ) + U) * |b.rnd (b.logValue N x + b.logValue N y)| + 40 * η := by
  have e₁ := logValue_err b h₁ h₂ hx (by linarith)
  have e₂ := logValue_err b h₁ h₂ hy (by linarith)
  have n₁ := logValue_nonneg b h₁ h₂ hx x₁
  have n₂ := logValue_nonneg b h₁ h₂ hy y₁
  obtain ⟨L₀, L₁⟩ := logRel_bounds h₁ h₂
  have hη := η_pos
  have r := (b.sum_err (logValue_double b N x) (logValue_double b N y)).2
  set p := b.logValue N x
  set q := b.logValue N y
  set L := ((logRel N : ℚ) : ℝ)
  set v := b.rnd (p + q)
  have v₀ := abs_nonneg v
  have s : |p| + |q| ≤ 1.00001 * |v| + 22 * η := by
    have a₁ := (abs_le.1 r).2
    have a₂ := le_abs_self v
    rw [U_val] at a₁; linarith
  have t : L * (|p| + |q|) ≤ L * (1.00001 * |v| + 22 * η) := by gcongr
  have Lη : L * η ≤ 1 / 5000 * η := by gcongr
  have Lv : 0 ≤ L * |v| := by positivity
  have e : v - (log x + log y) = -(p + q - v) + (p - log x) + (q - log y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg]; linarith

/-- **asinh's plain form.** -/
theorem asinhPlain_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {a : ℝ} (ha : IsDouble a) (a₀ : 0 ≤ a) (a₁ : a ≤ 2 ^ 100) :
    |b.asinhPlain N a - arsinh a|
      ≤ (1.1701 * ((logRel N : ℚ) : ℝ) + U) * |b.asinhPlain N a| + 2.51 * U + 40 * η := by
  obtain ⟨L₀, L₁⟩ := logRel_bounds h₁ h₂
  have hη := η_pos
  have U₀ := U_pos
  have s₁ : 1 ≤ a * a + 1 := by linarith [mul_self_nonneg a]
  unfold Machine.asinhPlain
  split_ifs with h
  · have c := (Rel.refl (by linarith : 0 < a * a + 1)).rnd b (by norm_num) (low_900 (low_one s₁))
    have d := c.root b (by norm_num) (low_1800 (low_one s₁))
    have r₁ : 1 ≤ √(a * a + 1) := one_le_sqrt.2 s₁
    have e := (d.add_left a₀).rnd b (by norm_num) (low_900 (low_one (by linarith)))
    have l := (e.log (by norm_num)).trans (by gcongr; norm_num : _ ≤ 2.507 * U)
    set w := b.rnd (a + b.root (b.rnd (a * a + 1)))
    have k := logValue_err b h₁ h₂ (b.rnd_double _ : IsDouble w) (e.pos' (by norm_num))
    have t : arsinh a = log (a + √(a * a + 1)) := by unfold arsinh; congr 3; ring
    rw [t]
    set v := b.logValue N w
    have : 0 ≤ ((logRel N : ℚ) : ℝ) * |v| := by positivity
    have : 0 ≤ U * |v| := by positivity
    calc |v - log (a + √(a * a + 1))| = |(v - log w) + (log w - log (a + √(a * a + 1)))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · push Not at h
    have aa₁ : 1 ≤ a * a := by nlinarith
    have aa₂ : a * a ≤ 2 ^ 200 := by
      calc a * a ≤ 2 ^ 100 * 2 ^ 100 := by gcongr
        _ = _ := by norm_num
    have aa₀ : 0 < a * a := by linarith
    have c := (Rel.refl aa₀).rnd b (by norm_num) (low_900 (low_one aa₁))
    have inv : 1 / 2 ^ 250 ≤ 1 / (a * a) := by gcongr; exact aa₂.trans (by norm_num)
    have i₁ : 1 / (a * a) ≤ 1 := by rw [div_le_one aa₀]; exact aa₁
    have i₀ : 0 < 1 / (a * a) := by positivity
    have d := ((Rel.refl one_pos).div c (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 inv)
    have e := (d.one_add (c := 1 / 2) (by linarith)).rnd b (by norm_num) (low_900 (low_one (by linarith)))
    set q := 1 / (a * a)
    have f := e.root b (by norm_num) (low_1800 (low_one (by linarith)))
    have R₁ : 1 ≤ √(1 + q) := one_le_sqrt.2 (by linarith)
    have R₂ : √(1 + q) ≤ 1.4143 := sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
    have g := (f.one_add (c := 0.586) (by linarith)).rnd b (by norm_num) (low_900 (low_one (by linarith)))
    have l := (g.log (by norm_num)).trans (by gcongr; norm_num : _ ≤ 2.2 * U)
    set w := b.rnd (1 + b.root (b.rnd (1 + b.rnd (1 / b.rnd (a * a)))))
    have w₁ : 1 ≤ w := rnd_ge_one b (by
      have : 0 ≤ b.root (b.rnd (1 + b.rnd (1 / b.rnd (a * a)))) := by rw [b.root_eq]; exact b.rnd_nonneg (sqrt_nonneg _)
      linarith)
    have k := logSum_err b h₁ h₂ ha (b.rnd_double _ : IsDouble w) h.le w₁
    have t : arsinh a = log a + log (1 + √(1 + q)) := by
      rw [← log_mul (by linarith) (by linarith)]
      unfold arsinh
      congr 1
      have : 1 + a ^ 2 = a ^ 2 * (1 + q) := by change _ = a ^ 2 * (1 + 1 / (a * a)); field_simp; ring
      rw [this, sqrt_mul (by positivity), sqrt_sq a₀]; ring
    rw [t]
    set v := b.rnd (b.logValue N a + b.logValue N w)
    calc |v - (log a + log (1 + √(1 + q)))| = |(v - (log a + log w)) + (log w - log (1 + √(1 + q)))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **acosh's plain form**, past 1: its root is the larger part of its error next to 1. -/
theorem acoshPlain_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {x : ℝ} (hx : IsDouble x) (x₀ : 1 < x) (x₁ : x ≤ 2 ^ 100) :
    1.7e-8 ≤ b.acoshRoot x ∧ b.acoshRoot x ≤ 1.0001 ∧ |b.acoshPlain N x - arcosh x|
      ≤ (1.1701 * ((logRel N : ℚ) : ℝ) + U) * |b.acoshPlain N x| + 1.51 * U + 2.02 * U / b.acoshRoot x + 50 * η := by
  have hU := U_val
  have U₀ := U_pos
  have hη := η_pos
  have ηs := small_facts
  have X₁ := hx.past_one x₀
  have one := isDouble_one
  have z : (2 : ℝ) ^ (-52 : ℤ) = 2 * U := by rw [hU]; norm_num
  have z' : (2 : ℝ) ^ (-53 : ℤ) = U := rfl
  have d4 : IsDouble (1 + 4 * U) := ⟨2 ^ 52 + 2, -52, by norm_num, by norm_num, by rw [z, hU]; norm_num⟩
  have d3 : IsDouble (1 - 3 * U) := ⟨2 ^ 53 - 3, -53, by norm_num, by norm_num, by rw [z', hU]; norm_num⟩
  have xx₁ : 1 + 4 * U ≤ x * x := by
    calc 1 + 4 * U ≤ (1 + 2 * U) * (1 + 2 * U) := by nlinarith
      _ ≤ _ := by gcongr
  have xx₂ : x * x ≤ 2 ^ 200 := by
    calc x * x ≤ 2 ^ 100 * 2 ^ 100 := by gcongr
      _ = _ := by norm_num
  have xx₀ : 0 < x * x := by positivity
  unfold Machine.acoshPlain Machine.acoshRoot
  have P := (Rel.refl xx₀).rnd b (by norm_num) (low_900 (low_one (by linarith)))
  have p₁ : 1 + 4 * U ≤ b.rnd (x * x) := by
    calc _ = b.rnd (1 + 4 * U) := (b.rnd_eq d4).symm
      _ ≤ _ := b.rnd_mono xx₁
  set p := b.rnd (x * x)
  have inv : 1 / 2 ^ 250 ≤ 1 / (x * x) := by gcongr; exact xx₂.trans (by norm_num)
  have Q := ((Rel.refl one_pos).div P (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 inv)
  have dq : IsDouble (b.rnd (1 / p)) := b.rnd_double _
  have q₁ : b.rnd (1 / p) ≤ 1 - 3 * U := by
    calc _ ≤ b.rnd (1 - 3 * U) := b.rnd_mono (by
          rw [div_le_iff₀ (by linarith)]
          calc (1 : ℝ) ≤ (1 - 3 * U) * (1 + 4 * U) := by rw [hU]; norm_num
            _ ≤ _ := by gcongr; rw [hU]; norm_num)
      _ = _ := b.rnd_eq d3
  have q₀ := Q.pos' (by norm_num)
  set q' := b.rnd (1 / p)
  set q := 1 / (x * x) with hq
  have qp : 0 < q := Q.pos
  have q₂ : q < 1 := by rw [hq, div_lt_one xx₀]; linarith
  have qe : |q' - q| ≤ 2.005 * U * q := Q.err.trans (by gcongr; norm_num)
  have Uq : U * q ≤ U * 1 := by gcongr
  -- the difference from 1, exact from ½ on
  have diff : |b.rnd (1 - q') - (1 - q)| ≤ 2.005 * U ∧ 3 * U ≤ b.rnd (1 - q') ∧ b.rnd (1 - q') ≤ 1 := by
    have up : b.rnd (1 - q') ≤ 1 := by
      calc _ ≤ b.rnd 1 := b.rnd_mono (by linarith)
        _ = 1 := b.rnd_eq one
    rcases le_total (1 / 2) q' with h | h
    · have ex : b.rnd (1 - q') = 1 - q' := b.rnd_eq (one.sub_of_le dq (by
        rw [abs_of_pos (by linarith), abs_one]; linarith) (by rw [abs_of_pos (by linarith), abs_of_pos q₀]; linarith))
      rw [ex]
      refine ⟨?_, by linarith, by linarith⟩
      rw [show 1 - q' - (1 - q) = -(q' - q) by ring, abs_neg]; linarith
    · have r := (b.sum_err one dq.neg).1
      rw [← sub_eq_add_neg, abs_of_pos (by linarith : 0 < 1 - q')] at r
      have q₃ : q ≤ 0.5001 := by have := (abs_le.1 qe).1; rw [hU] at this; linarith
      have Uq₃ : U * q ≤ U * 0.5001 := by gcongr
      have Uq' : 0 ≤ U * q' := by positivity
      refine ⟨?_, ?_, up⟩
      · calc _ = |(b.rnd (1 - q') - (1 - q')) + -(q' - q)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; linarith
      · have := (abs_le.1 r).1; rw [hU] at this ⊢; linarith
  obtain ⟨d₁, d₂, d₃⟩ := diff
  set d := b.rnd (1 - q')
  have d₀ : 0 < d := by linarith
  -- the root
  have T₀ : 1.8e-8 ≤ √d := le_sqrt_of_sq_le (le_trans (by rw [hU]; norm_num) d₂)
  have T₁ : √d ≤ 1 := sqrt_le_one.2 d₃
  have re := root_err b d
  have sd : IsDouble (b.root d) := by rw [b.root_eq]; exact b.rnd_double _
  set T := √d
  set s := b.root d
  have TT : T * T = d := mul_self_sqrt d₀.le
  have S₀ := sqrt_nonneg (1 - q)
  have S₁ : √(1 - q) ≤ 1 := sqrt_le_one.2 (by linarith)
  have SS : √(1 - q) * √(1 - q) = 1 - q := mul_self_sqrt (by linarith)
  set σ := √(1 - q)
  have Tp : 0 < T := by linarith
  have UT : U * T ≤ U * 1 := by gcongr
  have s₁ : |s - T| ≤ 1e-9 * T := by
    refine re.trans ?_
    norm_num at ηs; rw [hU]; linarith
  obtain ⟨s₂, s₃⟩ := abs_le.1 s₁
  have sp : 0 < s := by linarith
  -- how far the root is off, by what 1/x² is
  have far : |T - σ| ≤ 2.0051 * U / T := by
    rw [le_div_iff₀ Tp]
    calc |T - σ| * T ≤ |T - σ| * (T + σ) := by gcongr; linarith
      _ = |d - (1 - q)| := by rw [← abs_of_pos (by linarith : 0 < T + σ), ← abs_mul]; congr 1; linarith
      _ ≤ _ := d₁.trans (by gcongr; norm_num)
  have back : 2.0051 * U / T ≤ 2.0052 * U / s := by
    rw [div_le_div_iff₀ Tp sp]
    calc 2.0051 * U * s ≤ 2.0051 * U * (1.000000001 * T) := by gcongr; linarith
      _ ≤ _ := by have : 0 ≤ U * T := by positivity
                  linarith
  have tiny : 2.0051 * U / T ≤ 1.3e-8 := by
    rw [div_le_iff₀ Tp]; rw [hU]; linarith
  have dg := (b.sum_err one sd).1
  have g₁ : 1 ≤ b.rnd (1 + s) := rnd_ge_one b (by linarith)
  set g := b.rnd (1 + s)
  rw [abs_of_pos (by linarith : 0 < 1 + s)] at dg
  set D := 2.0051 * U / T with hD
  obtain ⟨f₁, f₂⟩ := abs_le.1 far
  have move : |log g - log (1 + σ)| ≤ 1.51 * U + 1.0011 * D + 2 * η := by
    have σ₀ : 0 < 1 + σ := by linarith
    set δ := (g - (1 + σ)) / (1 + σ) with hδ
    have e : log g - log (1 + σ) = log (1 + δ) := by
      rw [← log_div (by linarith) σ₀.ne']; congr 1; rw [hδ]; field_simp; ring
    have D₀ : 0 ≤ D := by positivity
    have h : |g - (1 + σ)| ≤ (1.500001 * U + D + η) * (1 + σ) := by
      have a : |g - (1 + σ)| ≤ U * (1 + s) + (U * T + η) + D := by
        calc _ = |(g - (1 + s)) + (s - T) + (T - σ)| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ _ := by linarith
      have b₁ : U * s ≤ U * (σ + 2e-8) := by gcongr; linarith
      have b₂ : U * T ≤ U * (σ + 2e-8) := by gcongr; linarith
      have b₃ : U * σ ≤ U * 1 := by gcongr
      have b₄ : 0 ≤ (D + η) * σ := by positivity
      linarith
    have δ₁ : |δ| ≤ 1.500001 * U + D + η := by rw [hδ, abs_div, abs_of_pos σ₀, div_le_iff₀ σ₀]; exact h
    have small : |δ| ≤ 1 / 1000 := δ₁.trans (by norm_num at ηs; rw [hU]; linarith)
    rw [e]
    refine (abs_log_le small).trans ?_
    linarith
  have k := logSum_err b h₁ h₂ hx (b.rnd_double _ : IsDouble g) x₀.le g₁
  have t : arcosh x = log x + log (1 + σ) := by
    rw [← log_mul (by linarith) (by linarith)]
    unfold arcosh
    congr 1
    have : x ^ 2 - 1 = x ^ 2 * (1 - q) := by rw [hq]; field_simp
    rw [this, sqrt_mul (by positivity), sqrt_sq (by linarith)]; ring
  refine ⟨by linarith, by linarith, ?_⟩
  rw [t]
  set v := b.rnd (b.logValue N x + b.logValue N g)
  have fin : 1.0011 * D ≤ 2.02 * U / s := by
    have : 2.02 * U / s = 2.0052 * U / s + 0.0148 * U / s := by ring
    have h : 0 ≤ 0.0148 * U / s := by positivity
    have : 0.0011 * D ≤ 0.0148 * U / s := by
      have : 0.0011 * (2.0052 * U / s) = 0.00220572 * U / s := by ring
      have : 0.00220572 * U / s ≤ 0.0148 * U / s := by gcongr; norm_num
      linarith
    linarith
  calc |v - (log x + log (1 + σ))| = |(v - (log x + log g)) + (log g - log (1 + σ))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **atanh** below 1. -/
theorem atanhValue_err (b : Build) {N : ℕ} (h₁ : 2 ≤ N) (h₂ : N ≤ 9) {a : ℝ} (ha : IsDouble a) (a₀ : 0 ≤ a) (a₁ : a < 1) :
    |b.atanhValue N a - artanh a| ≤ 1.1701 * ((logRel N : ℚ) : ℝ) * |b.atanhValue N a| + 1.51 * U + 20 * η := by
  obtain ⟨L₀, L₁⟩ := logRel_bounds h₁ h₂
  have hη := η_pos
  have U₀ := U_pos
  have one := isDouble_one
  have n := (Rel.refl (by linarith : 0 < 1 + a)).rnd b (by norm_num) (low_900 (low_one (by linarith)))
  have d : Rel (b.rnd (1 - a)) (1 - a) (0 + 1.001) := by
    rcases le_total (1 / 2) a with h | h
    · have ex : b.rnd (1 - a) = 1 - a := b.rnd_eq (one.sub_of_le ha (by
        rw [abs_of_pos (by linarith), abs_one]; linarith) (by rw [abs_of_pos (by linarith), abs_of_nonneg a₀]; linarith))
      rw [ex]; exact (Rel.refl (by linarith)).mono (by norm_num)
    · exact (Rel.refl (by linarith : 0 < 1 - a)).rnd b (by norm_num) (low_900 (le_trans (by norm_num) (by linarith : 1 / 2 ≤ 1 - a)))
  have big : 1 ≤ (1 + a) / (1 - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  have q := (n.div d (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 (low_one big))
  have l := (q.log (by norm_num)).trans (by gcongr; norm_num : _ ≤ 3.01 * U)
  unfold Machine.atanhValue
  set w := b.rnd (b.rnd (1 + a) / b.rnd (1 - a))
  have k := logValue_err b h₁ h₂ (b.rnd_double _ : IsDouble w) (q.pos' (by norm_num))
  have dv : IsDouble (b.logValue N w) := b.rnd_double _
  set v := b.logValue N w
  have half : |b.rnd (1 / 2 * v) - 1 / 2 * v| ≤ η := by
    have := b.rnd_mul_zpow dv (-1)
    have e : v * (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 * v := by norm_num; ring
    rwa [e] at this
  rw [artanh_eq_half_log ⟨by linarith, a₁.le⟩]
  set L := ((logRel N : ℚ) : ℝ)
  set m := b.rnd (1 / 2 * v)
  have vm : 1 / 2 * |v| ≤ |m| + η := by
    have e : |1 / 2 * v| = 1 / 2 * |v| := by rw [abs_mul]; norm_num
    rw [← e]
    calc |1 / 2 * v| = |m - (m - 1 / 2 * v)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have Lv : L * (1 / 2 * |v|) ≤ L * (|m| + η) := by gcongr
  have Lη : L * η ≤ 1 / 5000 * η := by gcongr
  have Lm : 0 ≤ L * |m| := by positivity
  have e : m - 1 / 2 * log ((1 + a) / (1 - a)) = (m - 1 / 2 * v) + 1 / 2 * (v - log w) + 1 / 2 * (log w - log ((1 + a) / (1 - a))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-! ## The sharp forms -/

/-- sinh A ≤ A·e^A, as a share of the argument E = e^A of the logarithm. -/
theorem root_share {E : ℝ} (hE : 1 ≤ E) : (E - E⁻¹) / 2 / E ≤ log E ∧ (E - 1) ^ 2 / (2 * E) / E ≤ log E / 4 := by
  have E₀ : 0 < E := by linarith
  constructor
  · have h := one_sub_inv_le_log_of_pos (by positivity : 0 < E ^ 2)
    rw [log_pow] at h
    have : (E - E⁻¹) / 2 / E = (1 - (E ^ 2)⁻¹) / 2 := by field_simp
    push_cast at h
    rw [this]; linarith
  · have h := le_log_one_add_of_nonneg (by linarith : 0 ≤ E - 1)
    rw [show 1 + (E - 1) = E by ring, show E - 1 + 2 = E + 1 by ring] at h
    have : (E - 1) ^ 2 / (2 * E) / E ≤ 2 * (E - 1) / (E + 1) / 4 := by
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ E - 1) E₀.le]
    linarith

/-- The last step of both sharp forms: `u` is within `j·U` of `E - 1` as a share `k` of the result. -/
theorem sharp_end {E A r u S k c : ℝ} (hE : 1 ≤ E) (hA : A = log E) (hk : 0 ≤ k) (k₁ : k ≤ 20) (hc : 0 ≤ c)
    (near : |u - (E - 1)| ≤ S * E) (s₁ : S ≤ k * U * A) (s₂ : S ≤ 20 * U)
    (hr : |r - log (1 + u)| ≤ c * log (1 + u) + 100 * η) : |r - A| ≤ (1.0001 * c + 1.0012 * k * U) * A + 100 * η := by
  have hU := U_val
  have U₀ := U_pos
  have E₀ : 0 < E := by linarith
  have A₀ : 0 ≤ A := by rw [hA]; exact log_nonneg hE
  set δ := (u - (E - 1)) / E with hδ
  have δ₁ : |δ| ≤ S := by rw [hδ, abs_div, abs_of_pos E₀, div_le_iff₀ E₀]; exact near
  have U20 : 20 * U ≤ 1e-9 := by rw [hU]; norm_num
  have kU : k * U ≤ 1e-9 := (by gcongr : k * U ≤ 20 * U).trans U20
  have e : log (1 + u) - A = log (1 + δ) := by
    have d := abs_le.1 (δ₁.trans (s₂.trans U20))
    have : 1 + u = E * (1 + δ) := by rw [hδ]; field_simp; ring
    rw [this, hA, log_mul E₀.ne' (by linarith)]; ring
  have m : |log (1 + u) - A| ≤ 1.0011 * (k * U * A) := by
    rw [e]; refine (abs_log_le (δ₁.trans (s₂.trans (U20.trans (by norm_num))))).trans ?_
    linarith
  have up : log (1 + u) ≤ 1.00001 * A := by
    have := (abs_le.1 m).2
    have : k * U * A ≤ 1e-9 * A := by gcongr
    linarith
  have cA : c * log (1 + u) ≤ c * (1.00001 * A) := by gcongr
  have cA₀ : 0 ≤ c * A := by positivity
  have kA₀ : 0 ≤ k * U * A := by positivity
  calc |r - A| = |(r - log (1 + u)) + (log (1 + u) - A)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **asinh's sharp form.** -/
theorem asinhSharp_err (b : Build) {a : ℝ} (ha : IsDouble a) (a₀ : a = 0 ∨ 1 / 2 ^ 100 ≤ a) (a₁ : a ≤ 2 ^ 100) :
    |b.asinhSharp a - arsinh a| ≤ (2.11 * ((hlRel : ℚ) : ℝ) + 6.2 * U) * arsinh a + 100 * η := by
  have hU := U_val
  have U₀ := U_pos
  obtain ⟨R₀, R₁⟩ := hlRel_bounds
  unfold Machine.asinhSharp
  dsimp only
  rcases a₀ with rfl | a₀
  · have z : b.rnd (b.rnd (0 * 0) / b.rnd (1 + b.root (b.rnd (0 * 0 + 1)))) = 0 := by simp [b.rnd_eq isDouble_zero]
    rw [z]
    have t : b.twoSum 0 0 = ⟨0, 0⟩ := by simp [Machine.twoSum, b.rnd_eq isDouble_zero]
    rw [t]
    obtain ⟨e, -, -⟩ := log1p_err b (uh := 0) (ul := 0) ⟨isDouble_zero, isDouble_zero, by simp⟩ le_rfl (by positivity)
    simpa using e
  have a₂ : 0 < a := lt_of_lt_of_le (by positivity) a₀
  have aa₀ : 0 < a * a := by positivity
  have aa₁ : 1 / 2 ^ 250 ≤ a * a := by
    calc (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 100) := by norm_num
      _ ≤ _ := by gcongr
  have s₁ : 1 ≤ a * a + 1 := by linarith
  set T := √(a * a + 1) with hT
  have TT : T * T = a * a + 1 := mul_self_sqrt (by linarith)
  have T₁ : 1 ≤ T := one_le_sqrt.2 s₁
  have Ta : a ≤ T := le_sqrt_of_sq_le (by linarith [sq a])
  have num := (Rel.refl aa₀).rnd b (by norm_num) (low_900 aa₁)
  have c := (Rel.refl (by linarith : 0 < a * a + 1)).rnd b (by norm_num) (low_900 (low_one s₁))
  have d := ((c.root b (by norm_num) (low_1800 (low_one s₁))).add_left zero_le_one).rnd b (by norm_num) (low_900 (low_one (by linarith)))
  rw [← hT] at d
  -- t = √(1 + a²) − 1
  have te : a * a / (1 + T) = T - 1 := by rw [div_eq_iff (by linarith)]; linarith
  have t₁ : 1 / 2 ^ 250 ≤ a * a / (1 + T) := by
    rw [le_div_iff₀ (by linarith)]
    have h₁ : T ≤ 1 + a := by rw [hT]; exact sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h₂ : 1 / 2 ^ 100 * (1 / 2 ^ 100) ≤ a * a := by gcongr
    have h₃ : 1 / 2 ^ 250 * a ≤ 1 / 4 * a * a := by gcongr; norm_num at a₀ ⊢; linarith
    norm_num at h₂ h₃ ⊢; linarith
  have q := (num.div d (by norm_num) (by norm_num)).rnd b (by norm_num) (low_900 t₁)
  rw [te] at q
  have dt : IsDouble (b.rnd (b.rnd (a * a) / b.rnd (1 + b.root (b.rnd (a * a + 1))))) := b.rnd_double _
  set t := b.rnd (b.rnd (a * a) / b.rnd (1 + b.root (b.rnd (a * a + 1))))
  have t₀ := q.pos' (by norm_num)
  obtain ⟨q₁, q₂⟩ := q.bounds (by norm_num)
  have qe := q.err.trans (by have := q.pos; gcongr; norm_num : _ ≤ 4.51 * U * (T - 1))
  obtain ⟨o₁, o₂, o₃⟩ := b.twoSum_spec ha dt
  set w := b.twoSum a t
  have wv : w.hi + w.lo = a + t := o₂
  have h₀ : 0 ≤ w.hi := by rw [o₃]; exact b.rnd_nonneg (by linarith)
  have hs : w.hi ≤ 2 ^ 200 := by
    have r := (abs_le.1 (b.sum_err ha dt).1).2
    rw [← o₃, abs_of_pos (by linarith : 0 < a + t), hU] at r
    have : T ≤ 1 + a := by rw [hT]; exact sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    norm_num at a₁ ⊢; linarith
  obtain ⟨e, -, -⟩ := log1p_err b (uh := w.hi) (ul := w.lo) o₁ h₀ hs
  rw [wv] at e
  set E := a + T with hE
  have E₁ : 1 ≤ E := by linarith
  have A : arsinh a = log E := by rw [hE, hT]; unfold arsinh; congr 3; ring
  have share := (root_share E₁).2
  have id₁ : (E - 1) ^ 2 / (2 * E) = T - 1 := by
    rw [div_eq_iff (by linarith), hE]; nlinarith
  rw [id₁] at share
  have E₀ : 0 < E := by linarith
  have s := sharp_end (S := 4.51 * U * ((T - 1) / E)) (k := 1.1275) (c := 2.1 * ((hlRel : ℚ) : ℝ) + 5.02 * U) E₁ A (by norm_num) (by norm_num)
    (by positivity) (u := a + t) (by
      have e₁ : a + t - (E - 1) = t - (T - 1) := by rw [hE]; ring
      have e₂ : 4.51 * U * ((T - 1) / E) * E = 4.51 * U * (T - 1) := by field_simp
      rw [e₁, e₂]; exact qe)
    (by rw [A]
        calc 4.51 * U * ((T - 1) / E) ≤ 4.51 * U * (log E / 4) := by gcongr
          _ = _ := by ring)
    (by have : (T - 1) / E ≤ 1 := by rw [div_le_one E₀, hE]; linarith
        calc 4.51 * U * ((T - 1) / E) ≤ 4.51 * U * 1 := by gcongr
          _ ≤ _ := by linarith) e
  refine s.trans ?_
  have A₀ : 0 ≤ arsinh a := by rw [A]; exact log_nonneg E₁
  have := mul_le_mul_of_nonneg_right (by linarith : 1.0001 * (2.1 * ((hlRel : ℚ) : ℝ) + 5.02 * U) + 1.0012 * 1.1275 * U
    ≤ 2.11 * ((hlRel : ℚ) : ℝ) + 6.2 * U) A₀
  linarith

set_option maxHeartbeats 1000000 in
/-- **acosh's sharp form**, from 1 on. -/
theorem acoshSharp_err (b : Build) {x : ℝ} (hx : IsDouble x) (x₀ : 1 ≤ x) (x₁ : x ≤ 2 ^ 100) :
    |b.acoshSharp x - arcosh x| ≤ (2.11 * ((hlRel : ℚ) : ℝ) + 6.6 * U) * arcosh x + 100 * η := by
  have hU := U_val
  have U₀ := U_pos
  have one := isDouble_one
  obtain ⟨R₀, R₁⟩ := hlRel_bounds
  unfold Machine.acoshSharp
  dsimp only
  rcases eq_or_lt_of_le x₀ with rfl | x₂
  · have z : b.rnd ((1 : ℝ) - 1) = 0 := by rw [sub_self, b.rnd_eq isDouble_zero]
    have z' : b.root (b.rnd (0 * 0 + b.rnd (0 + 0))) = 0 := by simp [b.rnd_eq isDouble_zero, b.root_eq]
    rw [z, z']
    have t : b.twoSum 0 0 = ⟨0, 0⟩ := by simp [Machine.twoSum, b.rnd_eq isDouble_zero]
    rw [t]
    obtain ⟨e, -, -⟩ := log1p_err b (uh := 0) (ul := 0) ⟨isDouble_zero, isDouble_zero, by simp⟩ le_rfl (by positivity)
    simpa using e
  have X₁ := hx.past_one x₂
  set S := √(x ^ 2 - 1) with hS
  have rr : 0 < x ^ 2 - 1 := by nlinarith
  have SS : S * S = x ^ 2 - 1 := mul_self_sqrt rr.le
  have S₀ : 0 < S := sqrt_pos.2 rr
  have Sx : S ≤ x := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have xS : x - 1 ≤ S := le_sqrt_of_sq_le (by nlinarith)
  have x100 : x ^ 2 ≤ 2 ^ 200 := by
    calc x ^ 2 ≤ (2 ^ 100) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul]
  have dy : IsDouble (b.rnd (x - 1)) := b.rnd_double _
  have ds : ∀ z, IsDouble (b.root z) := fun z => by rw [b.root_eq]; exact b.rnd_double _
  -- the argument 1 + u = x + √(x² − 1), as the steps give it
  have key : ∃ j k : ℝ, 0 ≤ j ∧ 0 ≤ k ∧ k ≤ 4 ∧ |b.rnd (x - 1) - (x - 1)| ≤ j * U * (x - 1) ∧ 0 ≤ b.rnd (x - 1)
      ∧ Rel (b.root (b.rnd (b.rnd (x - 1) * b.rnd (x - 1) + b.rnd (b.rnd (x - 1) + b.rnd (x - 1))))) S k
      ∧ (j * (x - 1) + k * S) / (x + S) ≤ 1.54 * log (x + S) ∧ j ≤ 4 := by
    have E₁ : 1 ≤ x + S := by linarith
    have E₀ : 0 < x + S := by linarith
    have twice : b.rnd (b.rnd (x - 1) + b.rnd (x - 1)) = b.rnd (x - 1) + b.rnd (x - 1) := by
      refine b.rnd_eq ?_
      have := dy.mul_zpow (k := 1) (by norm_num)
      rw [zpow_one] at this; convert this using 1; ring
    rw [twice]
    have sum : (x - 1) * (x - 1) + ((x - 1) + (x - 1)) = x ^ 2 - 1 := by ring
    have big : 1 / 2 ^ 250 ≤ x ^ 2 - 1 := by
      have : 4 * U ≤ x ^ 2 - 1 := by nlinarith
      refine le_trans ?_ this
      rw [hU]; norm_num
    rcases le_total x 2 with h | h
    · -- x − 1 is exact
      have ex : b.rnd (x - 1) = x - 1 := b.rnd_eq (hx.sub_of_le one (by
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith), abs_one]; linarith))
      rw [ex, sum]
      have c := ((Rel.refl rr).rnd b (by norm_num) (low_900 big)).root b (by norm_num) (low_1800 big)
      rw [← hS] at c
      refine ⟨0, 1.503, le_rfl, by norm_num, by norm_num, by simp, by linarith, c.mono (by norm_num), ?_, by norm_num⟩
      have share := (root_share E₁).1
      have i : ((x + S) - (x + S)⁻¹) / 2 = S := by
        have : (x + S)⁻¹ = x - S := inv_eq_of_mul_eq_one_right (by linarith)
        rw [this]; ring
      rw [i] at share
      have l₀ := log_nonneg E₁
      rw [zero_mul, zero_add, mul_div_assoc]
      linarith
    · have y₁ : 1 / 2 ^ 250 ≤ x - 1 := le_trans (by norm_num) (by linarith : 1 ≤ x - 1)
      have y := (Rel.refl (by linarith : 0 < x - 1)).rnd b (by norm_num) (low_900 y₁)
      have c := (((y.mul y (by norm_num) (by norm_num)).add ((y.add y).mono (by norm_num))).rnd b (by norm_num)
        (low_900 (by rw [sum]; exact big))).root b (by norm_num) (low_1800 (by rw [sum]; exact big))
      rw [sum, ← hS] at c
      refine ⟨1.001, 2.507, by norm_num, by norm_num, by norm_num, y.err.trans (by gcongr; norm_num), (y.pos' (by norm_num)).le,
        c.mono (by norm_num), ?_, by norm_num⟩
      -- the logarithm is past 1.14 there
      have S₂ : 1.73 ≤ S := le_sqrt_of_sq_le (by norm_num; nlinarith)
      have l := le_log_one_add_of_nonneg (by linarith : 0 ≤ x + S - 1)
      rw [show 1 + (x + S - 1) = x + S by ring, show x + S - 1 + 2 = x + S + 1 by ring] at l
      have l' : 1.15 ≤ 2 * (x + S - 1) / (x + S + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      have : (1.001 * (x - 1) + 2.507 * S) / (x + S) ≤ 1.7541 := by rw [div_le_iff₀ E₀]; linarith
      linarith
  obtain ⟨j, k, j₀, k₀, k₁, dj, y₀, c, share, j₁⟩ := key
  set y := b.rnd (x - 1)
  set t := b.root (b.rnd (y * y + b.rnd (y + y)))
  have t₀ := c.pos' (by linarith)
  have tb := (c.bounds (by linarith)).2
  have yb : y ≤ 1.0000001 * (x - 1) := by
    have h₁ := (abs_le.1 dj).2
    have : j * U * (x - 1) ≤ 4 * U * (x - 1) := by gcongr
    have : 4 * U * (x - 1) ≤ 1e-9 * (x - 1) := by gcongr; rw [hU]; norm_num
    linarith
  obtain ⟨o₁, o₂, o₃⟩ := b.twoSum_spec dy (ds _ : IsDouble t)
  set w := b.twoSum y t
  have wv : w.hi + w.lo = y + t := o₂
  have h₀ : 0 ≤ w.hi := by rw [o₃]; exact b.rnd_nonneg (by linarith)
  have hs : w.hi ≤ 2 ^ 200 := by
    have r := (abs_le.1 (b.sum_err dy (ds _ : IsDouble t)).1).2
    rw [← o₃, abs_of_pos (by linarith : 0 < y + t), hU] at r
    norm_num at x₁ ⊢; linarith
  obtain ⟨e, -, -⟩ := log1p_err b (uh := w.hi) (ul := w.lo) o₁ h₀ hs
  rw [wv] at e
  have E₁ : 1 ≤ x + S := by linarith
  have E₀ : 0 < x + S := by linarith
  have s := sharp_end (S := U * ((j * (x - 1) + k * S) / (x + S))) (k := 1.54) (c := 2.1 * ((hlRel : ℚ) : ℝ) + 5.02 * U) E₁
    (rfl : arcosh x = log (x + S)) (by norm_num) (by norm_num) (by positivity) (u := y + t) (by
      have e₁ : y + t - (x + S - 1) = (y - (x - 1)) + (t - S) := by ring
      have e₂ : U * ((j * (x - 1) + k * S) / (x + S)) * (x + S) = j * U * (x - 1) + k * U * S := by field_simp
      rw [e₁, e₂]; exact (abs_add_le _ _).trans (add_le_add dj c.err))
    (by calc U * ((j * (x - 1) + k * S) / (x + S)) ≤ U * (1.54 * log (x + S)) := by gcongr
          _ = _ := by change _ = 1.54 * U * log (x + S); ring)
    (by have : (j * (x - 1) + k * S) / (x + S) ≤ 20 := by
          rw [div_le_iff₀ E₀]
          have : j * (x - 1) ≤ 4 * (x - 1) := by gcongr
          have : k * S ≤ 4 * S := by gcongr
          linarith
        calc U * ((j * (x - 1) + k * S) / (x + S)) ≤ U * 20 := by gcongr
          _ = _ := by ring) e
  refine s.trans ?_
  have A₀ := arcosh_nonneg x₀
  have := mul_le_mul_of_nonneg_right (by linarith : 1.0001 * (2.1 * ((hlRel : ℚ) : ℝ) + 5.02 * U) + 1.0012 * 1.54 * U
    ≤ 2.11 * ((hlRel : ℚ) : ℝ) + 6.6 * U) A₀
  linarith

end Libq
