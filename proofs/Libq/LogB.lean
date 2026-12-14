module

public import Libq.LogCall
public import Libq.ExpLike

/-!
# log2 and log10 store the same result in every build

ln x times the constant 1/ln B, on every tier: `log_k::log2` and `log10` (include/q/math/detail/fp.hpp), `kernels::log2`
and `log10` (dd.hpp) and `logb_core` (cores.hpp), for x from 2^-64 to 2^64. Exact at the powers of B.
-/

@[expose] public section

namespace Libq
open Real

/-! ## ln 10 -/

/-- `ln10_q`. -/
def ln10Q (W : ℕ) : ℤ := nearDiv (6 * atanhInv 3 (W + W.size + 6) + 2 * atanhInv 9 (W + W.size + 6)) (2 ^ (W.size + 6))

theorem ln10Q_err {W : ℕ} (hW : 1 ≤ W) : |(ln10Q W : ℝ) - log 10 * 2 ^ W| ≤ 1 := by
  have h₃ := atanhInv_err (n := 3) le_rfl (W + W.size + 6)
  have h₉ := atanhInv_err (n := 9) (by norm_num) (W + W.size + 6)
  rw [show ((1 : ℝ) + 1 / (3 : ℕ)) / (1 - 1 / (3 : ℕ)) = 2 by norm_num] at h₃
  rw [show ((1 : ℝ) + 1 / (9 : ℕ)) / (1 - 1 / (9 : ℕ)) = 5 / 4 by norm_num] at h₉
  have ten : log 10 = 3 * log 2 + log (5 / 4) := by
    rw [show (3 : ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]; norm_num
  have near := nearDiv_err (6 * atanhInv 3 (W + W.size + 6) + 2 * atanhInv 9 (W + W.size + 6)) (d := 2 ^ (W.size + 6)) (by positivity)
  unfold ln10Q
  set n := nearDiv (6 * atanhInv 3 (W + W.size + 6) + 2 * atanhInv 9 (W + W.size + 6)) (2 ^ (W.size + 6))
  push_cast at near h₃ h₉
  generalize (atanhInv 3 (W + W.size + 6) : ℝ) = a at *
  generalize (atanhInv 9 (W + W.size + 6) : ℝ) = c at *
  set P : ℝ := 2 ^ (W.size + 6) with hP
  have P₀ : 0 < P := by positivity
  have guard : 4 * ((W : ℝ) + W.size + 6 + 5) ≤ P / 2 := by
    have s₁ : W + 1 ≤ 2 ^ W.size := W.lt_size_self
    have s₂ : W.size + 1 ≤ 2 ^ W.size := Nat.lt_two_pow_self
    have : 4 * (W + W.size + 11) ≤ 2 ^ W.size * 32 := by
      omega
    have : (4 * (W + W.size + 11) : ℝ) ≤ 2 ^ W.size * 32 := by exact_mod_cast this
    rw [hP, pow_add]; norm_num; linarith
  have split : (2 : ℝ) ^ (W + W.size + 6) = 2 ^ W * P := by rw [hP, ← pow_add]; congr 1
  rw [split] at h₃ h₉
  have scaled : |(6 * a + 2 * c) / P - log 10 * 2 ^ W| ≤ 1 / 2 := by
    have e : (6 * a + 2 * c) / P - log 10 * 2 ^ W
        = (3 * (2 * a - log 2 * (2 ^ W * P)) + (2 * c - log (5 / 4) * (2 ^ W * P))) / P := by rw [ten]; field_simp; ring
    rw [e, abs_div, abs_of_pos P₀, div_le_iff₀ P₀]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  calc |(n : ℝ) - log 10 * 2 ^ W| = |((n : ℝ) - (6 * a + 2 * c) / P) + ((6 * a + 2 * c) / P - log 10 * 2 ^ W)| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- `log10e_q`. -/
def log10eQ (S : ℕ) : ℤ := truncDiv (2 ^ (2 * S + 16)) (ln10Q (S + 16)).toNat

/-! ## The base -/

/-- ln B for B = 2 or 10. -/
noncomputable def lnB (ten : Bool) : ℝ := if ten then log 10 else log 2
def lnBQ (ten : Bool) (S : ℕ) : ℤ := if ten then ln10Q S else ln2Q S
/-- `log2e` and `log10e`, and their fixed-point values. -/
def logE (ten : Bool) : ℚ := if ten then 0x1bcb7b1526e50e / 2 ^ 54 else log2e
def logEQ (ten : Bool) (S : ℕ) : ℤ := if ten then log10eQ S else log2eQ S

theorem lnBQ_err (ten : Bool) {S : ℕ} (hS : 1 ≤ S) : |(lnBQ ten S : ℝ) - lnB ten * 2 ^ S| ≤ 1 := by
  cases ten
  · have := ln2Q_err hS; simp only [lnBQ, lnB, Bool.false_eq_true, ite_false]; exact this
  · have := ln10Q_err hS; simp only [lnBQ, lnB, ite_true]; exact this

theorem lnB_range (ten : Bool) : 0.6931 ≤ lnB ten ∧ lnB ten ≤ 2.3026 ∧ (ten = false → lnB ten ≤ 0.6932) := by
  have q : |(ln10Q 40 : ℚ) / 2 ^ 40 - 23025850929 / 10 ^ 10| ≤ 1 / 10 ^ 9 := by decide +kernel
  have q' := (Rat.cast_le (K := ℝ)).2 q
  push_cast at q'
  have e := ln10Q_err (W := 40) (by norm_num)
  obtain ⟨e₁, e₂⟩ := abs_le.1 e
  obtain ⟨q₁, q₂⟩ := abs_le.1 q'
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at q₁
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at q₂
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  cases ten
  · simp only [lnB, Bool.false_eq_true, ite_false]
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  · simp only [lnB, ite_true]
    refine ⟨?_, ?_, by simp⟩ <;> norm_num at * <;> linarith

theorem log10eQ_err (S : ℕ) : |(log10eQ S : ℝ) - 1 / log 10 * 2 ^ S| ≤ 1.1 := by
  have h := abs_le.1 (ln10Q_err (W := S + 16) (by omega))
  obtain ⟨l₁, l₂, -⟩ := lnB_range true
  change 0.6931 ≤ log 10 at l₁
  change log 10 ≤ 2.3026 at l₂
  have D₁ : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
  have l₀ : 0 < log 10 := by linarith
  rw [pow_add] at h
  set D : ℝ := 2 ^ S with hD
  have big : 0.69 * (D * 65536) - 1 ≤ (ln10Q (S + 16) : ℝ) := by nlinarith [h.1]
  have pos : (0 : ℝ) < (ln10Q (S + 16) : ℝ) := by linarith
  have pos' : 0 < ln10Q (S + 16) := by exact_mod_cast pos
  have cast : (((ln10Q (S + 16)).toNat : ℕ) : ℝ) = (ln10Q (S + 16) : ℝ) := by
    exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg pos'.le)
  have t := truncDiv_err (2 ^ (2 * S + 16)) (d := (ln10Q (S + 16)).toNat) (by omega)
  rw [cast] at t
  unfold log10eQ
  have e : ((2 ^ (2 * S + 16) : ℤ) : ℝ) = 65536 * D ^ 2 := by
    push_cast; rw [pow_add, mul_comm 2 S, pow_mul]; norm_num; ring
  rw [e] at t
  set p : ℝ := (ln10Q (S + 16) : ℝ)
  have close : |65536 * D ^ 2 / p - 1 / log 10 * D| ≤ 0.1 := by
    have e : 65536 * D ^ 2 / p - 1 / log 10 * D = D * (log 10 * (D * 2 ^ 16) - p) / (log 10 * p) := by field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < D), abs_of_pos (by positivity : 0 < log 10 * p),
      div_le_iff₀ (by positivity)]
    have : |log 10 * (D * 2 ^ 16) - p| ≤ 1 := abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
    calc D * |log 10 * (D * 2 ^ 16) - p| ≤ D * 1 := by gcongr
      _ ≤ 0.1 * (0.69 * (0.69 * (D * 65536) - 1)) := by linarith
      _ ≤ _ := by gcongr <;> linarith
  calc _ = |((truncDiv (2 ^ (2 * S + 16)) (ln10Q (S + 16)).toNat : ℝ) - 65536 * D ^ 2 / p)
        + (65536 * D ^ 2 / p - 1 / log 10 * D)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- 1/ln B within 1.1 units. -/
theorem logEQ_err (ten : Bool) (S : ℕ) : |(logEQ ten S : ℝ) - 1 / lnB ten * 2 ^ S| ≤ 1.1 := by
  cases ten
  · have := log2eQ_err S; simp only [logEQ, lnB, Bool.false_eq_true, ite_false]; exact this
  · have := log10eQ_err S; simp only [logEQ, lnB, ite_true]; exact this

/-- The double constants are within a quarter of a last bit of 1/ln B. -/
theorem logE_near (ten : Bool) : |((logE ten : ℚ) : ℝ) * lnB ten - 1| ≤ 1 / 2 ^ 55 ∧ 0.4342 ≤ ((logE ten : ℚ) : ℝ)
    ∧ ((logE ten : ℚ) : ℝ) ≤ 1.4427 := by
  have q : ∀ ten, |logE ten * (lnBQ ten 100 / 2 ^ 100) - 1| ≤ 1 / 2 ^ 55 - 2 / 2 ^ 99 ∧ 4342 / 10000 ≤ logE ten
      ∧ logE ten ≤ 14427 / 10000 := by decide +kernel
  obtain ⟨q₁, q₂, q₃⟩ := q ten
  have q₁' := (Rat.cast_le (K := ℝ)).2 q₁
  have q₂' := (Rat.cast_le (K := ℝ)).2 q₂
  have q₃' := (Rat.cast_le (K := ℝ)).2 q₃
  push_cast at q₁' q₂' q₃'
  refine ⟨?_, by norm_num at q₂' ⊢; exact q₂', by norm_num at q₃' ⊢; exact q₃'⟩
  have e := lnBQ_err ten (S := 100) (by norm_num)
  have P : (0 : ℝ) < 2 ^ 100 := by positivity
  have near : |lnB ten - (lnBQ ten 100 : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 100 := by
    rw [abs_sub_comm, div_sub' P.ne', abs_div, abs_of_pos P, mul_comm]; gcongr
  have m := abs_mul_le (abs_le.2 ⟨by linarith, q₃'⟩ : |((logE ten : ℚ) : ℝ)| ≤ 14427 / 10000) near
  calc _ = |(((logE ten : ℚ) : ℝ) * ((lnBQ ten 100 : ℝ) / 2 ^ 100) - 1)
        + ((logE ten : ℚ) : ℝ) * (lnB ten - (lnBQ ten 100 : ℝ) / 2 ^ 100)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by norm_num at *; linarith

/-! ## The double tier -/

/-- `log_k::log2` and `log10`. -/
def Machine.logBValue {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α) (ten : Bool) (N : ℕ) (x : α) : α :=
  b.rnd (b.logValue N x * (logE ten : α))

/-- `Rel2` and `Rel10`, before `up`. -/
def logBRel (ten : Bool) (N : ℕ) : ℚ := logRel N + u + (if ten then 1 / 2 ^ 55 else 102 / 100 / 2 ^ 56)

/-- The size of `log_k` at the output's target, and its constant. -/
structure LogBSize (ten : Bool) where
  N : ℕ
  Rel : ℝ
  h₁ : 2 ≤ N
  h₂ : N ≤ 9
  hRel : ((logBRel ten N : ℚ) : ℝ) ≤ 1.001 * Rel

noncomputable def logBAttemptBound (b : Build) {ten : Bool} (size : LogBSize ten) (x : ℚ) (rd : Reading) : ℝ :=
  let x' := rd.double b x
  b.fpInputBound rd (b.expBound size.Rel |b.logBValue ten size.N x'|) x' (b.rnd ((if ten then 1 else 3 / 2) / |x'|))

/-- log B moves with its argument by 1/(x·ln B), and the slope that the code adds is more. -/
theorem logB_move (ten : Bool) {x x' X : ℝ} (hx : 0 < x) (h : |x' - x| ≤ X) (hX : X ≤ 1 / 100000 * x) :
    |log x' / lnB ten - log x / lnB ten| ≤ 1.0012 / lnB ten * (X / x) := by
  obtain ⟨l₁, -, -⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 (h.trans hX)
  have x₀ : 0 < x' := by linarith
  have e : log x' - log x = log (1 + (x' - x) / x) := by rw [← log_div x₀.ne' hx.ne']; congr 1; field_simp; ring
  have d : |(x' - x) / x| ≤ X / x := by rw [abs_div, abs_of_pos hx]; gcongr
  have small : |(x' - x) / x| ≤ 1 / 1000 := by
    refine d.trans ?_
    rw [div_le_iff₀ hx]; linarith
  have m := abs_log_le small
  rw [← sub_div, abs_div, abs_of_pos lp, e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right lp]
  have : 0 ≤ X / x := (abs_nonneg _).trans d
  linarith

set_option maxHeartbeats 1000000 in
theorem logB_kernel (b : Build) {ten : Bool} (size : LogBSize ten) {x : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    {rd : Reading} (hrd : rd.Fits x) :
    KernelResult (b.logBValue ten size.N (rd.double b x)) (logBAttemptBound b size x rd) (log x / lnB ten) := by
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  have hη := η_pos
  have hU := U_val
  obtain ⟨l₁, l₂, l₃⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  obtain ⟨c₁, c₂, c₃⟩ := logE_near ten
  -- the argument
  have near : |rd.double b x - x| ≤ 1 / 2 ^ 50 * |rd.double b x| ∧ IsDouble (rd.double b x) := by
    cases rd with
    | exact => exact ⟨by change |(x : ℝ) - x| ≤ _; rw [sub_self, abs_zero]; positivity, hrd⟩
    | index p q j =>
      obtain ⟨p₀, q₀, -, q₁, e⟩ := hrd
      have near := inputDouble_err b p₀ q₀ q₁ j
      have e' : (x : ℝ) = j * p / q := by rw [e]; push_cast; rfl
      rw [← e'] at near
      exact ⟨near, b.rnd_double _⟩
  obtain ⟨near, d⟩ := near
  set x' := rd.double b x
  have pos : 0 < x' := by
    by_contra hc
    push Not at hc
    rw [abs_of_nonpos hc] at near
    norm_num at near; linarith [(abs_le.1 near).1]
  rw [abs_of_pos pos] at near
  obtain ⟨n₁, n₂⟩ := abs_le.1 near
  have x₅ : 0.99999 * x ≤ x' := by norm_num at n₁; linarith
  have x₆ : x' ≤ 1.00001 * x := by norm_num at n₂; linarith
  have xa : |x'| = x' := abs_of_pos pos
  -- the logarithm, and its product with 1/ln B
  have e := logValue_err b size.h₁ size.h₂ d pos
  obtain ⟨-, -, R₁⟩ := logRel_facts size.h₁ size.h₂
  have R₁' := (Rat.cast_le (K := ℝ)).2 R₁
  push_cast at R₁'
  set w := b.logValue size.N x'
  have r := b.rnd_err (w * (logE ten : ℚ))
  change |b.logBValue ten size.N x' - _| ≤ _ at r
  set v := b.logBValue ten size.N x'
  set c := ((logE ten : ℚ) : ℝ)
  set R := ((logRel size.N : ℚ) : ℝ)
  have R₅ : 5 * U ≤ R := by
    have all : ∀ N : ℕ, 2 ≤ N → N ≤ 9 → 5 * u ≤ logRel N := fun N h₁ h₂ => by interval_cases N <;> decide +kernel
    have h := (Rat.cast_le (K := ℝ)).2 (all size.N size.h₁ size.h₂)
    push_cast at h; rw [u_cast] at h; exact h
  have R₀ : 0 ≤ R := by have := U_pos; linarith
  have W := abs_nonneg w
  have cp : 0 < c := by linarith
  have wc : |w * c| = |w| * c := by rw [abs_mul, abs_of_pos cp]
  rw [wc] at r
  have vs := abs_sub_abs_le_abs_sub v (w * c)
  have vs' := abs_sub_abs_le_abs_sub (w * c) v
  rw [abs_sub_comm] at vs'
  rw [wc] at vs vs'
  -- everything relative to |v|
  set ε := (if ten then (1 : ℝ) / 2 ^ 55 else 102 / 100 / 2 ^ 56) with hε
  have ce : |c - 1 / lnB ten| ≤ ε * c * 1.0001 := by
    have q : ∀ ten, |logE ten * (lnBQ ten 100 / 2 ^ 100) - 1| ≤ (if ten then 1 / 2 ^ 55 else 102 / 100 / 2 ^ 56) := by
      decide +kernel
    have q' := (Rat.cast_le (K := ℝ)).2 (q ten)
    have qe : (((if ten then 1 / 2 ^ 55 else 102 / 100 / 2 ^ 56 : ℚ)) : ℝ) = ε := by rw [hε]; cases ten <;> norm_num
    rw [qe] at q'
    push_cast at q'
    have e := lnBQ_err ten (S := 100) (by norm_num)
    have P : (0 : ℝ) < 2 ^ 100 := by positivity
    have near : |lnB ten - (lnBQ ten 100 : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 100 := by
      rw [abs_sub_comm, div_sub' P.ne', abs_div, abs_of_pos P, mul_comm]; gcongr
    have m := abs_mul_le (by rw [abs_of_pos cp] : |c| ≤ c) near
    have ε₀ : 1 / 2 ^ 57 ≤ ε := by rw [hε]; split_ifs <;> norm_num
    have k : |c * lnB ten - 1| ≤ ε + c * (1 / 2 ^ 100) := by
      calc _ = |(c * ((lnBQ ten 100 : ℝ) / 2 ^ 100) - 1) + c * (lnB ten - (lnBQ ten 100 : ℝ) / 2 ^ 100)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add q' m)
    have e' : c - 1 / lnB ten = (c * lnB ten - 1) / lnB ten := by field_simp
    rw [e', abs_div, abs_of_pos lp, div_le_iff₀ lp]
    refine k.trans ?_
    have one : 0.999999 ≤ c * lnB ten := by have := (abs_le.1 c₁).1; norm_num at this ⊢; linarith
    have : ε * 0.999999 ≤ ε * (c * lnB ten) := mul_le_mul_of_nonneg_left one (le_trans (by norm_num) ε₀)
    have : c * (1 / 2 ^ 100) ≤ 1.4427 * (1 / 2 ^ 100) := by gcongr
    norm_num at *; linarith
  have rel : ((logBRel ten size.N : ℚ) : ℝ) = R + U + ε := by
    rw [logBRel]; push_cast; rw [u_cast, hε]; cases ten <;> simp [R]
  have εs : 0 ≤ ε ∧ ε ≤ U / 2 := by rw [hε, hU]; split_ifs <;> constructor <;> norm_num
  have iB : 1 / lnB ten ≤ 1.0001 * c := by
    have := (abs_le.1 ce).1
    have : ε * c * 1.0001 ≤ U / 2 * c * 1.0001 := by gcongr; exact εs.2
    rw [hU] at this; linarith
  have close : |v - log x' / lnB ten| ≤ 1.171 * (R + U + ε) * |v| + 20 * η := by
    have s : v - log x' / lnB ten = (v - w * c) + w * (c - 1 / lnB ten) + (w - log x') * (1 / lnB ten) := by field_simp; ring
    have m₁ := abs_mul_le (le_refl |w|) ce
    have m₂ : |(w - log x') * (1 / lnB ten)| ≤ (1.17 * R * |w| + 5 * η) * (1.0001 * c) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / lnB ten)]; gcongr
    rw [s]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    -- |w|·c within U of |v|
    have wv : |w| * c ≤ 1.0000001 * |v| + 2 * η := by rw [hU] at r; linarith [abs_nonneg v]
    have t₁ : |w| * (ε * c * 1.0001) ≤ ε * 1.0001 * (1.0000001 * |v| + 2 * η) := by
      calc _ = ε * 1.0001 * (|w| * c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left wv (by linarith [εs.1])
    have t₂ : (1.17 * R * |w| + 5 * η) * (1.0001 * c) ≤ 1.17 * 1.0001 * R * (1.0000001 * |v| + 2 * η) + 5.0005 * η * 1.4427 := by
      calc _ = 1.17 * 1.0001 * R * (|w| * c) + 5.0005 * η * c := by ring
        _ ≤ _ := by gcongr
    have Rη : R * η ≤ 0.001 * η := by gcongr; linarith
    have εη : ε * η ≤ 0.001 * η := by gcongr; rw [hU] at εs; linarith [εs.2]
    have V := abs_nonneg v
    have RV : 0 ≤ R * |v| := by positivity
    have εV : 0 ≤ ε * |v| := mul_nonneg εs.1 V
    have UV : 0 ≤ U * |v| := mul_nonneg U_pos.le V
    have rU : U * (|w| * c) ≤ U * (1.0000001 * |v| + 2 * η) := by have := U_pos; gcongr
    have Uη : U * η ≤ 0.001 * η := by gcongr; rw [hU]; norm_num
    linarith
  -- the bound
  have hR := size.hRel
  rw [rel] at hR
  have Rel₀ : 5 * U ≤ size.Rel := by have := U_pos; linarith [εs.1]
  have Rp : 0 ≤ size.Rel := le_trans (by have := U_pos; positivity) Rel₀
  obtain ⟨t₁, t₂⟩ := expBound_ge b Rp (abs_nonneg v)
  have tiny : 1000 * η ≤ 2 ^ (-500 : ℤ) := Build.η_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have V := abs_nonneg v
  have RV : (R + U + ε) * |v| ≤ 1.001 * (size.Rel * |v|) := by
    rw [← mul_assoc]; gcongr
  have RV₀ : 0 ≤ size.Rel * |v| := by positivity
  have UV : 5 * U * |v| ≤ size.Rel * |v| := by gcongr
  have UV₀ : 0 ≤ U * |v| := mul_nonneg U_pos.le V
  -- the slope
  have s₀ : (0.4343 : ℝ) ≤ (if ten then (1 : ℝ) else 3 / 2) ∧ (if ten then (1 : ℝ) else 3 / 2) ≤ 1.5
      ∧ 1.03 / lnB ten ≤ (if ten then (1 : ℝ) else 3 / 2) := by
    have f : ten = false → 1.03 / lnB ten ≤ 3 / 2 := fun h => by rw [div_le_iff₀ lp]; linarith
    have g : ten = true → 1.03 / lnB ten ≤ 1 := fun h => by
      rw [div_le_one lp]
      have low := (abs_le.1 c₁).1
      have top : c ≤ 0.4344 := by change ((logE ten : ℚ) : ℝ) ≤ _; rw [h]; norm_num [logE]
      have : c * lnB ten ≤ 0.4344 * lnB ten := by gcongr
      norm_num at low this ⊢; linarith
    cases ten <;> refine ⟨by norm_num, by norm_num, ?_⟩ <;> simp at f g ⊢ <;> assumption
  set σ : ℝ := if ten then 1 else 3 / 2
  obtain ⟨s₁, s₂, s₃⟩ := s₀
  have i₁ : 0 < σ / x' := by positivity
  have i₂ : σ / x' ≤ 2 ^ 66 := by
    rw [div_le_iff₀ pos]
    calc σ ≤ 1.5 := s₂
      _ ≤ (2 : ℝ) ^ 66 * (0.99999 * (1 / 2 ^ 64)) := by norm_num
      _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_left x₃ (by norm_num)).trans x₅
  have i₃ : (2 : ℝ) ^ (-1022 : ℤ) ≤ |σ / x'| := by
    rw [abs_of_pos i₁, le_div_iff₀ pos]
    calc (2 : ℝ) ^ (-1022 : ℤ) * x' ≤ 2 ^ (-1022 : ℤ) * (1.00001 * 2 ^ 64) := by
          gcongr; exact x₆.trans (mul_le_mul_of_nonneg_left x₄ (by norm_num))
      _ ≤ 2 ^ (-100 : ℤ) * (1.00001 * 2 ^ 64) := by gcongr <;> norm_num
      _ ≤ _ := le_trans (by norm_num) s₁
  have s₅ := b.rnd_err_normal i₃
  rw [abs_of_pos i₁] at s₅
  obtain ⟨s₆, s₇⟩ := abs_le.1 s₅
  have shape : logBAttemptBound b size x rd = b.fpInputBound rd (b.expBound size.Rel |v|) x' (b.rnd (σ / x')) := by
    unfold logBAttemptBound; dsimp only; change b.fpInputBound rd _ x' (b.rnd (_ / |x'|)) = _; rw [xa]
  rw [shape]
  set s := b.rnd (σ / x')
  have sp : 0 ≤ s := by rw [hU] at s₆; linarith
  have st : s ≤ 2 ^ 67 := by
    have : (2 : ℝ) ^ 67 = 2 * 2 ^ 66 := by norm_num
    rw [hU] at s₇; linarith
  refine fp_result b (f := fun t => log t / lnB ten) hrd (b.rnd_double _) (b.rnd_double _) t₁ (by linarith) sp ?_ ?_ (fun nr => ?_)
  · -- η·2^67 is far below 2^-500
    have : η * s ≤ η * 2 ^ 67 := by gcongr
    have e : η * 2 ^ 67 ≤ 0.001 * 2 ^ (-500 : ℤ) := by
      have : η * 2 ^ 67 = 2 ^ (-1008 : ℤ) := by unfold η; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      rw [this]
      calc (2 : ℝ) ^ (-1008 : ℤ) ≤ 2 ^ (-510 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 2 ^ (-10 : ℤ) * 2 ^ (-500 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := by gcongr; norm_num
    linarith
  · refine close.trans ?_
    have e : 1.171 * (R + U + ε) * |v| = 1.171 * ((R + U + ε) * |v|) := by ring
    rw [e]; linarith
  · -- the input's rounding
    have m := logB_move ten x₀ nr (by change 1 / 2 ^ 50 * |x'| ≤ _; rw [xa]; norm_num; linarith)
    refine m.trans ?_
    change 1.0012 / lnB ten * (1 / 2 ^ 50 * |x'| / x) ≤ 1.1 * (1 / 2 ^ 50 * |x'| * s) + _
    rw [xa]
    have B₀ : 0 ≤ b.expBound size.Rel |v| := le_trans (by positivity) t₁
    have xs : 0.9999 * σ ≤ x' * s := by
      have : x' * (σ / x') = σ := by field_simp
      have : x' * (0.9999 * (σ / x')) ≤ x' * s := by gcongr; rw [hU] at s₆; linarith
      linarith
    have rx : x' / x ≤ 1.00001 := by rw [div_le_iff₀ x₀]; exact x₆
    have k : 1.0012 / lnB ten ≤ 0.9721 * σ := by
      have : 1.0012 / lnB ten = 1.0012 / 1.03 * (1.03 / lnB ten) := by field_simp
      rw [this]
      calc _ ≤ 1.0012 / 1.03 * σ := by gcongr
        _ ≤ _ := by gcongr; norm_num
    calc 1.0012 / lnB ten * (1 / 2 ^ 50 * x' / x) = 1 / 2 ^ 50 * (1.0012 / lnB ten * (x' / x)) := by ring
      _ ≤ 1 / 2 ^ 50 * (0.9721 * σ * 1.00001) := by gcongr
      _ ≤ 1 / 2 ^ 50 * (1.1 * (x' * s)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith

/-! ## The double-double tier -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorRing α] (b : Machine α)

/-- `Log2e` and `Log10e`. -/
def ddLogE (ten : Bool) : DD α := b.ofFixed (logEQ ten 136) 136
/-- `kernels::log2` and `log10` over a set. -/
def ddLogB (ten full : Bool) (x : DD α) : DD α := b.ddMul (if full then b.fullLog x else b.leanLog x) (b.ddLogE ten)

/-- `logb_bound`: `L` and `E` are doubles above ln B and 1/ln B, `C` what the product adds relatively. -/
def ddLogBBound (Abs Per L E C v : α) : α :=
  b.rnd (b.prod 42 (b.ddLogBound Abs Per (b.rnd (|v| * L))) E + b.prod 43 C |v|)

end Machine

/-- The kernels' constants, those of log's and the product's. -/
structure DdLogBSize (ten : Bool) where
  log : DdLogSize
  L : ℝ
  E : ℝ
  C : ℝ
  hL : 1.000005 * lnB ten ≤ L
  hE : 1.000001 / lnB ten ≤ E
  hC : 11 / 2 ^ 106 ≤ C
  top : ∀ full, log.Per full ≤ 1 / 10 ^ 9

noncomputable def ddLogBValue (b : Build) (ten : Bool) (x : ℚ) (rd : DdReading) (full : Bool) : DD ℝ :=
  b.ddLogB ten full (b.ddRead x rd)
noncomputable def ddLogBAttemptBound (b : Build) {ten : Bool} (size : DdLogBSize ten) (x : ℚ) (rd : DdReading) (full : Bool) : ℝ :=
  let X := b.ddRead x rd
  b.ddInputBound rd (b.ddLogBBound (size.log.Abs full) (size.log.Per full) size.L size.E size.C (ddLogBValue b ten x rd full).hi)
    X.hi (b.rnd ((if ten then 1 else 3 / 2) / |X.hi|))

/-- Both log kernels at once, with their bound's two constants. -/
theorem ddLogKernel_err (b : Build) (size : DdLogSize) (full : Bool) {x : DD ℝ} (hx : x.Ok) (h₁ : 1 / 2 ^ 100 ≤ x.hi)
    (h₂ : x.hi ≤ 2 ^ 100) :
    let v := if full then b.fullLog x else b.leanLog x
    v.Ok ∧ |v.val - log x.val| ≤ size.Abs full + size.Per full * |v.hi| ∧ 8 / 2 ^ 106 ≤ size.Abs full ∧ 0 ≤ size.Per full := by
  intro v
  have hU := U_val
  obtain ⟨⟨s₁, s₂⟩, s₃, s₄⟩ := (⟨size.hLean, size.hFull⟩ : _ ∧ _)
  cases full
  · obtain ⟨k₁, k₂⟩ := leanLog_err b hx h₁ h₂
    refine ⟨k₁, k₂.trans (add_le_add s₁ (mul_le_mul_of_nonneg_right s₂ (abs_nonneg _))), ?_, le_trans (by positivity) s₂⟩
    rw [hU] at s₁; norm_num at s₁ ⊢; linarith
  · obtain ⟨k₁, k₂⟩ := fullLog_err b hx h₁ h₂
    exact ⟨k₁, k₂.trans (add_le_add s₃ (mul_le_mul_of_nonneg_right s₄ (abs_nonneg _))), le_trans (by norm_num) s₃,
      le_trans (by positivity) s₄⟩

/-- A positive input between 2^-64 and 2^64 as a double-double. -/
theorem ddRead_pos (b : Build) {x : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64) {rd : DdReading} (hrd : rd.Fits x) :
    (b.ddRead (x : ℝ) rd).Ok ∧ 0 < (b.ddRead (x : ℝ) rd).val ∧ 0.999 * x ≤ (b.ddRead (x : ℝ) rd).hi
      ∧ (b.ddRead (x : ℝ) rd).hi ≤ 1.001 * x ∧ 1 / 2 ^ 100 ≤ (b.ddRead (x : ℝ) rd).hi ∧ (b.ddRead (x : ℝ) rd).hi ≤ 2 ^ 100 := by
  obtain ⟨r₁, -, r₃⟩ := ddRead_near b hrd
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  set X := b.ddRead (x : ℝ) rd
  have rel : |X.val - x| ≤ 1e-30 * x := by
    refine r₃.trans ?_
    rw [abs_of_pos x₀]; gcongr; norm_num
  obtain ⟨v₁, v₂⟩ := abs_le.1 rel
  have Xv : 0 < X.val := by linarith
  have Xh := r₁.hi_near
  rw [abs_of_pos Xv, U_val] at Xh
  obtain ⟨w₁, w₂⟩ := abs_le.1 Xh
  have X₁ : 0.999 * x ≤ X.hi := by linarith
  have X₂ : X.hi ≤ 1.001 * x := by linarith
  exact ⟨r₁, Xv, X₁, X₂, le_trans (by norm_num) ((mul_le_mul_of_nonneg_left x₃ (by norm_num)).trans X₁),
    X₂.trans ((mul_le_mul_of_nonneg_left x₄ (by norm_num)).trans (by norm_num))⟩

set_option maxHeartbeats 1000000 in
theorem ddLogB_result (b : Build) {ten : Bool} (size : DdLogBSize ten) {x : ℚ} (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    {rd : DdReading} (hrd : rd.Fits x) (full : Bool) :
    DdResult (ddLogBValue b ten x rd full) (ddLogBAttemptBound b size x rd full) (log x / lnB ten) := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have ηs : η ≤ 1 / 2 ^ 250 := by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have x₀ : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x₃
  obtain ⟨r₁, Xv, X₁, X₂, lo, hi⟩ := ddRead_pos b x₃ x₄ hrd
  obtain ⟨l₁, l₂, l₃⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  have ip : 0 < 1 / lnB ten := by positivity
  have i₁ : 1 / lnB ten ≤ 1.4428 := by rw [div_le_iff₀ lp]; linarith
  have i₂ : 0.4342 ≤ 1 / lnB ten := by rw [le_div_iff₀ lp]; linarith
  set X := b.ddRead (x : ℝ) rd with hX
  have X₀ : 0 < X.hi := by linarith
  have Xa : |X.hi| = X.hi := abs_of_pos X₀
  obtain ⟨k₁, k₂, A₀, P₀⟩ := ddLogKernel_err b size.log full r₁ lo hi
  -- the constant, and the product with it
  have EN : (b.ddLogE ten).Near (1 / lnB ten) (2.01 / 2 ^ 106 * (1 / lnB ten)) := by
    have P : (0 : ℝ) < 2 ^ 136 := by positivity
    refine near_fixed b (by norm_num) (δ := 1.1 / 2 ^ 136) (V := 1 / lnB ten) ?_ (by rw [abs_of_pos ip]) (by norm_num at i₂ ⊢; linarith)
    rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, mul_comm]; exact logEQ_err ten 136
  set u := if full then b.fullLog X else b.leanLog X
  obtain ⟨m₁, m₂⟩ := b.ddMul_err k₁ EN.ok
  have shape : ddLogBValue b ten x rd full = b.ddMul u (b.ddLogE ten) := rfl
  set w := b.ddMul u (b.ddLogE ten)
  set A := size.log.Abs full
  set Q := size.log.Per full
  have uv := k₁.val_le
  have uh := k₁.hi_le
  have wv := m₁.val_le
  have wh := m₁.hi_le
  have Eh : |(b.ddLogE ten).hi| ≤ 1.00001 * (1 / lnB ten) := by
    have := EN.hi_le (V := 1 / lnB ten) (by rw [abs_of_pos ip])
    linarith
  have UH := abs_nonneg u.hi
  have WH := abs_nonneg w.hi
  -- w against u/ln B, in units of |u|/ln B
  set T := |u.hi| * (1 / lnB ten) with hT
  have T₀ : 0 ≤ T := by positivity
  have p₁ : |u.hi| * |(b.ddLogE ten).hi| ≤ 1.00001 * T := by
    calc _ ≤ |u.hi| * (1.00001 * (1 / lnB ten)) := by gcongr
      _ = _ := by rw [hT]; ring
  have p₂ : |u.val * ((b.ddLogE ten).val - 1 / lnB ten)| ≤ 2.011 / 2 ^ 106 * T := by
    have : |u.val| ≤ 1.000001 * |u.hi| := by rw [hU] at uv; linarith
    calc _ ≤ 1.000001 * |u.hi| * (2.01 / 2 ^ 106 * (1 / lnB ten)) := abs_mul_le this EN.err
      _ = 2.01000201 / 2 ^ 106 * T := by rw [hT]; ring
      _ ≤ _ := by gcongr; norm_num
  rw [UU_val] at m₂
  have p₃ : |w.val - u.val * (1 / lnB ten)| ≤ 10.04 / 2 ^ 106 * T + 8 * η := by
    calc _ = |(w.val - u.val * (b.ddLogE ten).val) + u.val * ((b.ddLogE ten).val - 1 / lnB ten)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- T against |w|
  have uT : |u.val * (1 / lnB ten)| ≤ 1.000001 * T ∧ 0.999999 * T ≤ |u.val * (1 / lnB ten)| := by
    rw [abs_mul, abs_of_pos ip, hT]
    rw [hU] at uv uh
    constructor
    · calc _ ≤ (1.000001 * |u.hi|) * (1 / lnB ten) := by gcongr; linarith
        _ = _ := by ring
    · calc _ = (0.999999 * |u.hi|) * (1 / lnB ten) := by ring
        _ ≤ _ := by gcongr; linarith [abs_nonneg u.val]
  have Tw : T ≤ 1.000002 * |w.hi| + 10 * η := by
    have h := abs_sub_abs_le_abs_sub (u.val * (1 / lnB ten)) w.val
    rw [abs_sub_comm] at h
    rw [hU] at wv
    have : 10.04 / 2 ^ 106 * T ≤ 1e-9 * T := by gcongr; norm_num
    linarith [uT.2]
  set q := |w.hi| with hq
  -- the code's constants
  obtain ⟨hL, hE, hC⟩ := (⟨size.hL, size.hE, size.hC⟩ : _ ∧ _ ∧ _)
  have L₀ : 0 ≤ size.L := le_trans (by positivity) hL
  have E₀ : 0 ≤ size.E := le_trans (by positivity) hE
  have E₁ : 0.4342 ≤ size.E := by
    have : 1 / lnB ten ≤ 1.000001 / lnB ten := by gcongr; norm_num
    linarith
  have C₀ : 0 ≤ size.C := le_trans (by positivity) hC
  -- the bound, from inside out
  have qL : 0 ≤ q * size.L := by positivity
  have a₁ := rnd_ge b qL
  have a₂ := b.rnd_nonneg qL
  set y := b.rnd (q * size.L)
  have yu : |u.hi| ≤ 1.0000001 * y + 100 * η := by
    have e : |u.hi| = T * lnB ten := by rw [hT]; field_simp
    have h₁ : T * lnB ten ≤ (1.000002 * q + 10 * η) * lnB ten := by gcongr
    have h₂ : q * (1.000005 * lnB ten) ≤ q * size.L := by gcongr
    have h₄ : 0 ≤ q * lnB ten := by positivity
    have h₃ : 10 * η * lnB ten ≤ 10 * η * 2.3026 := by gcongr
    rw [hU] at a₁; linarith
  have Ay : 0.9999 * (A + Q * y) ≤ b.ddLogBound A Q y ∧ 0 ≤ b.ddLogBound A Q y := by
    unfold Machine.ddLogBound
    rw [abs_of_nonneg a₂]
    have Qy : 0 ≤ Q * y := by positivity
    have c₁ := prod_ge b 41 P₀ a₂
    have h₁ : 1000000 * η ≤ 8 / 2 ^ 106 := by norm_num at ηs ⊢; linarith
    have p₀ : 0 ≤ A + b.prod 41 Q y := by rw [hU] at c₁; linarith
    have c₂ := rnd_ge b p₀
    refine ⟨?_, b.rnd_nonneg p₀⟩
    rw [hU] at *; linarith
  obtain ⟨a₃, a₄⟩ := Ay
  set B₁ := b.ddLogBound A Q y
  have a₅ := prod_ge b 42 a₄ E₀
  have a₆ := prod_ge b 43 C₀ WH
  have Cq : 0 ≤ size.C * q := by positivity
  have BE : 0 ≤ B₁ * size.E := by positivity
  have a₇ : 0.9999 * (A + Q * y) * size.E ≤ B₁ * size.E := by gcongr
  have Qy : 0 ≤ Q * y := by positivity
  have AE : A * 0.4342 ≤ A * size.E := by gcongr
  have h₁ : 1000000 * η ≤ 8 / 2 ^ 106 := by norm_num at ηs ⊢; linarith
  have p₀ : 0 ≤ b.prod 42 B₁ size.E + b.prod 43 size.C q := by
    have : 0 ≤ Q * y * size.E := by positivity
    rw [hU] at a₅ a₆; linarith
  have a₈ := rnd_ge b p₀
  have base : 0.999 * ((A + Q * y) * size.E + size.C * q) ≤ b.ddLogBBound A Q size.L size.E size.C w.hi := by
    unfold Machine.ddLogBBound
    have : 0 ≤ Q * y * size.E := by positivity
    rw [hU] at *; linarith
  -- what the kernel and the product leave
  set Z := (A + Q * |u.hi|) * (1 / lnB ten) + 10.041 / 2 ^ 106 * q + 9 * η with hZ
  have Z₀ : 0 ≤ Z := by positivity
  have close : |w.val - log X.val / lnB ten| ≤ Z := by
    have e : w.val - log X.val / lnB ten = (w.val - u.val * (1 / lnB ten)) + (u.val - log X.val) * (1 / lnB ten) := by ring
    have : |(u.val - log X.val) * (1 / lnB ten)| ≤ (A + Q * |u.hi|) * (1 / lnB ten) := by
      rw [abs_mul, abs_of_pos ip]; gcongr
    have : 10.04 / 2 ^ 106 * T ≤ 10.04 / 2 ^ 106 * (1.000002 * q + 10 * η) := by gcongr
    have : 10.04 / 2 ^ 106 * (10 * η) ≤ η := by
      calc _ = 100.4 / 2 ^ 106 * η := by ring
        _ ≤ 1 * η := by gcongr; norm_num
        _ = η := one_mul η
    have : 10.04 / 2 ^ 106 * (1.000002 * q) ≤ 10.041 / 2 ^ 106 * q := by
      calc _ = 10.04 * 1.000002 / 2 ^ 106 * q := by ring
        _ ≤ _ := by gcongr; norm_num
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hZ]; linarith
  have ZB : 0.98 * Z ≤ b.ddLogBBound A Q size.L size.E size.C w.hi := by
    refine le_trans ?_ base
    have e₁ : 1 / lnB ten ≤ size.E := le_trans (by gcongr; norm_num) hE
    have e₂ : A * (1 / lnB ten) ≤ A * size.E := by gcongr
    have e₃ : Q * |u.hi| * (1 / lnB ten) ≤ Q * (1.0000001 * y + 100 * η) * size.E := by gcongr
    have Qt : Q ≤ 1 := (size.top full).trans (by norm_num)
    have e₄ : Q * (100 * η) * size.E ≤ 1 * (100 * η) * size.E := by gcongr
    have e₅ : 1 * (100 * η) * size.E ≤ 1e-3 * (A * size.E) := by
      rw [← mul_assoc (1e-3 : ℝ)]; exact mul_le_mul_of_nonneg_right (by linarith) E₀
    have e₆ : 10.041 / 2 ^ 106 * q ≤ size.C * q := mul_le_mul_of_nonneg_right (le_trans (by gcongr; norm_num) hC) WH
    have QyE : 0 ≤ Q * y * size.E := by positivity
    rw [hZ]; linarith
  -- the input's rounding, with the slope
  have s₀ : (0.4343 : ℝ) ≤ (if ten then (1 : ℝ) else 3 / 2) ∧ (if ten then (1 : ℝ) else 3 / 2) ≤ 1.5
      ∧ 1.03 * (1 / lnB ten) ≤ (if ten then (1 : ℝ) else 3 / 2) := by
    have f : ten = false → 1.03 * (1 / lnB ten) ≤ 3 / 2 := fun _ => by linarith
    have g : ten = true → 1.03 * (1 / lnB ten) ≤ 1 := fun h => by
      have : (2.3 : ℝ) ≤ lnB ten := by
        obtain ⟨c₁, -, -⟩ := logE_near ten
        have low := (abs_le.1 c₁).1
        have top : ((logE ten : ℚ) : ℝ) ≤ 0.4344 := by rw [h]; norm_num [logE]
        have : ((logE ten : ℚ) : ℝ) * lnB ten ≤ 0.4344 * lnB ten := by gcongr
        norm_num at low this ⊢; linarith
      have : 1 / lnB ten ≤ 0.5 := by rw [div_le_iff₀ lp]; linarith
      linarith
    cases ten <;> refine ⟨by norm_num, by norm_num, ?_⟩ <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      [exact f rfl; exact g rfl]
  set σ : ℝ := if ten then 1 else 3 / 2
  obtain ⟨s₁, s₂, s₃⟩ := s₀
  have j₁ : 0 < σ / X.hi := by positivity
  have j₂ : σ / X.hi ≤ 2 ^ 101 := by
    rw [div_le_iff₀ X₀]
    calc σ ≤ 1.5 := s₂
      _ ≤ (2 : ℝ) ^ 101 * (1 / 2 ^ 100) := by norm_num
      _ ≤ _ := by gcongr
  have j₃ : (2 : ℝ) ^ (-1022 : ℤ) ≤ |σ / X.hi| := by
    rw [abs_of_pos j₁, le_div_iff₀ X₀]
    calc (2 : ℝ) ^ (-1022 : ℤ) * X.hi ≤ 2 ^ (-102 : ℤ) * 2 ^ 100 := by gcongr <;> norm_num
      _ ≤ _ := le_trans (by norm_num) s₁
  have s₅ := b.rnd_err_normal j₃
  rw [abs_of_pos j₁] at s₅
  obtain ⟨s₆, s₇⟩ := abs_le.1 s₅
  have shape' : ddLogBAttemptBound b size x rd full
      = b.ddInputBound rd (b.ddLogBBound A Q size.L size.E size.C w.hi) X.hi (b.rnd (σ / X.hi)) := by
    unfold ddLogBAttemptBound; dsimp only; rw [shape, ← hX, Xa]
  rw [shape', shape]
  set s := b.rnd (σ / X.hi)
  have sp : 0 ≤ s := by rw [hU] at s₆; linarith
  have st : s ≤ 2 ^ 102 := by
    have : (2 : ℝ) ^ 102 = 2 * 2 ^ 101 := by norm_num
    rw [hU] at s₇; linarith
  refine dd_result b (f := fun t => log t / lnB ten) hrd m₁ Z₀ close ZB sp ?_ (fun nr => ?_)
  · have : 500 * η * (1 + s) ≤ 500 * (1 / 2 ^ 250) * (1 + 2 ^ 102) := by gcongr
    refine this.trans (le_trans ?_ base)
    have : 0 ≤ Q * y * size.E := by positivity
    have e₁ : 3 / 2 ^ 106 ≤ A * size.E := by
      calc (3 : ℝ) / 2 ^ 106 ≤ 8 / 2 ^ 106 * 0.4342 := by norm_num
        _ ≤ _ := by gcongr
    have e₂ : (500 : ℝ) * (1 / 2 ^ 250) * (1 + 2 ^ 102) ≤ 0.999 * (3 / 2 ^ 106) := by norm_num
    linarith
  · have ρ₀ := (abs_nonneg _).trans nr
    change |X.val - x| ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| at nr
    change 0 ≤ ((rd.rel : ℚ) : ℝ) * |X.hi| at ρ₀
    rw [Xa] at nr ρ₀
    have ρs : ((rd.rel : ℚ) : ℝ) * X.hi ≤ 1 / 100000 * x := by
      rcases rd.rel_cases with h | h
      · rw [h, Rat.cast_zero, zero_mul]; positivity
      · rw [h]; norm_num; linarith
    have m := logB_move ten x₀ nr ρs
    change |log X.val / lnB ten - log x / lnB ten| ≤ 1.05 * (((rd.rel : ℚ) : ℝ) * |X.hi| * s) + 0.05 * Z
    refine m.trans ?_
    rw [Xa]
    have r₀ : 0 ≤ ((rd.rel : ℚ) : ℝ) := by rcases rd.rel_cases with h | h <;> rw [h] <;> norm_num
    have xs : 0.9999 * σ ≤ X.hi * s := by
      have : X.hi * (σ / X.hi) = σ := by field_simp
      have : X.hi * (0.9999 * (σ / X.hi)) ≤ X.hi * s := by gcongr; rw [hU] at s₆; linarith
      linarith
    have rx : X.hi / x ≤ 1.001 := by rw [div_le_iff₀ x₀]; exact X₂
    have k : 1.0012 / lnB ten ≤ 0.9721 * σ := by
      have : 1.0012 / lnB ten = 1.0012 * (1 / lnB ten) := by ring
      rw [this]; linarith
    calc 1.0012 / lnB ten * (((rd.rel : ℚ) : ℝ) * X.hi / x) = ((rd.rel : ℚ) : ℝ) * (1.0012 / lnB ten * (X.hi / x)) := by ring
      _ ≤ ((rd.rel : ℚ) : ℝ) * (0.9721 * σ * 1.001) := by gcongr
      _ ≤ ((rd.rel : ℚ) : ℝ) * (1.05 * (X.hi * s)) := mul_le_mul_of_nonneg_left (by linarith) r₀
      _ ≤ _ := by linarith

/-! ## The integer path -/

/-- `exact_log`: the power k with x = B^k, if any. -/
def logBExact (ten : Bool) (x : ℚ) : Option ℤ :=
  let k := Int.log (if ten then 10 else 2) x
  if x = (if ten then 10 else 2 : ℚ) ^ k then some k else none

/-- `logb_core::run<W>` for a fraction of `bits` bits. -/
def logBCore (ten : Bool) (bits : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := W + 10 + bits.size
  ⟨truncDiv ((logExact S x).1 * logEQ ten S) (2 ^ S), S, 2 * (logExact S x).2 + 2 + bits⟩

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

theorem logBCore_holds (ten : Bool) {bits W : ℕ} (hW : 16 ≤ W) (hS : W + 10 + bits.size ≤ 2 ^ 14) (hb : 1 ≤ bits) {x : ℚ} (hx : 0 < x)
    (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) :
    (logBCore ten bits x W).Holds (log x / lnB ten) := by
  have h := logCore_holds (bits := bits) (W := W + 2) (by omega) (by omega) hx
  have er := logExact_error hx x₁ x₂ (W + 10 + bits.size)
  have size := Nat.lt_size_self bits
  obtain ⟨l₁, l₂, -⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  have hS' : W + 2 + 8 + bits.size = W + 10 + bits.size := by ring
  unfold logCore Approx.Holds at h
  unfold logBCore Approx.Holds
  dsimp only at h ⊢
  rw [hS'] at h
  set S := W + 10 + bits.size with hSd
  set l := (logExact S x).1
  set e := (logExact S x).2
  have i₁ := logEQ_err ten S
  have t := truncDiv_err (l * logEQ ten S) (d := 2 ^ S) (by positivity)
  set c := logEQ ten S
  push_cast at t ⊢
  rw [zpow_natCast] at h ⊢
  set D : ℝ := 2 ^ S with hD
  have D₀ : 0 < D := by positivity
  have big : (1024 : ℝ) * (2 ^ bits.size) ≤ D := by
    rw [hD, hSd, pow_add, show (1024 : ℝ) = 2 ^ 10 by norm_num]; gcongr <;> [norm_num; omega]
  have eb : (e : ℝ) ≤ 18 * 2 ^ bits.size := by
    have : e ≤ 18 * 2 ^ bits.size := by omega
    exact_mod_cast this
  -- |ln x| is at most bits·ln 2
  have x₀ : (0 : ℝ) < x := by exact_mod_cast hx
  have lx : |log x| ≤ 0.6932 * bits := by
    have g : ∀ n : ℤ, log ((2 : ℝ) ^ n) = n * log 2 := fun n => by rw [log_zpow]
    have a₁ := log_le_log (by positivity) x₁
    have a₂ := log_le_log x₀ x₂
    rw [g] at a₁ a₂
    push_cast at a₁ a₂
    have l₂ := log_two_lt_d9
    have : (bits : ℝ) * log 2 ≤ bits * 0.6932 := by gcongr; linarith
    rw [abs_le]; constructor <;> linarith
  have la : |(l : ℝ)| ≤ D * (0.6932 * bits) + e := by
    have h₁ : |(l : ℝ)| ≤ |log x * D| + |log x * D - l| := by
      calc |(l : ℝ)| = |log x * D - (log x * D - l)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    rw [abs_mul, abs_of_pos D₀] at h₁
    have : |log x| * D ≤ 0.6932 * bits * D := by gcongr
    linarith
  have s : log x / lnB ten * D - (truncDiv (l * c) (2 ^ S) : ℝ) = -((truncDiv (l * c) (2 ^ S) : ℝ) - l * c / D)
      - l * (c - 1 / lnB ten * D) / D + (log x * D - l) * (1 / lnB ten) := by field_simp; ring
  have b₁ : |l * ((c : ℝ) - 1 / lnB ten * D) / D| ≤ 0.7626 * bits + 0.1 := by
    rw [abs_div, abs_of_pos D₀, div_le_iff₀ D₀]
    refine (abs_mul_le la i₁).trans ?_
    have : 0 ≤ (bits : ℝ) * D := by positivity
    linarith
  have b₂ : |(log x * D - l) * (1 / lnB ten)| ≤ e * 1.4428 := by
    refine abs_mul_le h ?_
    rw [abs_of_pos (by positivity), div_le_iff₀ lp]; linarith
  rw [s]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_neg]
  have hb' : (1 : ℝ) ≤ bits := by exact_mod_cast hb
  have e₀ : (0 : ℝ) ≤ e := by positivity
  linarith

/-! ## Determinism -/

noncomputable def logBCall (ten : Bool) (x : ℚ) (bits W : ℕ) (quick : ℕ → Quick) : Call where
  y := log x / lnB ten
  exact := (logBExact ten x).map fun k : ℤ => (k : ℚ)
  steps := steps (logBCore ten bits x) quick (precisions W 0)

theorem logBExact_one (ten : Bool) : logBExact ten 1 = some 0 := by
  cases ten <;> simp [logBExact]

theorem logBExact_eq {ten : Bool} {x : ℚ} {k : ℤ} (h : logBExact ten x = some k) : log x = k * lnB ten := by
  cases ten
  · simp only [logBExact, Bool.false_eq_true, ite_false] at h
    split_ifs at h with h₀
    rw [Option.some.injEq] at h
    rw [h] at h₀
    have e : (x : ℝ) = 2 ^ k := by rw [h₀]; push_cast; rfl
    rw [e, log_zpow]; simp [lnB]
  · simp only [logBExact, ite_true] at h
    split_ifs at h with h₀
    rw [Option.some.injEq] at h
    rw [h] at h₀
    have e : (x : ℝ) = 10 ^ k := by rw [h₀]; push_cast; rfl
    rw [e, log_zpow]; simp [lnB]

set_option maxHeartbeats 1000000 in
/-- **log2 and log10 store the same result in every build**, under the conditions of `log_determinism`. -/
theorem logB_determinism (ten : Bool) {o : Out} {x : ℚ} (hx : 0 < x) {bits W : ℕ} (hb : 1 ≤ bits) (hb' : bits ≤ 1024)
    (x₁ : 2 ^ (-(bits : ℤ)) ≤ (x : ℝ)) (x₂ : (x : ℝ) ≤ 2 ^ (bits : ℤ)) (x₃ : 1 / 2 ^ 64 ≤ (x : ℝ)) (x₄ : (x : ℝ) ≤ 2 ^ 64)
    (hW : 16 ≤ W) (hW' : W ≤ 1024) (hf' : o.factor ≤ 2 ^ ((W : ℤ) - 9))
    {quick : ℕ → Quick} (hq : ∀ V, (quick V).quick = true → o.q = (quick V).Q * 2 ^ (quick V).shift)
    (t : TierUse o x W) (hd : t.dbl = true → x.den < 2 ^ 64) (size : LogBSize ten) (ddSize : DdLogBSize ten)
    {fast : Build → Option Stored}
    (hf : t.Answers (logBCall ten x bits W quick) false (fun b => b.logBValue ten size.N (t.rd.double b x))
      (fun b => logBAttemptBound b size x t.rd) (fun b => ddLogBValue b ten x t.ddRd)
      (fun b => ddLogBAttemptBound b ddSize x t.ddRd) fast) (b₁ b₂ : Build) :
    (logBCall ten x bits W quick).result o fast b₁ = (logBCall ten x bits W quick).result o fast b₂ := by
  have kernel : t.dbl = true → ∀ b, KernelResult (b.logBValue ten size.N (t.rd.double b x)) (logBAttemptBound b size x t.rd)
      (log x / lnB ten) := fun hb b => logB_kernel b size x₃ x₄ (t.hdbl hb).2
  obtain ⟨l₁, l₂, -⟩ := lnB_range ten
  have lp : 0 < lnB ten := by linarith
  have size₁ : bits.size ≤ 11 := Nat.size_le.2 (by omega)
  have size₀ : bits < 2 ^ bits.size := Nat.lt_size_self bits
  have holds : ∀ V, 16 ≤ V → V ≤ 4 * W → (logBCore ten bits x V).Holds (log x / lnB ten) := fun V h h' =>
    logBCore_holds ten h (by omega) hb hx x₁ x₂
  have top : ∀ V ∈ precisions W 0, V ≤ 4 * W := fun V h => by unfold precisions at h; simp at h; omega
  refine one_input_at t (by simp) kernel (fun hb b full => ddLogB_result b ddSize x₃ x₄ (t.hdd hb).2.1 full)
    (fun r h => ?_) (fun s h j hj => ?_) (fun hz => ?_) hf b₁ b₂
  · -- a power of B
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (show (logBExact ten x).map (fun k : ℤ => (k : ℚ)) = some r from h)
    change log x / lnB ten = ((k : ℚ) : ℝ)
    have e := logBExact_eq hk
    rw [Rat.cast_intCast, e, mul_div_cancel_right₀ _ lp.ne']
  · simp only [logBCall, steps, List.mem_map] at h
    obtain ⟨V, hV, rfl⟩ := h
    refine o.settle_sound ?_ (holds V (mem_precisions hW hV) (top V hV)) hj
    exact hq V
  · refine ⟨_, List.mem_map.2 ⟨4 * W, by unfold precisions; simp, rfl⟩, rfl, ?_⟩
    have h1 : x ≠ 1 := fun h => by
      change (logBExact ten x).map (fun k : ℤ => (k : ℚ)) = none at hz
      rw [h, logBExact_one] at hz
      cases hz
    have er := logExact_error hx x₁ x₂ (4 * W + 10 + bits.size)
    set a := logBCore ten bits x (4 * W) with ha
    have sc : a.scale = ((4 * W + 10 + bits.size : ℕ) : ℤ) := rfl
    have ae : a.error = 2 * (logExact (4 * W + 10 + bits.size) x).2 + 2 + bits := rfl
    have f₀ : 0 ≤ o.factor := by unfold Out.factor; positivity
    have δ : 2 * (a.error : ℝ) * 2 ^ (-a.scale) ≤ 78 * 2 ^ (-((4 * W + 10 : ℕ) : ℤ)) := by
      have : 2 * a.error ≤ 78 * 2 ^ bits.size := by omega
      have : 2 * (a.error : ℝ) ≤ 78 * 2 ^ bits.size := by exact_mod_cast this
      have split : (2 : ℝ) ^ (-a.scale) * 2 ^ bits.size = 2 ^ (-((4 * W + 10 : ℕ) : ℤ)) := by
        rw [sc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      calc _ ≤ 78 * 2 ^ bits.size * (2 : ℝ) ^ (-a.scale) := by gcongr
        _ = _ := by rw [← split]; ring
    refine resolves_far t kernel (holds (4 * W) (by omega) le_rfl) (show a.error ≠ 2 ^ 64 - 1 by rw [ae]; omega) ?_ (fun hb => ?_)
    · calc _ ≤ 78 * (2 : ℝ) ^ (-((4 * W + 10 : ℕ) : ℤ)) * 2 ^ ((W : ℤ) - 9) := by gcongr
        _ = 78 * (2 : ℝ) ^ (-((4 * W + 10 : ℕ) : ℤ) + ((W : ℤ) - 9)) := by rw [zpow_add₀ (by norm_num)]; ring
        _ ≤ 78 * (2 : ℝ) ^ (-67 : ℤ) := by gcongr <;> [norm_num; omega]
        _ ≤ _ := by norm_num
    · have far := log_far hx h1 (hd hb)
      rw [abs_div, abs_of_pos lp, lt_div_iff₀ lp]
      calc _ ≤ 78 * (2 : ℝ) ^ (-((4 * W + 10 : ℕ) : ℤ)) * 2.3026 := by gcongr
        _ ≤ 78 * (2 : ℝ) ^ (-74 : ℤ) * 2.3026 := by gcongr <;> [norm_num; omega]
        _ < 1 / 2 ^ 65 := by norm_num
        _ ≤ _ := far

end Libq
