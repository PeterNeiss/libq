module

public import Libq.PowDouble
public import Libq.DDTables

/-!
# pow_base on the double tier

`pow_k::pow_ln` (include/q/math/detail/fp.hpp): Base^x = e^(x·ln Base), with ln Base as a constant pair of doubles.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- `ln_base`: the logarithm of the base, from the integer path at 136 bits. -/
def lnBaseQ (B : ℕ) : ℤ :=
  let e := B.size - 1
  let e := if Nat.sqrt (2 * 2 ^ 272) < B * 2 ^ 136 / 2 ^ e then e + 1 else e
  logSeries 136 ((B * 2 ^ 136 / 2 ^ e : ℕ) : ℤ) + e * ln2Q 136
def lnBase (B : ℕ) : DD α := b.ofFixed (lnBaseQ B) 136

def powBaseValue (N : ℕ) (L : DD α) (x : α) : α := let y := b.pairExponent 58 L x; b.expValueLo N y.1 y.2
/-- What `fp_attempt_pow_base` adds to the bound for an inexact input. -/
def powBaseInput (re bound v y : α) : α := if re = 0 then bound else b.rnd (bound + b.prod 59 (b.rnd (v * re)) |y|)
end Machine

/-! ## ln Base -/

set_option exponentiation.threshold 300 in
theorem lnBase_near (b : Build) {B : ℕ} (h₂ : 2 ≤ B) (h : B < 2 ^ 64) :
    (b.lnBase B).Ok ∧ |(b.lnBase B).val - log B| ≤ 3 * U ^ 2 * |log B| := by
  have B₀ : B ≠ 0 := by omega
  have B₁ : (2 : ℝ) ≤ B := by exact_mod_cast h₂
  have l₁ := log_two_gt_d9
  have L₀ : 0.69 ≤ log B := by
    have := log_le_log (by norm_num) B₁; linarith
  obtain ⟨n, hn⟩ : ∃ n, B.size = n + 1 := ⟨B.size - 1, by have := Nat.size_pos.2 (by omega : 0 < B); omega⟩
  have n₁ : 2 ^ n ≤ B := Nat.lt_size.1 (by omega)
  have n₂ : B < 2 ^ (n + 1) := Nat.lt_size_self B |>.trans_le (by rw [hn])
  have n₃ : n < 64 := by
    by_contra hc
    have : 2 ^ 64 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- the mantissa
  have near : |((Machine.lnBaseQ B : ℤ) : ℝ) - log B * 2 ^ 136| ≤ 80 := by
    unfold Machine.lnBaseQ
    dsimp only
    rw [hn, Nat.add_sub_cancel]
    have r₁ : (2 : ℝ) ^ n ≤ B := by exact_mod_cast n₁
    have r₂ : (B : ℝ) < 2 ^ n * 2 := by rw [← pow_succ]; exact_mod_cast n₂
    have key : ∀ e : ℕ, e ≤ 64 → 0.7071 ≤ (B : ℝ) / 2 ^ e → (B : ℝ) / 2 ^ e ≤ 1.41422 →
        |((logSeries 136 ((B * 2 ^ 136 / 2 ^ e : ℕ) : ℤ) + (e : ℤ) * ln2Q 136 : ℤ) : ℝ) - log B * 2 ^ 136| ≤ 80 := fun e he h₁ h₂ => by
      have p : (0 : ℝ) < 2 ^ e := by positivity
      have m : |(((B * 2 ^ 136 / 2 ^ e : ℕ) : ℤ) : ℝ) - B / 2 ^ e * 2 ^ 136| ≤ 1 := by
        have f₁ := Nat.div_mul_le_self (B * 2 ^ 136) (2 ^ e)
        have f₂ := Nat.lt_div_mul_add (a := B * 2 ^ 136) (b := 2 ^ e) (by positivity)
        have f₁' : ((B * 2 ^ 136 / 2 ^ e : ℕ) : ℝ) * 2 ^ e ≤ B * 2 ^ 136 := by exact_mod_cast f₁
        have f₂' : (B : ℝ) * 2 ^ 136 < ((B * 2 ^ 136 / 2 ^ e : ℕ) : ℝ) * 2 ^ e + 2 ^ e := by exact_mod_cast f₂
        have e' : (B : ℝ) / 2 ^ e * 2 ^ 136 = B * 2 ^ 136 / 2 ^ e := by ring
        rw [Int.cast_natCast, e', abs_le]
        constructor
        · rw [neg_le_sub_iff_le_add, div_le_iff₀ p]; linarith
        · rw [sub_le_iff_le_add]
          have : ((B * 2 ^ 136 / 2 ^ e : ℕ) : ℝ) ≤ B * 2 ^ 136 / 2 ^ e := by rw [le_div_iff₀ p]; exact f₁'
          linarith
      have s := logSeries_err (S := 136) (by norm_num) (by norm_num) h₁ h₂ m
      have t := ln2Q_err (W := 136) (by norm_num)
      have ex : log B = log (B / 2 ^ e) + e * log 2 := by
        rw [log_div (by positivity) p.ne', log_pow]; ring
      have e₁ : (e : ℝ) ≤ 64 := by exact_mod_cast he
      calc _ = |((logSeries 136 ((B * 2 ^ 136 / 2 ^ e : ℕ) : ℤ) : ℝ) - log (B / 2 ^ e) * 2 ^ 136)
              + e * (ln2Q 136 - log 2 * 2 ^ 136)| := by rw [ex]; push_cast; congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 12 + 64 * 1 := by
          refine add_le_add s ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (e : ℝ))]
          gcongr
        _ ≤ _ := by norm_num
    have pn : (0 : ℝ) < 2 ^ n := by positivity
    have q₁ : (1 : ℝ) ≤ B / 2 ^ n := by rw [le_div_iff₀ pn, one_mul]; exact r₁
    have q₂ : (B : ℝ) / 2 ^ n < 2 := by rw [div_lt_iff₀ pn, mul_comm]; exact r₂
    have s₁ : Nat.sqrt (2 * 2 ^ 272) ^ 2 ≤ 2 * (2 ^ 136) ^ 2 := by rw [← pow_mul]; exact Nat.sqrt_le' _
    have s₂ : 2 * (2 ^ 136) ^ 2 < (Nat.sqrt (2 * 2 ^ 272) + 1) ^ 2 := by rw [← pow_mul]; exact Nat.lt_succ_sqrt' _
    set s := Nat.sqrt (2 * 2 ^ 272)
    have f₁ := Nat.div_mul_le_self (B * 2 ^ 136) (2 ^ n)
    have f₂ := Nat.lt_div_mul_add (a := B * 2 ^ 136) (b := 2 ^ n) (by positivity)
    have f₁' : ((B * 2 ^ 136 / 2 ^ n : ℕ) : ℝ) ≤ B / 2 ^ n * 2 ^ 136 := by
      have : ((B * 2 ^ 136 / 2 ^ n : ℕ) : ℝ) * 2 ^ n ≤ B * 2 ^ 136 := by exact_mod_cast f₁
      rw [div_mul_eq_mul_div, le_div_iff₀ pn]; exact this
    have f₂' : (B : ℝ) / 2 ^ n * 2 ^ 136 < ((B * 2 ^ 136 / 2 ^ n : ℕ) : ℝ) + 1 := by
      have : (B : ℝ) * 2 ^ 136 < ((B * 2 ^ 136 / 2 ^ n : ℕ) : ℝ) * 2 ^ n + 2 ^ n := by exact_mod_cast f₂
      rw [div_mul_eq_mul_div, div_lt_iff₀ pn]; linarith
    have s₁' : (s : ℝ) ^ 2 ≤ 2 * (2 ^ 136) ^ 2 := by exact_mod_cast s₁
    have s₂' : 2 * (2 ^ 136) ^ 2 < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast s₂
    split_ifs with hc
    · have hc' : (s : ℝ) + 1 ≤ ((B * 2 ^ 136 / 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hc
      have : 1.4142 ≤ (B : ℝ) / 2 ^ n := by
        by_contra h
        push Not at h
        have a : (s : ℝ) + 1 ≤ 1.4142 * 2 ^ 136 := (hc'.trans f₁').trans (by gcongr)
        have : ((s : ℝ) + 1) ^ 2 ≤ (1.4142 * 2 ^ 136) ^ 2 := by gcongr
        norm_num at this s₂'; linarith
      have e : (B : ℝ) / 2 ^ (n + 1) = B / 2 ^ n / 2 := by rw [pow_succ]; field_simp
      have := key (n + 1) (by omega) (by rw [e]; linarith) (by rw [e]; linarith)
      exact this
    · have hc' : ((B * 2 ^ 136 / 2 ^ n : ℕ) : ℝ) ≤ s := by exact_mod_cast not_lt.1 hc
      refine key n n₃.le (by linarith) ?_
      by_contra h
      push Not at h
      have a : 1.41422 * 2 ^ 136 - 1 ≤ (s : ℝ) := by
        have : 1.41422 * 2 ^ 136 ≤ (B : ℝ) / 2 ^ n * 2 ^ 136 := by gcongr
        linarith
      have : (1.41422 * 2 ^ 136 - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by gcongr
      norm_num at this s₁'; linarith
  obtain ⟨h₁, h₂⟩ := ofFixed_err b (Machine.lnBaseQ B) (S := 136) (by norm_num)
  refine ⟨h₁, ?_⟩
  have e : |((Machine.lnBaseQ B : ℤ) : ℝ) / 2 ^ 136 - log B| ≤ 80 / 2 ^ 136 := by
    have : ((Machine.lnBaseQ B : ℤ) : ℝ) / 2 ^ 136 - log B = (((Machine.lnBaseQ B : ℤ) : ℝ) - log B * 2 ^ 136) / 2 ^ 136 := by
      field_simp
    rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 136)]
    gcongr
  have a := abs_sub_abs_le_abs_sub (((Machine.lnBaseQ B : ℤ) : ℝ) / 2 ^ 136) (log B)
  have t := abs_sub_le (b.lnBase B).val (((Machine.lnBaseQ B : ℤ) : ℝ) / 2 ^ 136) (log B)
  change |(b.lnBase B).val - _| ≤ _ at h₂
  have L := abs_of_pos (by linarith : 0 < log B)
  rw [L] at a ⊢
  rw [U_val]; norm_num at h₂ e a t ⊢; linarith

/-! ## exp of a pair past the doubles' range -/

/-- The value of a pair up to 2^16 against its power of 2. -/
theorem expValueLo_wide (b : Build) {N : ℕ} (h₁ : 4 ≤ N) (h₂ : N ≤ 13) {x lo : ℝ} (hx : IsDouble x) (hx' : |x| ≤ 65536)
    (hl : |lo| ≤ 1 / 10 ^ 6) : |x - b.expQuotient x * log 2| ≤ 0.34659 ∧ 0 ≤ b.expValueLo N x lo
      ∧ 0.7 * 2 ^ b.expQuotient x - η ≤ b.expValueLo N x lo ∧ b.expValueLo N x lo ≤ 1.42 * 2 ^ b.expQuotient x + η := by
  obtain ⟨r₁, r₂, -⟩ := expRest_wide b hx hx'
  obtain ⟨f₁, -, f₃⟩ := expRel_facts h₁ h₂
  obtain ⟨-, -, f₄, -⟩ := expFit_facts h₁ h₂
  have hη := Build.η_le_U
  have hη₀ := η_pos
  have e₁ := b.rnd_err (b.expRest x + lo)
  have e₂ := abs_add_le (b.expRest x) lo
  refine ⟨r₂, ?_⟩
  unfold Machine.expValueLo
  set r := b.rnd (b.expRest x + lo)
  have rs : |r| ≤ rExp := by
    have : |r| ≤ |b.expRest x + lo| + |r - (b.expRest x + lo)| := by
      calc |r| = |(b.expRest x + lo) + (r - (b.expRest x + lo))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [rExp_val]; rw [U_val] at *; norm_num at *; linarith
  have p := abs_le.1 (expHorner_err b h₁ h₂ rs)
  obtain ⟨g₁, -, g₃⟩ := exp_range rs
  have f₁' : (((hornerBound (expFit N).at (fun _ => 0) rExp 0 N 0).2 : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast f₁
  have f₄' : ((dyadic (expFit N).err : ℚ) : ℝ) ≤ ((1 / 10000 : ℚ) : ℝ) := by exact_mod_cast f₄
  push_cast at f₁' f₄'
  set q := b.horner (fun k => (((expFit N).at k : ℚ) : ℝ)) r N 0
  have s : 1.15 * ((dyadic (expFit N).err : ℚ) : ℝ) * exp r ≤ 1.15 * (1 / 10000) * 1.4144 := by gcongr
  have q₁ : 0.706 ≤ q := by linarith [p.1]
  have q₂ : q ≤ 1.416 := by linarith [p.2]
  have P : (0 : ℝ) < 2 ^ b.expQuotient x := by positivity
  have a := abs_le.1 (b.rnd_err (q * 2 ^ b.expQuotient x))
  rw [abs_of_pos (by positivity)] at a
  have l₁ : 0.706 * (2 : ℝ) ^ b.expQuotient x ≤ q * 2 ^ b.expQuotient x := by gcongr
  have l₂ : q * (2 : ℝ) ^ b.expQuotient x ≤ 1.416 * 2 ^ b.expQuotient x := by gcongr
  rw [U_val] at a
  exact ⟨b.rnd_nonneg (by positivity), by linarith [a.1], by linarith [a.2]⟩

/-! ## The kernel -/

/-- The size of `pow_k::pow_ln` at the output's target, and its constant. -/
structure PowBaseSize where
  N : ℕ
  ERel : ℝ
  hN : 4 ≤ N ∧ N ≤ 13
  hE : ((expRelLo N : ℚ) : ℝ) ≤ 1.001 * ERel

theorem powBaseInput_ge (b : Build) {re B v y : ℝ} (dB : IsDouble B) (r₀ : 0 ≤ re) (hv : 0 ≤ v) (hB' : 1000000000 * η ≤ B)
    (hy : |y| ≤ 50000) : B ≤ b.powBaseInput re B v y ∧ 0.999 * (B + re * |y| * v) ≤ b.powBaseInput re B v y := by
  have hη := η_pos
  have hU := U_val
  have y₀ := abs_nonneg y
  unfold Machine.powBaseInput
  split_ifs with h
  · rw [h, zero_mul, zero_mul, add_zero]; exact ⟨le_rfl, by linarith⟩
  have pos : ∀ {n x y}, 0 ≤ x → 0 ≤ y → 0 ≤ b.prod n x y := fun {n x y} hx hy => by
    unfold Machine.prod; split_ifs
    · positivity
    · exact b.rnd_nonneg (by positivity)
  have vr : 0 ≤ v * re := by positivity
  have a₁ := rnd_ge b vr
  have k₀ := b.rnd_nonneg vr
  set K := b.rnd (v * re)
  have a₂ := prod_ge b 59 k₀ y₀
  have p₀ := pos (n := 59) k₀ y₀
  have K₁ : (v * re * (1 - U) - η) * |y| ≤ K * |y| := by gcongr
  have ηy : η * |y| ≤ η * 50000 := by gcongr
  have vry : 0 ≤ v * re * |y| := by positivity
  have B₀ : 0 ≤ B := by linarith
  have a₃ := rnd_ge b (add_nonneg B₀ p₀)
  constructor
  · calc B = b.rnd B := (b.rnd_eq dB).symm
      _ ≤ _ := b.rnd_mono (by linarith)
  · rw [hU] at a₂ a₃ K₁; linarith

theorem zpow_small {k : ℤ} (h : k ≤ -1074) : (2 : ℝ) ^ k ≤ 1 / 2 ^ 200 * 2 ^ (-500 : ℤ) := by
  have e : (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) := by rw [zpow_neg, one_div]; rfl
  rw [e, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

set_option maxHeartbeats 1000000 in
/-- **The kernel of pow_base keeps its bound**, at the double `x'` read for `x`, unless the result is past 2^1000. -/
theorem powBase_kernel (b : Build) (size : PowBaseSize) {L : DD ℝ} (o : L.Ok) {ℓ : ℝ} (ℓ₀ : 0 ≤ ℓ) (ℓ₁ : ℓ ≤ 45)
    (lB : |L.val - ℓ| ≤ 3 * U ^ 2 * |ℓ|) {x x' re : ℝ} (he : |x' - x| ≤ re * |x'|) (r₀ : 0 ≤ re) (r₁ : re ≤ 1 / 2 ^ 50)
    (hx : |x'| ≤ 1001) :
    KernelResult (b.powBaseValue size.N L x')
      (b.powBaseInput re (b.powBound size.ERel (1 / 2 ^ 100) (b.powBaseValue size.N L x') (b.pairExponent 58 L x').1)
        (b.powBaseValue size.N L x') (b.pairExponent 58 L x').1) (exp (x * ℓ))
    ∨ 2 ^ (1000 : ℤ) ≤ b.powBaseValue size.N L x' ∧ IsDouble (b.powBaseValue size.N L x')
      ∧ 2 ^ (-500 : ℤ) ≤ b.powBaseInput re (b.powBound size.ERel (1 / 2 ^ 100) (b.powBaseValue size.N L x')
        (b.pairExponent 58 L x').1) (b.powBaseValue size.N L x') (b.pairExponent 58 L x').1
      ∧ U * |b.powBaseValue size.N L x'| ≤ b.powBaseInput re (b.powBound size.ERel (1 / 2 ^ 100)
        (b.powBaseValue size.N L x') (b.pairExponent 58 L x').1) (b.powBaseValue size.N L x') (b.pairExponent 58 L x').1 := by
  obtain ⟨N, R, ⟨n₁, n₂⟩, hR⟩ := size
  dsimp only at *
  have hU := U_val
  have hη := η_pos
  have ηU := Build.η_le_U
  have U₀ := U_pos
  obtain ⟨lo₁, near⟩ := pairExponent_err b 58 (e := x') o (R := 3 * U ^ 2) (by positivity) (by rw [hU]; norm_num)
    (lB.trans (by linarith))
  have yd : IsDouble (b.pairExponent 58 L x').1 := b.rnd_double _
  unfold Machine.powBaseValue
  dsimp only
  set w := b.pairExponent 58 L x'
  set T := x * ℓ
  have Z₁ : |x' * ℓ| ≤ |x'| * 45 := by rw [abs_mul, abs_of_nonneg ℓ₀]; gcongr
  have y₀ := abs_nonneg w.1
  have X₀ := abs_nonneg x'
  -- the exponent against the exact one
  have xl : |x' * ℓ - T| ≤ re * |x' * ℓ| := by
    rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]; gcongr
  set Z := x' * ℓ
  have η₁ : η ≤ 1 / 2 ^ 250 := by
    have e : (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) := by rw [zpow_neg, one_div]; rfl
    rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ηX : η * |x'| ≤ η * 1001 := by gcongr
  have wZ : |w.1 - Z| ≤ 0.00001 * |w.1| + 1 / 2 ^ 210 := by
    calc |w.1 - Z| = |(w.1 + w.2 - Z) - w.2| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by rw [hU] at lo₁ near; norm_num at lo₁ near η₁ ⊢; linarith
  have wy : |w.1| ≤ 1.0001 * |Z| + 1 / 2 ^ 200 ∧ |Z| ≤ 1.0001 * |w.1| + 1 / 2 ^ 200 := by
    have t := abs_le.1 (abs_abs_sub_abs_le_abs_sub w.1 Z)
    norm_num at wZ ⊢
    constructor <;> linarith [t.1, t.2, abs_nonneg Z]
  have w₁ : |w.1| ≤ 50000 := by have := wy.1; norm_num at this ⊢; linarith
  have lo₂ : |w.2| ≤ 1 / 10 ^ 6 := lo₁.trans (by rw [hU]; norm_num at η₁ ⊢; linarith)
  have reZ : re * |Z| ≤ 1.0001 * (re * |w.1|) + 1 / 2 ^ 200 := by
    calc re * |Z| ≤ re * (1.0001 * |w.1| + 1 / 2 ^ 200) := by gcongr; exact wy.2
      _ = 1.0001 * (re * |w.1|) + re * (1 / 2 ^ 200) := by ring
      _ ≤ 1.0001 * (re * |w.1|) + 1 * (1 / 2 ^ 200) := by gcongr; exact r₁.trans (by norm_num)
      _ = _ := by rw [one_mul]
  have rw₀ : 0 ≤ re * |w.1| := by positivity
  have R₁ : 1.4 * U ≤ R := by
    have h : ((3 / 2 * u : ℚ) : ℝ) ≤ ((expRel N : ℚ) : ℝ) := by exact_mod_cast (expRel_facts n₁ n₂).2.1
    have h' : ((expRel N : ℚ) : ℝ) ≤ ((expRelLo N : ℚ) : ℝ) := by
      have : expRel N ≤ expRelLo N := by unfold expRelLo u rExp; norm_num
      exact_mod_cast this
    rw [Rat.cast_mul, u_cast] at h; push_cast at h
    linarith
  set v := b.expValueLo N w.1 w.2 with hv
  have vd : IsDouble v := b.rnd_double _
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  have YT : |w.1 + w.2 - T| ≤ 1.1813 * (1 / 2 ^ 100 * |w.1|) + 1.0012 * (re * |w.1|) + 1 / 2 ^ 100 := by
    calc _ = |(w.1 + w.2 - Z) + (Z - T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [hU] at near; norm_num at near η₁ reZ ⊢; linarith
  by_cases small : |w.1| ≤ 746
  · -- within the doubles' range
    left
    obtain ⟨a₁, v₀, a₃⟩ := expValueLo_err b n₁ n₂ (lo := w.2) yd small lo₂
    rw [← hv] at a₁ v₀ a₃
    have R₀ : 0 ≤ R := le_trans (by positivity) R₁
    have v₁ : |v - exp (w.1 + w.2)| ≤ 1.162 * (R * v) + 4 * η := by
      refine a₁.trans ?_
      have : ((expRelLo N : ℚ) : ℝ) * v ≤ 1.001 * R * v := by gcongr
      have : 0 ≤ R * v := by positivity
      linarith
    obtain ⟨g₁, g₂⟩ := powBound_ge b (y := w.1) (Q := 1 / 2 ^ 100) R₁ (by positivity) v₀
    obtain ⟨g₃, g₄⟩ := powBaseInput_ge b (v := v) (y := w.1) (B := b.powBound R (1 / 2 ^ 100) v w.1) (b.rnd_double _) r₀ v₀
      (tiny_η'.trans g₁) (small.trans (by norm_num))
    have Iv : 0 ≤ re * |w.1| * v := by positivity
    have Rv : 0 ≤ R * v := by positivity
    have Qv : 0 ≤ 1 / 2 ^ 100 * |w.1| * v := by positivity
    have rey : re * |w.1| ≤ 1 / 2 ^ 50 * 746 := by gcongr
    exact pow_result vd v₀ v₁ a₃ R₁ (by positivity) rw₀ YT (by norm_num at rey ⊢; linarith) (g₁.trans g₃) (by linarith)
  obtain ⟨k₁, v₀, v₁, v₂⟩ := expValueLo_wide b n₁ n₂ yd (w₁.trans (by norm_num)) lo₂
  rw [← hv] at v₀ v₁ v₂
  obtain ⟨k₂, k₃⟩ := abs_le.1 k₁
  rcases le_total 0 w.1 with sg | sg
  · -- past it
    right
    rw [abs_of_nonneg sg] at small
    have k₄ : (1000 : ℤ) + 2 ≤ b.expQuotient w.1 := by
      by_contra hc
      have : (b.expQuotient w.1 : ℝ) ≤ 1001 := by exact_mod_cast (by omega : b.expQuotient w.1 ≤ 1001)
      nlinarith
    have : (2 : ℝ) ^ ((1000 : ℤ) + 2) ≤ 2 ^ b.expQuotient w.1 := zpow_le_zpow_right₀ (by norm_num) k₄
    rw [zpow_add₀ (by norm_num)] at this
    have one : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have η₂ : η ≤ 1 := by norm_num at η₁ ⊢; linarith
    have four : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
    rw [four] at this
    obtain ⟨g₁, g₂⟩ := powBound_ge b (y := w.1) (Q := 1 / 2 ^ 100) R₁ (by positivity) v₀
    obtain ⟨g₃, -⟩ := powBaseInput_ge b (v := v) (y := w.1) (B := b.powBound R (1 / 2 ^ 100) v w.1) (b.rnd_double _) r₀ v₀
      (tiny_η'.trans g₁) w₁
    have Rv : 1.4 * (U * v) ≤ R * v := by rw [← mul_assoc]; gcongr
    have Uv : 0 ≤ U * v := by positivity
    have Qv : 0 ≤ 1 / 2 ^ 100 * |w.1| * v := by positivity
    refine ⟨?_, vd, g₁.trans g₃, by rw [abs_of_nonneg v₀]; linarith⟩
    generalize (2 : ℝ) ^ (1000 : ℤ) = H at *
    linarith
  · -- below it: all are far below the bound's least
    left
    rw [abs_of_nonpos sg] at small
    have k₄ : b.expQuotient w.1 ≤ -1074 := by
      by_contra hc
      have : (-1073 : ℝ) ≤ b.expQuotient w.1 := by exact_mod_cast (by omega : -1073 ≤ b.expQuotient w.1)
      nlinarith
    have s₁ := zpow_small k₄
    have P : (0 : ℝ) < 2 ^ b.expQuotient w.1 := by positivity
    have k₅ : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    obtain ⟨g₁, -⟩ := powBound_ge b (y := w.1) (Q := 1 / 2 ^ 100) R₁ (by positivity) v₀
    obtain ⟨g₃, -⟩ := powBaseInput_ge b (v := v) (y := w.1) (B := b.powBound R (1 / 2 ^ 100) v w.1) (b.rnd_double _) r₀ v₀
      (tiny_η'.trans g₁) w₁
    have g := g₁.trans g₃
    have rey : re * |w.1| ≤ 1 / 2 ^ 50 * 50000 := by gcongr
    have T₁ : exp T ≤ 2 ^ (-1074 : ℤ) := by
      rw [← exp_int_mul_log_two]
      refine exp_le_exp.2 ?_
      have a := abs_le.1 YT
      have c := abs_le.1 lo₂
      push_cast
      norm_num at rey w₁ a c
      linarith [a.1, c.1]
    have T₂ := T₁.trans (zpow_small le_rfl)
    have T₀ := exp_pos T
    have tη := tiny_η'
    refine ⟨vd, g, ?_, ?_⟩ <;> generalize b.powBaseInput re (b.powBound R (1 / 2 ^ 100) v w.1) v w.1 = B at * <;>
      generalize (2 : ℝ) ^ (-500 : ℤ) = t at * <;> norm_num at s₁ T₂
    · rw [abs_of_nonneg v₀, hU]; linarith
    · rw [abs_le]; constructor <;> linarith

end Libq
