module

public import Libq.AsinCall
public import Libq.TanCall

/-!
# The integer cores of angles with a factor of π

`units/math.hpp`: an angle x·(n/d)·π (a unit with a factor of π: °, a turn) is t = ±x·n/d half turns, a fraction
num/den of the input as the code holds it. sin, cos and tan reduce it exactly by k = round(2t) quarter turns, so only
r = π·(2t − k)/2 with |r| ≤ π/4 is approximated, by the series of `trig_core`. `value_cast` across π multiplies or
divides by π at enough bits.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The series at a reduced angle -/

/-- The series of `trig_core` at r for the quadrant q mod 4: sin for an even q, cos for an odd one, negated past 2. -/
def trigSeries (S : ℕ) (r q : ℤ) : Approx :=
  let z := truncDiv (r * r) (2 ^ S)
  let v := if q % 2 = 1 then seriesQ (fun k => (2 * k).factorial) z S (seriesTerms (4 / 5) 2 S) 0
    else truncDiv (seriesQ (fun k => (2 * k + 1).factorial) z S (seriesTerms (4 / 5) 3 S) 0 * r) (2 ^ S)
  ⟨if 2 ≤ q then -v else v, S, if q % 2 = 1 then 20 else 18⟩

/-- **The series** at r within 0.6 units of ρ·2^S, |ρ| ≤ 0.786, for the quadrant n: sin(ρ + n·π/2) within 18 or 20. -/
theorem trigSeries_holds {S : ℕ} (hS : 26 ≤ S) {r : ℤ} {ρ : ℝ} (h₁ : |ρ| ≤ 0.786) (h₂ : |(r : ℝ) - ρ * 2 ^ S| ≤ 0.6)
    (n : ℤ) : (trigSeries S r (n % 4)).Holds (sin (ρ + n * (π / 2))) := by
  unfold trigSeries Approx.Holds
  dsimp only
  rw [sin_quadrant]
  rw [show (2 : ℝ) ^ ((S : ℕ) : ℤ) = 2 ^ S from zpow_natCast _ _]
  have s₁ : (67108864 : ℝ) ≤ 2 ^ S := by
    calc (67108864 : ℝ) = 2 ^ 26 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₀ : (0 : ℝ) < 2 ^ S := by linarith
  set R : ℝ := r / 2 ^ S with hR
  have rR : (r : ℝ) = R * 2 ^ S := by rw [hR]; field_simp
  have Rρ : |R - ρ| * 2 ^ S ≤ 0.6 := by
    have : |R - ρ| * 2 ^ S = |(r : ℝ) - ρ * 2 ^ S| := by
      rw [← abs_of_pos s₀, ← abs_mul, abs_of_pos s₀, sub_mul, ← rR]
    rw [this]; exact h₂
  have R₁ : |R| ≤ 0.787 := by
    have : |R - ρ| ≤ 0.001 := by
      by_contra hc
      push Not at hc
      nlinarith
    calc |R| = |(R - ρ) + ρ| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have y₀ : 0 ≤ R ^ 2 := sq_nonneg R
  have y₁ : R ^ 2 ≤ 0.63 := by
    rw [← sq_abs]
    calc |R| ^ 2 ≤ 0.787 ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨z₀, -⟩ := truncDiv_nonneg (mul_self_nonneg r) (d := 2 ^ S) (by positivity)
  have z₁ : |(truncDiv (r * r) (2 ^ S) : ℝ) - R ^ 2 * 2 ^ S| ≤ 1 := by
    have h := truncDiv_err (r * r) (d := 2 ^ S) (by positivity)
    push_cast at h
    rw [rR] at h
    rwa [show R * 2 ^ S * (R * 2 ^ S) / 2 ^ S = R ^ 2 * 2 ^ S by field_simp] at h
  set z := truncDiv (r * r) (2 ^ S)
  have omitted : ∀ off n, lastTerm (4 / 5) off S n → |R| ^ (2 * n + off) / (2 * n + off).factorial * 2 ^ S ≤ 1 / 8 :=
    fun off n h => by
      have h' : ((4 / 5 : ℝ)) ^ (2 * n + off) / (2 * n + off).factorial < 1 / 2 ^ (S + 3) := by
        have : (((4 / 5 : ℚ) ^ (2 * n + off) / (2 * n + off).factorial : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) :=
          Rat.cast_lt.2 (of_half h)
        push_cast at this; exact this
      calc _ ≤ (4 / 5 : ℝ) ^ (2 * n + off) / (2 * n + off).factorial * 2 ^ S := by gcongr; linarith
        _ ≤ 1 / 2 ^ (S + 3) * 2 ^ S := by gcongr
        _ = 1 / 8 := by rw [pow_add]; field_simp; norm_num
  have cosCase : |cos ρ * 2 ^ S - (seriesQ (fun k => (2 * k).factorial) z S (seriesTerms (4 / 5) 2 S) 0 : ℝ)| ≤ 20 := by
    have h := seriesQ_err (den := fun k => (2 * k).factorial) (fun _ => Nat.factorial_pos _)
      (fun a b h => Nat.factorial_le (by omega)) (by omega) z₀ y₀ y₁ z₁ (seriesTerms (4 / 5) 2 S) 0
    have o := omitted 2 _ (seriesTerms_spec (by norm_num) (by norm_num) le_rfl S)
    generalize seriesTerms (4 / 5) 2 S = n at *
    have eq : altSum (fun k => (2 * k).factorial) (R ^ 2) n 0 = cosSum (n + 1) R := by
      rw [altSum_eq, cosSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zero_add, pow_mul]
    have t := cos_sub_cosSum n R
    have t' : |cos R - cosSum (n + 1) R| * 2 ^ S ≤ 1 / 8 := le_trans (by gcongr) o
    have l : |cos ρ - cos R| * 2 ^ S ≤ 0.6 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ s₀.le) Rρ
      rw [abs_sub_comm R]; exact abs_cos_sub_cos_le ρ R
    rw [eq] at h
    generalize (seriesQ _ z S n 0 : ℝ) = p at *
    calc |cos ρ * 2 ^ S - p| = |(cos ρ - cos R) * 2 ^ S + (cos R - cosSum (n + 1) R) * 2 ^ S
          - (p - cosSum (n + 1) R * 2 ^ S)| := by congr 1; ring
      _ ≤ |(cos ρ - cos R) * 2 ^ S| + |(cos R - cosSum (n + 1) R) * 2 ^ S| + |p - cosSum (n + 1) R * 2 ^ S| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_pos s₀]; linarith
  have sinCase : |sin ρ * 2 ^ S
      - (truncDiv (seriesQ (fun k => (2 * k + 1).factorial) z S (seriesTerms (4 / 5) 3 S) 0 * r) (2 ^ S) : ℝ)| ≤ 18 := by
    have h := seriesQ_err (den := fun k => (2 * k + 1).factorial) (fun _ => Nat.factorial_pos _)
      (fun a b h => Nat.factorial_le (by omega)) (by omega) z₀ y₀ y₁ z₁ (seriesTerms (4 / 5) 3 S) 0
    have o := omitted 3 _ (seriesTerms_spec (by norm_num) (by norm_num) (by norm_num) S)
    generalize seriesTerms (4 / 5) 3 S = n at *
    have eq : altSum (fun k => (2 * k + 1).factorial) (R ^ 2) n 0 * R = sinSum (n + 1) R := by
      rw [altSum_eq, sinSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zero_add, ← pow_mul, pow_succ]; ring
    have t := sin_sub_sinSum n R
    have t' : |sin R - sinSum (n + 1) R| * 2 ^ S ≤ 1 / 8 := le_trans (by gcongr) o
    have l : |sin ρ - sin R| * 2 ^ S ≤ 0.6 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ s₀.le) Rρ
      rw [abs_sub_comm R]; exact abs_sin_sub_sin_le ρ R
    have d := truncDiv_err (seriesQ (fun k => (2 * k + 1).factorial) z S n 0 * r) (d := 2 ^ S) (by positivity)
    set v := truncDiv (seriesQ (fun k => (2 * k + 1).factorial) z S n 0 * r) (2 ^ S)
    push_cast at d
    rw [rR] at d
    generalize (seriesQ _ z S n 0 : ℝ) = p at *
    generalize altSum _ (R ^ 2) n 0 = A at *
    rw [show p * (R * 2 ^ S) / 2 ^ S = p * R by field_simp] at d
    have m : |p * R - sinSum (n + 1) R * 2 ^ S| ≤ 7 * 0.787 := by
      rw [← eq, show p * R - A * R * 2 ^ S = (p - A * 2 ^ S) * R by ring, abs_mul]; gcongr
    calc |sin ρ * 2 ^ S - v| = |(sin ρ - sin R) * 2 ^ S + (sin R - sinSum (n + 1) R) * 2 ^ S
          - ((v - p * R) + (p * R - sinSum (n + 1) R * 2 ^ S))| := by congr 1; ring
      _ ≤ |(sin ρ - sin R) * 2 ^ S| + |(sin R - sinSum (n + 1) R) * 2 ^ S|
          + (|v - p * R| + |p * R - sinSum (n + 1) R * 2 ^ S|) :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_pos s₀]; linarith
  by_cases odd : n % 4 % 2 = 1 <;> by_cases half : 2 ≤ n % 4 <;>
    simp only [odd, half, ite_true, ite_false] <;> push_cast
  · rw [neg_mul, ← neg_sub', abs_neg]; exact cosCase
  · exact cosCase
  · rw [neg_mul, ← neg_sub', abs_neg]; exact sinCase
  · exact sinCase

/-! ## The exact reduction -/

/-- `pi_angle::reduced`: t = num/den half turns as k = round(2t) quarter turns, and r = π·(2t − k)/2 at scale S from π
at P bits. -/
def piK (num : ℤ) (den : ℕ) : ℤ := nearDiv (2 * num) den
def piR (num : ℤ) (den S P : ℕ) : ℤ := nearDiv ((2 * num - piK num den * den) * piQ P) (den * 2 ^ (P - S + 1))

theorem piReduce_spec {num : ℤ} {den : ℕ} (hd : 0 < den) {S P : ℕ} (hP : S ≤ P) :
    |2 * (num / den : ℝ) - piK num den| ≤ 1 / 2
      ∧ |(piR num den S P : ℝ) - (π * (num / den) - piK num den * (π / 2)) * 2 ^ S| ≤ 1 / 2 + 1 / 2 ^ (P - S + 2) := by
  have d₀ : (0 : ℝ) < den := by exact_mod_cast hd
  have k₁ : |2 * (num / den : ℝ) - piK num den| ≤ 1 / 2 := by
    have := nearDiv_err (2 * num) hd
    rw [abs_sub_comm]; push_cast at this; rwa [mul_div_assoc] at this
  refine ⟨k₁, ?_⟩
  set k := piK num den
  set A : ℤ := 2 * num - k * den with hA
  have Av : (A : ℝ) = den * (2 * (num / den) - k) := by rw [hA]; push_cast; field_simp
  have Aa : |(A : ℝ)| ≤ den / 2 := by
    rw [Av, abs_mul, abs_of_pos d₀]; nlinarith [abs_nonneg (2 * (num / den : ℝ) - k)]
  set m := P - S + 1 with hm
  have mP : (2 : ℝ) ^ P = 2 ^ S * 2 ^ m / 2 := by
    rw [hm, ← pow_add, show S + (P - S + 1) = P + 1 by omega, pow_succ]; field_simp
  have pq := piQ_err P
  have n := nearDiv_err (A * piQ P) (d := den * 2 ^ m) (by positivity)
  push_cast at n
  have target : (π * (num / den) - k * (π / 2)) * 2 ^ S = A * (π * 2 ^ P) / (den * 2 ^ m) := by
    rw [mP, Av]; field_simp
  rw [target]
  have pr : (piR num den S P : ℝ) = (nearDiv (A * piQ P) (den * 2 ^ m) : ℝ) := rfl
  rw [pr]
  have e : |(A : ℝ) * piQ P / (den * 2 ^ m) - A * (π * 2 ^ P) / (den * 2 ^ m)| ≤ 1 / 2 ^ (P - S + 2) := by
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < den * 2 ^ m)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : |(A : ℝ)| * |(piQ P : ℝ) - π * 2 ^ P| ≤ den / 2 * 1 := mul_le_mul Aa pq (abs_nonneg _) (by positivity)
    rw [show P - S + 2 = m + 1 by omega, pow_succ]
    nlinarith [pow_pos (two_pos (α := ℝ)) m]
  calc _ = |((nearDiv (A * piQ P) (den * 2 ^ m) : ℝ) - A * piQ P / (den * 2 ^ m))
        + ((A : ℝ) * piQ P / (den * 2 ^ m) - A * (π * 2 ^ P) / (den * 2 ^ m))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add n e

/-! ## sin and cos -/

/-- `pi_trig_core::run<W>` of t = num/den half turns: sin, or cos (`cosine`). -/
def piTrigCore (cosine : Bool) (num : ℤ) (den W : ℕ) : Approx :=
  trigSeries (W + 10) (piR num den (W + 10) (W + 14)) ((piK num den + if cosine then 1 else 0) % 4)

/-- sin of π·t, or cos (one quadrant on). -/
noncomputable def piTrigValue (cosine : Bool) (t : ℝ) : ℝ := sin (π * t + (if cosine then 1 else 0) * (π / 2))

theorem piTrigValue_eq (cosine : Bool) (t : ℝ) : piTrigValue cosine t = if cosine then cos (π * t) else sin (π * t) := by
  unfold piTrigValue; cases cosine <;> simp [sin_add_pi_div_two]

/-- **`pi_trig_core`** within its error at every precision. -/
theorem piTrigCore_spec (cosine : Bool) {num : ℤ} {den : ℕ} (hd : 0 < den) {W : ℕ} (hW : 16 ≤ W) :
    CoreSpec (piTrigCore cosine num den W) (piTrigValue cosine (num / den)) W := by
  have π₂ := pi_lt_d4; have π₀ := pi_pos
  obtain ⟨k₁, k₂⟩ := piReduce_spec (num := num) hd (S := W + 10) (P := W + 14) (by omega)
  set k := piK num den
  set ρ := π * (num / den : ℝ) - k * (π / 2) with hρ
  have ρ₁ : |ρ| ≤ 0.786 := by
    rw [hρ, show π * (num / den : ℝ) - k * (π / 2) = π / 2 * (2 * (num / den) - k) by ring, abs_mul,
      abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left k₁ (by positivity : (0 : ℝ) ≤ π / 2)
    linarith
  have r₁ : |(piR num den (W + 10) (W + 14) : ℝ) - ρ * 2 ^ (W + 10)| ≤ 0.6 := by
    refine k₂.trans ?_
    rw [show W + 14 - (W + 10) + 2 = 6 by omega]; norm_num
  have H := trigSeries_holds (by omega) ρ₁ r₁ (k + if cosine then 1 else 0)
  refine ⟨?_, ?_, ?_⟩
  · unfold piTrigCore
    have e' : sin (ρ + ((k + if cosine then 1 else 0 : ℤ) : ℝ) * (π / 2)) = piTrigValue cosine (num / den) := by
      unfold piTrigValue; congr 1; rw [hρ]; split_ifs <;> push_cast <;> ring
    rw [← e']; exact H
  · unfold piTrigCore trigSeries; dsimp only; split_ifs <;> norm_num
  · unfold piTrigCore trigSeries
    dsimp only
    rw [show ((W + 10 : ℕ) : ℤ) = (W + 10 : ℕ) from rfl, zpow_neg, zpow_natCast]
    have : (2 : ℝ) ^ (W + 10) = 2 ^ (W + 4) * 64 := by rw [show W + 10 = W + 4 + 6 by omega, pow_add]; norm_num
    rw [this]
    split_ifs <;> push_cast <;> rw [div_eq_mul_inv] <;> field_simp <;> norm_num

/-! ## value_cast -/

/-- `pi_scale_core::run<W>`: t·π (`up`) or t/π at scale W + 2 within 2 units, for t = num/den and π at
T = S + Bits + 4 bits; the code divides the magnitude and puts the sign back. -/
def piScaleCore (up : Bool) (Bits : ℕ) (num : ℤ) (den W : ℕ) : Approx :=
  let S := W + 2
  let T := S + Bits + 4
  let v := if up then truncDiv (num * piQ T) (den * 2 ^ (T - S)) else truncDiv (num * 2 ^ (S + T)) (den * (piQ T).toNat)
  ⟨v, S, 2⟩

/-- t·π or t/π. -/
noncomputable def piScaleValue (up : Bool) (t : ℝ) : ℝ := if up then t * π else t / π

theorem piQ_pos (T : ℕ) : 0 < piQ T := by
  have := piQ_err T
  have π₁ := pi_gt_three
  have : (3 : ℝ) * 2 ^ T - 1 ≤ piQ T := by
    have := (abs_le.1 (piQ_err T)).1
    have : (3 : ℝ) * 2 ^ T ≤ π * 2 ^ T := by gcongr
    linarith
  have : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  exact_mod_cast (show (0 : ℝ) < piQ T by linarith)

/-- **`pi_scale_core`** within 2 units at scale W + 2 for |t| ≤ 2^Bits: an interval of width 2^-W. -/
theorem piScaleCore_spec (up : Bool) {Bits : ℕ} {num : ℤ} {den : ℕ} (hd : 0 < den)
    (ht : |(num / den : ℝ)| ≤ 2 ^ Bits) (W : ℕ) :
    (piScaleCore up Bits num den W).Holds (piScaleValue up (num / den)) ∧ (piScaleCore up Bits num den W).error ≠ 2 ^ 64 - 1
      ∧ 2 * ((piScaleCore up Bits num den W).error : ℝ) * 2 ^ (-(piScaleCore up Bits num den W).scale) = 1 / 2 ^ W := by
  have π₁ := pi_gt_three; have π₂ := pi_lt_d2
  have d₀ : (0 : ℝ) < den := by exact_mod_cast hd
  set S := W + 2
  set T := S + Bits + 4 with hT
  set t : ℝ := num / den with ht'
  clear_value t
  have pq := piQ_err T
  have p₀ := piQ_pos T
  have T₂ : (2 : ℝ) ^ T = 2 ^ S * 2 ^ Bits * 16 := by rw [hT, pow_add, pow_add]; norm_num
  have tB : |t| * 2 ^ S ≤ 2 ^ Bits * 2 ^ S := by gcongr
  refine ⟨?_, by unfold piScaleCore; norm_num, ?_⟩
  · have key : |((if up then truncDiv (num * piQ T) (den * 2 ^ (T - S))
        else truncDiv (num * 2 ^ (S + T)) (den * (piQ T).toNat) : ℤ) : ℝ) - piScaleValue up t * 2 ^ S| ≤ 2 := by
      unfold piScaleValue
      cases up with
      | true =>
        simp only [ite_true]
        have dv := truncDiv_err (num * piQ T) (d := den * 2 ^ (T - S)) (by positivity)
        push_cast at dv
        have eT : (2 : ℝ) ^ (T - S) = 2 ^ T / 2 ^ S := by rw [pow_sub₀ _ (by norm_num) (by omega), div_eq_mul_inv]
        have e : (num : ℝ) * piQ T / (den * 2 ^ (T - S)) = t * 2 ^ S * ((piQ T : ℝ) / 2 ^ T) := by
          rw [eT, ht']; field_simp
        rw [e] at dv
        have m : |t * 2 ^ S * ((piQ T : ℝ) / 2 ^ T) - t * π * 2 ^ S| ≤ 1 / 16 := by
          rw [show t * 2 ^ S * ((piQ T : ℝ) / 2 ^ T) - t * π * 2 ^ S = t * 2 ^ S * (((piQ T : ℝ) - π * 2 ^ T) / 2 ^ T) by
            field_simp]
          rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ T),
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ S), T₂]
          calc |t| * 2 ^ S * (|(piQ T : ℝ) - π * (2 ^ S * 2 ^ Bits * 16)| / (2 ^ S * 2 ^ Bits * 16))
              ≤ 2 ^ Bits * 2 ^ S * (1 / (2 ^ S * 2 ^ Bits * 16)) := by
                gcongr; rw [← T₂]; exact pq
            _ = 1 / 16 := by field_simp
        calc _ = |((truncDiv (num * piQ T) (den * 2 ^ (T - S)) : ℝ) - t * 2 ^ S * ((piQ T : ℝ) / 2 ^ T))
              + (t * 2 ^ S * ((piQ T : ℝ) / 2 ^ T) - t * π * 2 ^ S)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ 1 + 1 / 16 := add_le_add dv m
          _ ≤ 2 := by norm_num
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have pn : ((piQ T).toNat : ℝ) = piQ T := by exact_mod_cast Int.toNat_of_nonneg p₀.le
        have dv := truncDiv_err (num * 2 ^ (S + T)) (d := den * (piQ T).toNat) (by
          have : 0 < (piQ T).toNat := by omega
          positivity)
        push_cast at dv
        rw [pn] at dv
        have pq' : (0 : ℝ) < piQ T := by exact_mod_cast p₀
        have e : (num : ℝ) * 2 ^ (S + T) / (den * piQ T) = t * 2 ^ S * (2 ^ T / piQ T) := by
          rw [pow_add, ht']; field_simp
        rw [e] at dv
        have m : |t * 2 ^ S * (2 ^ T / (piQ T : ℝ)) - t / π * 2 ^ S| ≤ 1 / 16 := by
          have k : |(2 : ℝ) ^ T / piQ T - 1 / π| ≤ 1 / (2 ^ T * 2.9) := by
            rw [div_sub_div _ _ pq'.ne' pi_pos.ne', abs_div, abs_of_pos (by positivity : (0 : ℝ) < piQ T * π),
              show (2 : ℝ) ^ T * π - piQ T * 1 = -((piQ T : ℝ) - π * 2 ^ T) by ring, abs_neg]
            have : (2.9 : ℝ) * 2 ^ T ≤ piQ T := by
              have := (abs_le.1 pq).1
              have : (64 : ℝ) ≤ 2 ^ T := by
                calc (64 : ℝ) = 2 ^ 6 := by norm_num
                  _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
              have : 3 * (2 : ℝ) ^ T ≤ π * 2 ^ T := by gcongr
              linarith
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (2 : ℝ) ^ T * 2.9 * 1 ≤ piQ T * π := by nlinarith [pow_pos (two_pos (α := ℝ)) T]
            nlinarith [abs_nonneg ((piQ T : ℝ) - π * 2 ^ T), pow_pos (two_pos (α := ℝ)) T]
          rw [show t * 2 ^ S * (2 ^ T / (piQ T : ℝ)) - t / π * 2 ^ S = t * 2 ^ S * ((2 : ℝ) ^ T / piQ T - 1 / π) by
            field_simp, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ S)]
          calc |t| * 2 ^ S * |(2 : ℝ) ^ T / piQ T - 1 / π| ≤ 2 ^ Bits * 2 ^ S * (1 / (2 ^ T * 2.9)) := by gcongr
            _ = 1 / (16 * 2.9) := by rw [T₂]; field_simp
            _ ≤ 1 / 16 := by norm_num
        calc _ = |((truncDiv (num * 2 ^ (S + T)) (den * (piQ T).toNat) : ℝ) - t * 2 ^ S * (2 ^ T / (piQ T : ℝ)))
              + (t * 2 ^ S * (2 ^ T / (piQ T : ℝ)) - t / π * 2 ^ S)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ 1 + 1 / 16 := add_le_add dv m
          _ ≤ 2 := by norm_num
    change |piScaleValue up t * 2 ^ ((S : ℕ) : ℤ) - ((if up then truncDiv (num * piQ T) (den * 2 ^ (T - S))
        else truncDiv (num * 2 ^ (S + T)) (den * (piQ T).toNat) : ℤ) : ℝ)| ≤ ((2 : ℕ) : ℝ)
    have k2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [zpow_natCast, abs_sub_comm, k2]; exact key
  · unfold piScaleCore; dsimp only
    rw [zpow_neg, zpow_natCast]; push_cast
    rw [pow_add]; field_simp

/-! ## tan -/

/-- `pi_tan_core::run<W>` of t = num/den half turns: sin r and cos r at S = W + KMax + 14, then the quotient, s/c for
an even k and −c/s for an odd one. -/
def piTanCore (KMax : ℕ) (num : ℤ) (den W : ℕ) : Approx :=
  let S := W + KMax + 14
  let r := piR num den S (S + 4)
  let sn := trigSeries S r 0
  let cs := trigSeries S r 1
  if piK num den % 2 = 1 then tanQuotient S KMax (-cs.value) sn.value cs.error sn.error
  else tanQuotient S KMax sn.value cs.value sn.error cs.error

theorem trigSeries_shape (S : ℕ) (r : ℤ) :
    (trigSeries S r 0).error = 18 ∧ (trigSeries S r 1).error = 20 ∧ (trigSeries S r 0).scale = S
      ∧ (trigSeries S r 1).scale = S := by
  unfold trigSeries; dsimp only; norm_num

/-- **`pi_tan_core`**, as `tanCore_spec`: unresolved only where cos is within 40 units of 0, a stand-in past 2^KMax, or
tan within an error that grows as tan². -/
theorem piTanCore_spec (KMax : ℕ) {num : ℤ} {den : ℕ} (hd : 0 < den) {W : ℕ} (hW : 16 ≤ W) :
    (piTanCore KMax num den W).error = 2 ^ 64 - 1 ∧ |cos (π * (num / den))| * 2 ^ (W + KMax + 14) ≤ 40
    ∨ piTanCore KMax num den W = ⟨1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ tan (π * (num / den))
    ∨ piTanCore KMax num den W = ⟨-1, -(KMax + 2), 0⟩ ∧ tan (π * (num / den)) ≤ -2 ^ KMax
    ∨ (piTanCore KMax num den W).Holds (tan (π * (num / den))) ∧ (piTanCore KMax num den W).error ≠ 2 ^ 64 - 1
      ∧ 2 * ((piTanCore KMax num den W).error : ℝ) * 2 ^ (-(piTanCore KMax num den W).scale)
        ≤ 51 * (1 + |tan (π * (num / den))|) ^ 2 * 2 ^ (-((W + KMax + 14 : ℕ) : ℤ)) := by
  have π₂ := pi_lt_d4; have π₀ := pi_pos
  set S := W + KMax + 14 with hS
  obtain ⟨k₁, k₂⟩ := piReduce_spec (num := num) hd (S := S) (P := S + 4) (by omega)
  set k := piK num den
  set r := piR num den S (S + 4)
  set ρ := π * (num / den : ℝ) - k * (π / 2) with hρ
  have ρ₁ : |ρ| ≤ 0.786 := by
    rw [hρ, show π * (num / den : ℝ) - k * (π / 2) = π / 2 * (2 * (num / den) - k) by ring, abs_mul,
      abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left k₁ (by positivity : (0 : ℝ) ≤ π / 2)
    linarith
  have r₁ : |(r : ℝ) - ρ * 2 ^ S| ≤ 0.6 := by
    refine k₂.trans ?_
    rw [show S + 4 - S + 2 = 6 by omega]; norm_num
  obtain ⟨e₀, e₁, c₀, c₁⟩ := trigSeries_shape S r
  have hs := trigSeries_holds (by omega) ρ₁ r₁ 0
  have hc := trigSeries_holds (by omega) ρ₁ r₁ 1
  unfold Approx.Holds at hs hc
  rw [show (0 : ℤ) % 4 = 0 from rfl] at hs
  rw [show (1 : ℤ) % 4 = 1 from rfl] at hc
  rw [c₀, zpow_natCast, e₀] at hs
  rw [c₁, zpow_natCast, e₁] at hc
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, sin_add_pi_div_two] at hs hc
  push_cast at hs hc
  have t₀ : π * (num / den : ℝ) = ρ + k * (π / 2) := by rw [hρ]; ring
  unfold piTanCore
  dsimp only
  split_ifs with odd
  · -- an odd k: the quotient −cos ρ / sin ρ, which is tan(ρ − π/2)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have e : π * (num / den : ℝ) = (ρ - π / 2) + (m + 1 : ℤ) * π := by rw [t₀, hm]; push_cast; ring
    have tE : tan (π * (num / den : ℝ)) = tan (ρ - π / 2) := by rw [e, tan_add_int_mul_pi]
    have cE : |cos (π * (num / den : ℝ))| = |cos (ρ - π / 2)| := by rw [e, cos_add_int_mul_pi, abs_mul,
      abs_neg_one_zpow, one_mul]
    have hs' : |sin (ρ - π / 2) * 2 ^ S - (-(trigSeries S r 1).value : ℤ)| ≤ ((20 : ℕ) : ℝ) := by
      rw [sin_sub_pi_div_two]; push_cast; rw [show -cos ρ * 2 ^ S - -((trigSeries S r 1).value : ℝ)
        = -(cos ρ * 2 ^ S - (trigSeries S r 1).value) by ring, abs_neg]; exact hc
    have hc' : |cos (ρ - π / 2) * 2 ^ S - (trigSeries S r 0).value| ≤ ((18 : ℕ) : ℝ) := by
      rw [cos_sub_pi_div_two]; push_cast; exact hs
    rw [e₁, e₀]
    have Q := tanQuotient_spec (KMax := KMax) (by omega) (by norm_num) (by norm_num) hs' hc'
    rw [tE, cE]; exact Q
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, k = 2 * m := ⟨k / 2, by omega⟩
    have e : π * (num / den : ℝ) = ρ + (m : ℤ) * π := by rw [t₀, hm]; push_cast; ring
    have tE : tan (π * (num / den : ℝ)) = tan ρ := by rw [e, tan_add_int_mul_pi]
    have cE : |cos (π * (num / den : ℝ))| = |cos ρ| := by rw [e, cos_add_int_mul_pi, abs_mul,
      abs_neg_one_zpow, one_mul]
    rw [e₀, e₁]
    have Q := tanQuotient_spec (KMax := KMax) (by omega) (by norm_num) (by norm_num)
      (show |sin ρ * 2 ^ S - (trigSeries S r 0).value| ≤ ((18 : ℕ) : ℝ) by push_cast; exact hs)
      (show |cos ρ * 2 ^ S - (trigSeries S r 1).value| ≤ ((20 : ℕ) : ℝ) by push_cast; exact hc)
    rw [tE, cE]; exact Q

/-! ## The arcs into a unit with a factor of π -/

/-- What a radian core gives at each precision: within at most 33 units of an angle of at most π, at a scale 10 or 12
past the precision (`asin_core`, `acos_core`, `atan_core`, `atan2_core`). -/
structure ArcRun (run : ℕ → Approx) (θ : ℝ) : Prop where
  holds : ∀ V, 16 ≤ V → V ≤ 4096 → (run V).Holds θ
  error : ∀ V, (run V).error ≤ 33
  scale : ∀ V, (run V).scale = V + 10 ∨ (run V).scale = V + 12
  small : |θ| ≤ π

/-- `pi_arc_core::run<W>`: the radian core's value at W + Amp + Down + 4 times d over n·π at T bits; the error the
code computes in doubles, exactly while it stays below 2^53. -/
def piArcCore (run : ℕ → Approx) (Amp Down N D W : ℕ) : Approx :=
  let a := run (W + Amp + Down + 4)
  let T := W + 2 * Amp + 64
  let e := a.error * 2 ^ Amp + 3
  ⟨truncDiv (a.value * D * 2 ^ T) (N * (piQ T).toNat), a.scale, if e < 2 ^ 62 then e else 2 ^ 64 - 1⟩

set_option maxHeartbeats 1000000 in
/-- **`pi_arc_core`**: the angle θ·d/(n·π) in the unit, within the radian error times 2^Amp ≥ d/(n·π) and 3, at a
scale Down bits past the precision: d·2^Down < n·2^(Amp+1). -/
theorem piArcCore_spec {run : ℕ → Approx} {θ : ℝ} (R : ArcRun run θ) {Amp Down N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hA : D < N * 2 ^ Amp) (hDown : D * 2 ^ Down < N * 2 ^ (Amp + 1)) (hAmp : Amp ≤ 40) {W : ℕ} (hW : 16 ≤ W)
    (hW' : W + Amp + Down + 4 ≤ 4096) :
    CoreSpec (piArcCore run Amp Down N D W) (θ * D / (N * π)) (W + Down) := by
  have π₁ := pi_gt_three; have π₂ := pi_lt_d2
  set V := W + Amp + Down + 4 with hV
  have ha := R.holds V (by omega) hW'
  have ea := R.error V
  have sa := R.scale V
  set a := run V
  set T := W + 2 * Amp + 64 with hT
  have N₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have D₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have pq := piQ_err T
  have p₀ := piQ_pos T
  have pn : ((piQ T).toNat : ℝ) = piQ T := by exact_mod_cast Int.toNat_of_nonneg p₀.le
  have pq' : (0 : ℝ) < piQ T := by exact_mod_cast p₀
  have A₂ : (D : ℝ) < N * 2 ^ Amp := by exact_mod_cast hA
  have D₂ : (D : ℝ) * 2 ^ Down < N * 2 ^ (Amp + 1) := by exact_mod_cast hDown
  have e₁ : (a.error : ℝ) ≤ 33 := by exact_mod_cast ea
  have e33 : a.error * 2 ^ Amp + 3 < 2 ^ 62 := by
    have : 2 ^ Amp ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hAmp
    have : a.error * 2 ^ Amp ≤ 33 * 2 ^ 40 := Nat.mul_le_mul ea this
    omega
  -- the scale: V + 10 or V + 12
  obtain ⟨s, hs, s₁, s₂⟩ : ∃ s : ℕ, a.scale = s ∧ V + 10 ≤ s ∧ s ≤ V + 12 := by
    rcases sa with h | h
    · exact ⟨V + 10, by rw [h]; push_cast; ring, by omega, by omega⟩
    · exact ⟨V + 12, by rw [h]; push_cast; ring, by omega, by omega⟩
  unfold Approx.Holds at ha
  rw [hs, zpow_natCast] at ha
  have val : |(a.value : ℝ)| ≤ 4 * 2 ^ s := by
    have := abs_sub_abs_le_abs_sub (a.value : ℝ) (θ * 2 ^ s)
    rw [abs_sub_comm (a.value : ℝ)] at this
    have : |θ * 2 ^ s| ≤ π * 2 ^ s := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]; gcongr; exact R.small
    have : π * 2 ^ s ≤ 3.15 * 2 ^ s := by gcongr
    have : (64 : ℝ) ≤ 2 ^ s := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  -- y = a·d/(n·π̃) against θ·d/(n·π)·2^s
  have dv := truncDiv_err (a.value * D * 2 ^ T) (d := N * (piQ T).toNat) (by
    have : 0 < (piQ T).toNat := by omega
    positivity)
  push_cast at dv
  rw [pn] at dv
  have e : (a.value : ℝ) * D * 2 ^ T / (N * piQ T) = a.value * (D / N) * (2 ^ T / piQ T) := by field_simp
  rw [e] at dv
  have k : |(2 : ℝ) ^ T / piQ T - 1 / π| ≤ 1 / (2 ^ T * 2.9) := by
    rw [div_sub_div _ _ pq'.ne' pi_pos.ne', abs_div, abs_of_pos (by positivity : (0 : ℝ) < piQ T * π),
      show (2 : ℝ) ^ T * π - piQ T * 1 = -((piQ T : ℝ) - π * 2 ^ T) by ring, abs_neg]
    have : (2.9 : ℝ) * 2 ^ T ≤ piQ T := by
      have := (abs_le.1 pq).1
      have : (64 : ℝ) ≤ 2 ^ T := by
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 3 * (2 : ℝ) ^ T ≤ π * 2 ^ T := by gcongr
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) ^ T * 2.9 * 1 ≤ piQ T * π := by nlinarith [pow_pos (two_pos (α := ℝ)) T]
    nlinarith [abs_nonneg ((piQ T : ℝ) - π * 2 ^ T), pow_pos (two_pos (α := ℝ)) T]
  -- the π error: |a|·(d/n)·2^-T/2.9, below 2^-45
  have m₁ : |(a.value : ℝ) * (D / N) * (2 ^ T / piQ T) - a.value * (D / N) / π| ≤ 0.01 := by
    rw [show (a.value : ℝ) * (D / N) * (2 ^ T / piQ T) - a.value * (D / N) / π
      = a.value * (D / N) * ((2 : ℝ) ^ T / piQ T - 1 / π) by field_simp, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < D / N)]
    have dn : (D : ℝ) / N * 2 ^ Down ≤ 2 ^ (Amp + 1) := by rw [div_mul_eq_mul_div, div_le_iff₀ N₀]; linarith
    have big : (2 : ℝ) ^ s * 2 ^ (Amp + 1) * 1000 ≤ 2 ^ T * 2 ^ Down * 2.9 := by
      have : (2 : ℝ) ^ s * 2 ^ (Amp + 1) * 1024 ≤ 2 ^ T * 2 ^ Down := by
        rw [← pow_add, ← pow_add, show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [pow_pos (two_pos (α := ℝ)) s, pow_pos (two_pos (α := ℝ)) (Amp + 1)]
    calc |(a.value : ℝ)| * (D / N) * |(2 : ℝ) ^ T / piQ T - 1 / π| ≤ 4 * 2 ^ s * (D / N) * (1 / (2 ^ T * 2.9)) := by
          gcongr
      _ = 4 * (2 ^ s * ((D / N) * 2 ^ Down)) / (2 ^ T * 2 ^ Down * 2.9) := by field_simp
      _ ≤ 4 * (2 ^ s * 2 ^ (Amp + 1)) / (2 ^ T * 2 ^ Down * 2.9) := by gcongr
      _ ≤ 0.01 := by
          rw [div_le_iff₀ (by positivity)]
          have : (0 : ℝ) ≤ 2 ^ s * 2 ^ (Amp + 1) := by positivity
          linarith
  -- the radian error, times d/(n·π) < 2^Amp/3
  have m₂ : |(a.value : ℝ) * (D / N) / π - θ * D / (N * π) * 2 ^ s| ≤ a.error * 2 ^ Amp / 3 := by
    rw [show (a.value : ℝ) * (D / N) / π - θ * D / (N * π) * 2 ^ s = (a.value - θ * 2 ^ s) * (D / N / π) by
      field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < D / N / π)]
    have : (D : ℝ) / N / π ≤ 2 ^ Amp / 3 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc |(a.value : ℝ) - θ * 2 ^ s| * (D / N / π) ≤ a.error * (2 ^ Amp / 3) := by
          gcongr; rw [abs_sub_comm]; exact ha
      _ = _ := by ring
  have hP : piArcCore run Amp Down N D W
      = ⟨truncDiv (a.value * D * 2 ^ T) (N * (piQ T).toNat), a.scale, a.error * 2 ^ Amp + 3⟩ := by
    unfold piArcCore; dsimp only; split_ifs with h
    · rfl
    · exact absurd e33 h
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · unfold Approx.Holds
    dsimp only
    rw [hs, zpow_natCast]
    push_cast
    rw [abs_sub_comm]
    calc _ = |((truncDiv (a.value * D * 2 ^ T) (N * (piQ T).toNat) : ℝ) - a.value * (D / N) * (2 ^ T / piQ T))
          + ((a.value : ℝ) * (D / N) * (2 ^ T / piQ T) - a.value * (D / N) / π)
          + ((a.value : ℝ) * (D / N) / π - θ * D / (N * π) * 2 ^ s)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 1 + 0.01 + a.error * 2 ^ Amp / 3 := by linarith
      _ ≤ _ := by have : (0 : ℝ) ≤ a.error * 2 ^ Amp := by positivity
                  linarith
  · dsimp only; omega
  · dsimp only
    rw [hs, zpow_neg, zpow_natCast]
    push_cast
    have p : (2 : ℝ) ^ (W + Down + 4) * 2 ^ (Amp + 7) ≤ 2 ^ s := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h36 : (a.error : ℝ) * 2 ^ Amp + 3 ≤ 36 * 2 ^ Amp := by
      have : (1 : ℝ) ≤ 2 ^ Amp := one_le_pow₀ (by norm_num); nlinarith
    have k : (2 : ℝ) * (a.error * 2 ^ Amp + 3) * 2 ^ (W + Down + 4) ≤ 2 ^ s := by
      calc (2 : ℝ) * (a.error * 2 ^ Amp + 3) * 2 ^ (W + Down + 4) ≤ 2 * (36 * 2 ^ Amp) * 2 ^ (W + Down + 4) := by gcongr
        _ = 72 / 128 * (2 ^ (W + Down + 4) * 2 ^ (Amp + 7)) := by rw [pow_add 2 Amp 7]; ring
        _ ≤ _ := by nlinarith [pow_pos (two_pos (α := ℝ)) (W + Down + 4), pow_pos (two_pos (α := ℝ)) (Amp + 7)]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end Libq
