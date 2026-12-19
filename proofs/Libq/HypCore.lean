module

public import Libq.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# sinh, cosh and tanh of the integer path

`hyp_core` (include/q/math/detail/cores.hpp) at any precision, for |x| ≤ 1024 (tanh: 512): its result is within the error
that it states, and its stand-in past `2^KMax` only replaces values past it.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- `to_q` of |x|. -/
def absQ (x : ℚ) (S : ℕ) : ℤ := nearDiv (|x.num| * 2 ^ S) x.den

/-- `hyp_core::run<W>` for cosh or sinh. The series of `z = r²` have one sign, so they are the alternating ones of `-z`. -/
def hypCore (cosine : Bool) (KMax : ℕ) (x : ℚ) (W : ℕ) : Approx :=
  let S := W + KMax + 15
  let a := absQ x S
  let k := expSteps S a
  if (KMax + 1 : ℤ) < k then ⟨if cosine ∨ 0 ≤ x.num then 1 else -1, -(KMax + 2), 0⟩
  else
    let r := a - k * ln2Q S
    let z := truncDiv (r * r) (2 ^ S)
    let ev := seriesQ (fun k => (2 * k).factorial) (-z) S (seriesTerms (9 / 25) 2 S) 0
    let od := truncDiv (seriesQ (fun k => (2 * k + 1).factorial) (-z) S (seriesTerms (9 / 25) 3 S) 0 * r) (2 ^ S)
    let n := KMax + 5 - k.toNat
    let m := KMax + 5 + k.toNat
    let P := nearDiv (ev + od) (2 ^ n)
    let M := nearDiv (ev - od) (2 ^ m)
    let e := 24 + 2 * (k.toNat + 2)
    ⟨if cosine then (P + M) / 2 else if 0 ≤ x.num then (P - M) / 2 else -((P - M) / 2), W + 10,
      (e / 2 ^ n + 1 + (e / 2 ^ m + 1)) / 2 + 1⟩

/-- `hyp_core::run<W>` for tanh: (1 − g)/(1 + g) with g = e^(−2|x|). -/
def tanhCore (x : ℚ) (W : ℕ) : Approx :=
  let A := W + 10
  let g := expFixed 1 (A + 5) 1 (-(2 * absQ x (A + 5)))
  let sh := (g.scale - A).toNat
  let v := nearDiv g.value (2 ^ sh)
  let t := truncDiv ((2 ^ A - v) * 2 ^ A) (2 ^ A + v).toNat
  ⟨if 0 ≤ x.num then t else -t, A, 2 * (g.error / 2 ^ sh + 1) + 2⟩

theorem absQ_err (x : ℚ) (S : ℕ) : |(absQ x S : ℝ) - |(x : ℝ)| * 2 ^ S| ≤ 1 / 2 := by
  have h := nearDiv_err (|x.num| * 2 ^ S) x.den_pos
  have d₀ : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have : ((|x.num| * 2 ^ S : ℤ) : ℝ) / x.den = |(x : ℝ)| * 2 ^ S := by
    rw [Rat.cast_def x, abs_div, abs_of_pos d₀]; push_cast; field_simp
  rwa [this] at h

/-! ## The series -/

/-- Each series is within 3.1 units for an argument of either sign within a unit of `y`, `|y| ≤ 0.1296`. -/
theorem seriesQ_small_err {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) {S : ℕ} (hS : 10 ≤ S) {x : ℤ} {y : ℝ} (hy : |y| ≤ 0.1296)
    (hxy : |(x : ℝ) - y * 2 ^ S| ≤ 1) (n j : ℕ) :
    |(seriesQ den x S n j : ℝ) - altSum den y n j * 2 ^ S| ≤ 3.1 ∧ |altSum den y n j| ≤ 1.15 := by
  have s₀ : (1024 : ℝ) ≤ 2 ^ S := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₁ : (0 : ℝ) < 2 ^ S := by linarith
  have one : ∀ j, |(1 : ℝ) / den j| ≤ 1 := fun j => by
    have : (1 : ℝ) ≤ den j := by exact_mod_cast h₀ j
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ this (by positivity)
  induction n generalizing j with
  | zero =>
    have h := coefQ_err (h₀ j) S
    have e : (1 : ℝ) / den j * 2 ^ S = 2 ^ S / den j := by ring
    rw [seriesQ, altSum, e]; exact ⟨by linarith, by linarith [one j]⟩
  | succ n ih =>
    have h := coefQ_err (h₀ j) S
    obtain ⟨i, a⟩ := ih (j + 1)
    have t := truncDiv_err (seriesQ den x S n (j + 1) * x) (d := 2 ^ S) (by positivity)
    rw [seriesQ, altSum]
    push_cast at t ⊢
    generalize (seriesQ den x S n (j + 1) : ℝ) = p at *
    generalize altSum den y n (j + 1) = A at *
    generalize (truncDiv _ _ : ℝ) = c at *
    have Ay := abs_mul_le a hy
    have hx' : |(x : ℝ)| ≤ 0.1306 * 2 ^ S := by
      have h₁ := abs_sub_abs_le_abs_sub (x : ℝ) (y * 2 ^ S)
      rw [abs_mul, abs_of_pos s₁] at h₁
      have : |y| * 2 ^ S ≤ 0.1296 * 2 ^ S := by gcongr
      linarith
    have m : |p * x / 2 ^ S - A * y * 2 ^ S| ≤ 1.56 := by
      have e : p * x / 2 ^ S - A * y * 2 ^ S = ((p - A * 2 ^ S) * x + A * 2 ^ S * (x - y * 2 ^ S)) / 2 ^ S := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos s₁, div_le_iff₀ s₁]
      calc _ ≤ |(p - A * 2 ^ S) * x| + |A * 2 ^ S * (x - y * 2 ^ S)| := abs_add_le _ _
        _ = |p - A * 2 ^ S| * |(x : ℝ)| + |A| * 2 ^ S * |(x : ℝ) - y * 2 ^ S| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos s₁]
        _ ≤ 3.1 * (0.1306 * 2 ^ S) + 1.15 * 2 ^ S * 1 := by gcongr
        _ ≤ _ := by linarith
    constructor
    · have e : (coefQ (den j) S : ℝ) - c - (1 / den j - A * y) * 2 ^ S
          = (coefQ (den j) S - 2 ^ S / den j) - (c - p * x / 2 ^ S) - (p * x / 2 ^ S - A * y * 2 ^ S) := by ring
      rw [e]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
      linarith
    · exact (abs_sub _ _).trans (by linarith [one j])

theorem even_sum (R : ℝ) (n : ℕ) : ∑ m ∈ range (2 * n), R ^ m / m.factorial + ∑ m ∈ range (2 * n), (-R) ^ m / m.factorial
    = 2 * ∑ i ∈ range n, R ^ (2 * i) / (2 * i).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      mul_add, ← ih, Even.neg_pow ⟨n, by ring⟩, Odd.neg_pow ⟨n, rfl⟩]
    ring

theorem odd_sum (R : ℝ) (n : ℕ) : ∑ m ∈ range (2 * n + 1), R ^ m / m.factorial - ∑ m ∈ range (2 * n + 1), (-R) ^ m / m.factorial
    = 2 * ∑ i ∈ range n, R ^ (2 * i + 1) / (2 * i + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ _ n,
      sum_range_succ _ (2 * n + 1 + 1), sum_range_succ _ (2 * n + 1), mul_add, ← ih, Odd.neg_pow ⟨n, rfl⟩, Even.neg_pow (n := 2 * n + 1 + 1) ⟨n + 1, by ring⟩]
    ring

/-- What the series of cosh and sinh leave out: at most 1.5 times the next term. -/
theorem cosh_trunc {R : ℝ} (hR : |R| ≤ 1) (n : ℕ) :
    |cosh R - altSum (fun k => (2 * k).factorial) (-R ^ 2) n 0| ≤ 1.5 * (|R| ^ (2 * n + 2) / (2 * n + 2).factorial) := by
  have b₁ := exp_bound (x := R) hR (n := 2 * n + 2) (by omega)
  have b₂ := exp_bound (x := -R) (by rwa [abs_neg]) (n := 2 * n + 2) (by omega)
  rw [abs_neg] at b₂
  have e : altSum (fun k => (2 * k).factorial) (-R ^ 2) n 0
      = (∑ m ∈ range (2 * n + 2), R ^ m / m.factorial + ∑ m ∈ range (2 * n + 2), (-R) ^ m / m.factorial) / 2 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, even_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), altSum_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [zero_add, pow_mul, ← mul_pow]; ring
  have r : ((2 * n + 2).succ : ℝ) / ((2 * n + 2).factorial * ((2 * n + 2 : ℕ) : ℝ)) ≤ 1.5 * (1 / (2 * n + 2).factorial) := by
    have f₀ : (0 : ℝ) < (2 * n + 2).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ (by positivity)]
    push_cast; field_simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have r' : |R| ^ (2 * n + 2) * (((2 * n + 2).succ : ℝ) / ((2 * n + 2).factorial * ((2 * n + 2 : ℕ) : ℝ)))
      ≤ 1.5 * (|R| ^ (2 * n + 2) / (2 * n + 2).factorial) := by
    calc _ ≤ |R| ^ (2 * n + 2) * (1.5 * (1 / (2 * n + 2).factorial)) := by gcongr
      _ = _ := by ring
  rw [e, cosh_eq]
  have s : (exp R + exp (-R)) / 2 - (∑ m ∈ range (2 * n + 2), R ^ m / m.factorial + ∑ m ∈ range (2 * n + 2), (-R) ^ m / m.factorial) / 2
      = ((exp R - ∑ m ∈ range (2 * n + 2), R ^ m / m.factorial) + (exp (-R) - ∑ m ∈ range (2 * n + 2), (-R) ^ m / m.factorial)) / 2 := by
    ring
  rw [s, abs_div, abs_two, div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem sinh_trunc {R : ℝ} (hR : |R| ≤ 1) (n : ℕ) :
    |sinh R - altSum (fun k => (2 * k + 1).factorial) (-R ^ 2) n 0 * R| ≤ 1.5 * (|R| ^ (2 * n + 3) / (2 * n + 3).factorial) := by
  have b₁ := exp_bound (x := R) hR (n := 2 * n + 3) (by omega)
  have b₂ := exp_bound (x := -R) (by rwa [abs_neg]) (n := 2 * n + 3) (by omega)
  rw [abs_neg] at b₂
  have e : altSum (fun k => (2 * k + 1).factorial) (-R ^ 2) n 0 * R
      = (∑ m ∈ range (2 * n + 3), R ^ m / m.factorial - ∑ m ∈ range (2 * n + 3), (-R) ^ m / m.factorial) / 2 := by
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, odd_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), altSum_eq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have : (-1 : ℝ) ^ i * (-R ^ 2) ^ i = R ^ (2 * i) := by rw [pow_mul, ← mul_pow]; ring
    rw [zero_add, this, pow_succ _ (2 * i)]; ring
  have r : ((2 * n + 3).succ : ℝ) / ((2 * n + 3).factorial * ((2 * n + 3 : ℕ) : ℝ)) ≤ 1.5 * (1 / (2 * n + 3).factorial) := by
    have f₀ : (0 : ℝ) < (2 * n + 3).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ (by positivity)]
    push_cast; field_simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have r' : |R| ^ (2 * n + 3) * (((2 * n + 3).succ : ℝ) / ((2 * n + 3).factorial * ((2 * n + 3 : ℕ) : ℝ)))
      ≤ 1.5 * (|R| ^ (2 * n + 3) / (2 * n + 3).factorial) := by
    calc _ ≤ |R| ^ (2 * n + 3) * (1.5 * (1 / (2 * n + 3).factorial)) := by gcongr
      _ = _ := by ring
  rw [e, sinh_eq]
  have s : (exp R - exp (-R)) / 2 - (∑ m ∈ range (2 * n + 3), R ^ m / m.factorial - ∑ m ∈ range (2 * n + 3), (-R) ^ m / m.factorial) / 2
      = ((exp R - ∑ m ∈ range (2 * n + 3), R ^ m / m.factorial) - (exp (-R) - ∑ m ∈ range (2 * n + 3), (-R) ^ m / m.factorial)) / 2 := by
    ring
  rw [s, abs_div, abs_two, div_le_iff₀ (by norm_num)]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **Both series, at a fixed-point argument** `t` within `dr` units of ρ: e^ρ and e^−ρ as their sum and difference. -/
theorem hypSeries_run {S : ℕ} (hS : 24 ≤ S) {t : ℤ} {ρ dr : ℝ} (hρ : |ρ| ≤ 0.35) (ht : |(t : ℝ) - ρ * 2 ^ S| ≤ dr)
    (hd : dr ≤ 2 ^ S / 1000) :
    let z := truncDiv (t * t) (2 ^ S)
    let ev := seriesQ (fun k => (2 * k).factorial) (-z) S (seriesTerms (9 / 25) 2 S) 0
    let od := truncDiv (seriesQ (fun k => (2 * k + 1).factorial) (-z) S (seriesTerms (9 / 25) 3 S) 0 * t) (2 ^ S)
    |((ev + od : ℤ) : ℝ) - exp ρ * 2 ^ S| ≤ 1.43 * dr + 5.7 ∧ |((ev - od : ℤ) : ℝ) - exp (-ρ) * 2 ^ S| ≤ 1.43 * dr + 5.7 := by
  intro z ev od
  obtain ⟨r₂, r₃⟩ := abs_le.1 hρ
  set D : ℝ := 2 ^ S with hD
  have D₀ : 0 < D := by positivity
  have dr₀ := (abs_nonneg _).trans ht
  have scaled : ∀ u : ℝ, |u| * D = |u * D| := fun u => by rw [abs_mul, abs_of_pos D₀]
  set R : ℝ := (t : ℝ) / D with hr
  have tD : (t : ℝ) = R * D := by rw [hr]; field_simp
  have Rρ : |R - ρ| * D ≤ dr := by
    calc |R - ρ| * D = |R * D - ρ * D| := by rw [← sub_mul, abs_mul, abs_of_pos D₀]
      _ ≤ dr := by rw [← tD]; exact ht
  have Rρ' : |R - ρ| ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    nlinarith
  have R₁ : |R| ≤ 0.36 := by
    calc |R| = |(R - ρ) + ρ| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have y₁ : |(-R ^ 2)| ≤ 0.1296 := by
    rw [abs_neg, abs_pow]
    calc _ ≤ (0.36 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have z₁ : |((-z : ℤ) : ℝ) - (-R ^ 2) * D| ≤ 1 := by
    have h := truncDiv_err (t * t) (d := 2 ^ S) (by positivity)
    push_cast at h
    rw [tD, ← hD] at h
    have e : ((-z : ℤ) : ℝ) - (-R ^ 2) * D = -((truncDiv (t * t) (2 ^ S) : ℝ) - R * D * (R * D) / D) := by
      push_cast; field_simp; ring
    rw [e, abs_neg]; exact h
  -- the terms left out, at scale S
  have omitted : ∀ off n, lastTerm (9 / 25) off S n → 1.5 * (|R| ^ (2 * n + off) / (2 * n + off).factorial) * D ≤ 0.1875 := fun off n h => by
    have h' : ((9 / 25 : ℝ)) ^ (2 * n + off) / (2 * n + off).factorial < 1 / 2 ^ (S + 3) := by
      have : (((9 / 25 : ℚ) ^ (2 * n + off) / (2 * n + off).factorial : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) := Rat.cast_lt.2 (of_half h)
      push_cast at this; exact this
    calc _ ≤ 1.5 * ((9 / 25 : ℝ) ^ (2 * n + off) / (2 * n + off).factorial) * D := by gcongr; linarith
      _ ≤ 1.5 * (1 / 2 ^ (S + 3)) * D := by gcongr
      _ = 0.1875 := by rw [hD, pow_add]; field_simp; norm_num
  have c₁ : |(ev : ℝ) - cosh R * D| ≤ 3.29 := by
    obtain ⟨h, -⟩ := seriesQ_small_err (den := fun k => (2 * k).factorial) (fun _ => Nat.factorial_pos _) (by omega) y₁ z₁
      (seriesTerms (9 / 25) 2 S) 0
    have o := omitted 2 _ (seriesTerms_spec (by norm_num) (by norm_num) le_rfl S)
    have g := cosh_trunc (by linarith : |R| ≤ 1) (seriesTerms (9 / 25) 2 S)
    have g' := (mul_le_mul_of_nonneg_right g D₀.le).trans o
    rw [scaled] at g'
    change |(ev : ℝ) - _| ≤ _ at h
    calc _ = |((ev : ℝ) - altSum (fun k => (2 * k).factorial) (-R ^ 2) (seriesTerms (9 / 25) 2 S) 0 * D)
          - (cosh R - altSum (fun k => (2 * k).factorial) (-R ^ 2) (seriesTerms (9 / 25) 2 S) 0) * D| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  have c₂ : |(od : ℝ) - sinh R * D| ≤ 2.31 := by
    obtain ⟨h, -⟩ := seriesQ_small_err (den := fun k => (2 * k + 1).factorial) (fun _ => Nat.factorial_pos _) (by omega) y₁ z₁
      (seriesTerms (9 / 25) 3 S) 0
    have o := omitted 3 _ (seriesTerms_spec (by norm_num) (by norm_num) (by norm_num) S)
    have g := sinh_trunc (by linarith : |R| ≤ 1) (seriesTerms (9 / 25) 3 S)
    have g' := (mul_le_mul_of_nonneg_right g D₀.le).trans o
    rw [scaled] at g'
    have q := truncDiv_err (seriesQ (fun k => (2 * k + 1).factorial) (-z) S (seriesTerms (9 / 25) 3 S) 0 * t) (d := 2 ^ S) (by positivity)
    change |(od : ℝ) - _| ≤ _ at q
    push_cast at q
    set p : ℝ := ((seriesQ (fun k => (2 * k + 1).factorial) (-z) S (seriesTerms (9 / 25) 3 S) 0 : ℤ) : ℝ)
    set s := altSum (fun k => (2 * k + 1).factorial) (-R ^ 2) (seriesTerms (9 / 25) 3 S) 0
    rw [tD, show p * (R * D) / 2 ^ S = p * R by rw [← hD]; field_simp] at q
    have m := abs_mul_le h R₁
    calc _ = |((od : ℝ) - p * R) + (p - s * D) * R - (sinh R - s * R) * D| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  -- e^ρ from e^R
  have up : ∀ σ : ℝ, |σ| ≤ 0.35 → exp σ ≤ 1.42 := fun σ h => by
    have h₁ := abs_le.1 (exp_bound (x := 7 / 20) (by norm_num [abs_le]) (n := 8) (by norm_num))
    norm_num [sum_range_succ, Nat.factorial] at h₁
    have : exp σ ≤ exp (7 / 20) := exp_le_exp.2 (by linarith [(abs_le.1 h).2])
    linarith
  have move : ∀ σ τ : ℝ, |σ| ≤ 0.35 → |τ - σ| = |R - ρ| → |exp τ - exp σ| * D ≤ 1.43 * dr := fun σ τ hσ h => by
    have e : exp τ - exp σ = exp σ * (exp (τ - σ) - 1) := by rw [mul_sub, ← exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (exp_pos _)]
    have := abs_exp_sub_one_le (d := τ - σ) (by rw [h]; exact Rρ')
    rw [h] at this
    calc _ ≤ 1.42 * (1.001 * |R - ρ|) * D := by gcongr; exact up σ hσ
      _ = 1.42 * 1.001 * (|R - ρ| * D) := by ring
      _ ≤ 1.42 * 1.001 * dr := by gcongr
      _ ≤ _ := by linarith
  have m₁ := move ρ R hρ rfl
  have m₂ := move (-ρ) (-R) (by rwa [abs_neg]) (by rw [← abs_neg]; congr 1; ring)
  rw [scaled] at m₁ m₂
  have ec := cosh_add_sinh R
  have es := cosh_sub_sinh R
  constructor
  · calc _ = |((ev : ℝ) - cosh R * D) + (od - sinh R * D) + (exp R - exp ρ) * D| := by rw [← ec]; push_cast; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  · calc _ = |((ev : ℝ) - cosh R * D) - (od - sinh R * D) + (exp (-R) - exp (-ρ)) * D| := by rw [← es]; push_cast; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := by linarith

/-! ## The core -/

/-- The stated error holds the two shifted ones: each is rounded down, but the second is far below the first. -/
theorem hypError_le {e n k : ℕ} {τ : ℝ} (h₀ : 0 ≤ τ) (hτ : τ ≤ 0.75 * e) :
    (τ / 2 ^ n + τ / 2 ^ (n + 2 * k)) / 2 ≤ (((e / 2 ^ n + 1 + (e / 2 ^ (n + 2 * k) + 1)) / 2 : ℕ) : ℝ) := by
  have P : (0 : ℝ) < 2 ^ n := by positivity
  set p := e / 2 ^ n with hp
  have e₁ : (e : ℝ) ≤ (p + 1) * 2 ^ n := by
    have := Nat.lt_div_mul_add (a := e) (b := 2 ^ n) (by positivity)
    rw [← hp] at this
    have : e ≤ (p + 1) * 2 ^ n := by linarith
    exact_mod_cast this
  have t₁ : τ / 2 ^ n ≤ 0.75 * (p + 1) := by
    rw [div_le_iff₀ P]; linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mul_zero, add_zero, ← hp, show (p + 1 + (p + 1)) / 2 = p + 1 by omega]
    push_cast; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · generalize e / 2 ^ (n + 2 * k) = q
    have q₁ : (4 : ℝ) ≤ 2 ^ (2 * k) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have t₂ : τ / 2 ^ (n + 2 * k) ≤ τ / 2 ^ n / 4 := by
      rw [pow_add, ← div_div]; gcongr
    have r : (p + 1 : ℝ) / 2 ≤ (((p + 1 + (q + 1)) / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : p + 1 ≤ (p + 1 + (q + 1)) / 2 * 2 := by omega
      exact_mod_cast this
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- cosh or sinh. -/
noncomputable def hyp (cosine : Bool) (x : ℝ) : ℝ := if cosine then cosh x else sinh x

set_option maxHeartbeats 1000000 in
/-- **`hyp_core` for sinh and cosh**, at every precision of at least 16 bits: a stand-in only past `2^KMax`, and else a
value within its stated error, of at most 200 units. -/
theorem hypCore_spec (cosine : Bool) (KMax : ℕ) {W : ℕ} (hW : 16 ≤ W) {x : ℚ} (hx : |(x : ℝ)| ≤ 1024) :
    (hypCore cosine KMax x W = ⟨if cosine ∨ 0 ≤ x.num then 1 else -1, -(KMax + 2), 0⟩ ∧ 2 ^ KMax ≤ |hyp cosine x|)
      ∨ ((hypCore cosine KMax x W).Holds (hyp cosine x) ∧ (hypCore cosine KMax x W).error ≤ 200
        ∧ (hypCore cosine KMax x W).scale = (W + 10 : ℕ)) := by
  unfold hypCore
  dsimp only
  set S := W + KMax + 15 with hS
  obtain ⟨k₁, r₁, err, k₄⟩ := expSteps_spec (S := S) (by omega) (x := |(x : ℝ)|) (by rw [abs_abs]; linarith) (dt := 1) (by norm_num) ((absQ_err x S).trans (by norm_num))
  set a := absQ x S
  set k := expSteps S a
  replace k₄ : |(k : ℝ)| ≤ 1478 := by rw [abs_abs] at k₄; linarith
  have l₁ := log_two_gt_d9
  have l₂ := log_two_lt_d9
  set L := log 2
  have L₀ : 0 < L := by linarith
  have cL : 1 / L * L = 1 := by field_simp
  have c₀ : 0 < 1 / L := by positivity
  have X₀ := abs_nonneg (x : ℝ)
  obtain ⟨k₂, k₃⟩ := abs_le.1 k₁
  have k₀ : 0 ≤ k := by
    have : (-1 : ℝ) < k := by have : 0 ≤ |(x : ℝ)| * (1 / L) := by positivity
                              linarith
    have : -1 < k := by exact_mod_cast this
    omega
  have sign : (0 ≤ x.num) ↔ (0 : ℝ) ≤ x := by rw [Rat.num_nonneg]; exact_mod_cast Iff.rfl
  by_cases h₁ : (KMax + 1 : ℤ) < k
  · left
    rw [ite_eq_left h₁]
    refine ⟨rfl, ?_⟩
    have h₁' : (KMax : ℝ) + 2 ≤ k := by exact_mod_cast h₁
    have far : (KMax : ℝ) * L + 1 ≤ |(x : ℝ)| := by
      have e : |(x : ℝ)| = |(x : ℝ)| * (1 / L) * L := by rw [mul_assoc, cL, mul_one]
      have : (KMax + 1.4956) * L ≤ |(x : ℝ)| * (1 / L) * L := by gcongr; linarith
      rw [← e] at this; linarith
    have E₁ : 2 ^ KMax * 2.7 ≤ exp |(x : ℝ)| := by
      refine le_trans ?_ (exp_le_exp.2 far)
      rw [exp_add, show (KMax : ℝ) * L = ((KMax : ℤ) : ℝ) * log 2 by push_cast; rfl, exp_int_mul_log_two, zpow_natCast]
      have := exp_one_gt_d9
      gcongr; linarith
    have P : (1 : ℝ) ≤ 2 ^ KMax := one_le_pow₀ (by norm_num)
    have I₁ : exp (-|(x : ℝ)|) ≤ 0.5 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith
    have sa : |hyp cosine x| = if cosine then cosh |(x : ℝ)| else sinh |(x : ℝ)| := by
      unfold hyp; split_ifs
      · rw [cosh_abs, abs_of_pos (cosh_pos _)]
      · exact abs_sinh _
    have I₀ := exp_pos (-|(x : ℝ)|)
    rw [sa]; split_ifs
    · rw [cosh_eq]; linarith
    · rw [sinh_eq]; linarith
  · right
    rw [ite_eq_right h₁]
    have h₁' : k ≤ KMax + 1 := not_lt.1 h₁
    obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le k₀
    have kK : (k : ℝ) = K := by rw [hK]; simp
    rw [show k.toNat = K by omega]
    have K₁ : K ≤ KMax + 1 := by omega
    have K₂ : K ≤ 1478 := by
      rw [kK, abs_of_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K)] at k₄
      exact_mod_cast k₄
    have big : (2 : ℝ) ^ 31 ≤ 2 ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [kK, abs_of_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K)] at err
    obtain ⟨s₁, s₂⟩ := hypSeries_run (by omega : 24 ≤ S) (by rw [← kK]; exact r₁) err (by
      have : (K : ℝ) ≤ 1478 := by exact_mod_cast K₂
      linarith)
    set r := a - k * ln2Q S
    set z := truncDiv (r * r) (2 ^ S)
    set ev := seriesQ (fun k => (2 * k).factorial) (-z) S (seriesTerms (9 / 25) 2 S) 0
    set od := truncDiv (seriesQ (fun k => (2 * k + 1).factorial) (-z) S (seriesTerms (9 / 25) 3 S) 0 * r) (2 ^ S)
    set ρ := |(x : ℝ)| - K * L with hρ
    set n := KMax + 5 - K with hn
    have hm : KMax + 5 + K = n + 2 * K := by omega
    rw [hm]
    have p₁ := nearDiv_err (ev + od) (d := 2 ^ n) (by positivity)
    have m₁ := nearDiv_err (ev - od) (d := 2 ^ (n + 2 * K)) (by positivity)
    set P := nearDiv (ev + od) (2 ^ n)
    set M := nearDiv (ev - od) (2 ^ (n + 2 * K))
    set B : ℝ := 2 ^ (W + 10) with hB
    -- e^|x| and e^−|x| at scale 2^(W + 10)
    set τ : ℝ := 1.43 * (1 + K) + 5.7 with hτ
    have shift : ∀ (σ : ℝ) (i : ℤ) (N : ℕ), |(i : ℝ) - exp σ * 2 ^ S| ≤ τ → ∀ v : ℝ, v * B = exp σ * 2 ^ S / 2 ^ N →
        ∀ q : ℤ, |(q : ℝ) - i / (2 ^ N : ℕ)| ≤ 1 / 2 → |(q : ℝ) - v * B| ≤ 1 / 2 + τ / 2 ^ N := fun σ i N h v hv q hq => by
      have N₀ : (0 : ℝ) < 2 ^ N := by positivity
      push_cast at hq
      have d : |(i : ℝ) / 2 ^ N - v * B| ≤ τ / 2 ^ N := by
        rw [hv, ← sub_div, abs_div, abs_of_pos N₀]; gcongr
      calc _ = |((q : ℝ) - i / 2 ^ N) + (i / 2 ^ N - v * B)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add hq d
    have P₁ := shift ρ (ev + od) n s₁ (exp |(x : ℝ)|) (by
      have e : exp |(x : ℝ)| = exp ρ * 2 ^ K := by
        rw [← zpow_natCast, ← exp_int_mul_log_two, ← exp_add]; congr 1; rw [hρ]; push_cast; ring
      rw [e, eq_div_iff (by positivity), hB, mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega) P p₁
    have M₁ := shift (-ρ) (ev - od) (n + 2 * K) s₂ (exp (-|(x : ℝ)|)) (by
      have e : exp (-ρ) = exp (-|(x : ℝ)|) * 2 ^ K := by
        rw [← zpow_natCast, ← exp_int_mul_log_two, ← exp_add]; congr 1; rw [hρ]; push_cast; ring
      rw [e, eq_div_iff (by positivity), hB, mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega) M m₁
    set e := 24 + 2 * (K + 2) with he
    have bound := hypError_le (e := e) (n := n) (k := K) (τ := τ) (by positivity) (by
      rw [hτ, he]; push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    set N := (e / 2 ^ n + 1 + (e / 2 ^ (n + 2 * K) + 1)) / 2 with hN
    refine ⟨?_, ?_, by push_cast; rfl⟩
    · have half : ∀ i : ℤ, |((i / 2 : ℤ) : ℝ) - i / 2| ≤ 1 / 2 := fun i => by
        have a₁ : 2 * (i / 2) ≤ i := by omega
        have a₂ : i ≤ 2 * (i / 2) + 1 := by omega
        have a₁' : (2 : ℝ) * ((i / 2 : ℤ) : ℝ) ≤ i := by exact_mod_cast a₁
        have a₂' : (i : ℝ) ≤ 2 * ((i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast a₂
        rw [abs_le]; constructor <;> linarith
      have ch : |(((P + M) / 2 : ℤ) : ℝ) - cosh |(x : ℝ)| * B| ≤ N + 1 := by
        have h := half (P + M)
        rw [cosh_eq]
        calc _ = |((((P + M) / 2 : ℤ) : ℝ) - ((P + M : ℤ) : ℝ) / 2) + ((P - exp |(x : ℝ)| * B) + (M - exp (-|(x : ℝ)|) * B)) / 2| := by
              push_cast; congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ 1 / 2 + (|P - exp |(x : ℝ)| * B| + |M - exp (-|(x : ℝ)|) * B|) / 2 := by
            rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
          _ ≤ _ := by linarith
      have sh : |(((P - M) / 2 : ℤ) : ℝ) - sinh |(x : ℝ)| * B| ≤ N + 1 := by
        have h := half (P - M)
        rw [sinh_eq]
        calc _ = |((((P - M) / 2 : ℤ) : ℝ) - ((P - M : ℤ) : ℝ) / 2) + ((P - exp |(x : ℝ)| * B) - (M - exp (-|(x : ℝ)|) * B)) / 2| := by
              push_cast; congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ 1 / 2 + (|P - exp |(x : ℝ)| * B| + |M - exp (-|(x : ℝ)|) * B|) / 2 := by
            rw [abs_div, abs_two]; gcongr; exact abs_sub _ _
          _ ≤ _ := by linarith
      have sc : (2 : ℝ) ^ ((W : ℤ) + 10) = B := by rw [hB, ← zpow_natCast]; norm_cast
      unfold Approx.Holds hyp
      dsimp only
      rw [sc, abs_sub_comm]
      push_cast
      split_ifs with hc hs
      · rw [cosh_abs] at ch; exact ch
      · rw [abs_of_nonneg (sign.1 hs)] at sh; exact sh
      · rw [abs_of_neg (not_le.1 (mt sign.2 hs)), sinh_neg] at sh
        rw [← abs_neg]; convert sh using 2; ring
    · have n₄ : 4 ≤ n := by omega
      have b₁ : ∀ N : ℕ, 4 ≤ N → e / 2 ^ N ≤ 186 := fun N h => by
        calc e / 2 ^ N ≤ e / 2 ^ 4 := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) h) (by norm_num)
          _ ≤ 2984 / 2 ^ 4 := Nat.div_le_div_right (by omega)
          _ = 186 := by norm_num
      have := b₁ n n₄
      have := b₁ (n + 2 * K) (by omega)
      change N + 1 ≤ 200
      omega

/-! ## tanh -/

/-- For a negative exponent the scale grows faster than the error. -/
theorem expFixed_small {KMax S : ℕ} (hS : 24 ≤ S) {x : ℝ} (hx : |x| ≤ 1024) (x₀ : x ≤ 0) {t : ℤ} (e₁ : |(t : ℝ) - x * 2 ^ S| ≤ 1) :
    ∃ n : ℕ, (expFixed KMax S 1 t).scale = (S + n : ℕ) ∧ (expFixed KMax S 1 t).error ≤ 12 * 2 ^ n := by
  obtain ⟨k₁, -, -, -⟩ := expSteps_spec hS (hx.trans (by norm_num)) (dt := 1) (by norm_num) e₁
  have l₁ := log_two_gt_d9
  unfold expFixed
  dsimp only
  set k := expSteps S t
  have k₀ : k ≤ 0 := by
    have : x * (1 / log 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg x₀ (by positivity)
    have : (k : ℝ) < 1 := by linarith [(abs_le.1 k₁).2]
    have : k < 1 := by exact_mod_cast this
    omega
  split_ifs with h₁ h₂
  · omega
  · exact ⟨2, by push_cast; rfl, by norm_num⟩
  · refine ⟨k.natAbs, by push_cast; rw [abs_of_nonpos k₀]; ring, ?_⟩
    have := Nat.lt_two_pow_self (n := k.natAbs)
    change 8 + 2 * (1 + k.natAbs + 1) ≤ _
    omega

theorem tanh_eq_exp (x : ℝ) : tanh x = (1 - exp (-(2 * x))) / (1 + exp (-(2 * x))) := by
  have p := exp_pos x
  have q : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have i := exp_pos (-x)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, show -(2 * x) = -x + -x by ring, exp_add,
    div_div_div_cancel_right₀ (by norm_num), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * exp (-x)) * q

/-- **`hyp_core` for tanh**: always within 4 units. -/
theorem tanhCore_spec {W : ℕ} (hW : 16 ≤ W) {x : ℚ} (hx : |(x : ℝ)| ≤ 512) :
    (tanhCore x W).Holds (tanh x) ∧ (tanhCore x W).error = 4 ∧ (tanhCore x W).scale = (W + 10 : ℕ) := by
  unfold tanhCore
  dsimp only
  set A := W + 10 with hA
  have X₀ := abs_nonneg (x : ℝ)
  set y := -(2 * |(x : ℝ)|) with hy
  have y₀ : y ≤ 0 := by linarith
  have y₁ : |y| ≤ 1024 := by rw [abs_of_nonpos y₀]; linarith
  have e₁ : |((-(2 * absQ x (A + 5)) : ℤ) : ℝ) - y * 2 ^ (A + 5)| ≤ 1 := by
    have h := absQ_err x (A + 5)
    have e : ((-(2 * absQ x (A + 5)) : ℤ) : ℝ) - y * 2 ^ (A + 5) = -(2 * ((absQ x (A + 5) : ℝ) - |(x : ℝ)| * 2 ^ (A + 5))) := by
      rw [hy]; push_cast; ring
    rw [e, abs_neg, abs_mul, abs_two]; linarith
  obtain ⟨n, g₁, g₂⟩ := expFixed_small (KMax := 1) (S := A + 5) (by omega) y₁ y₀ e₁
  have G₁ : exp y ≤ 1 := exp_le_one_iff.2 y₀
  have G₀ := exp_pos y
  rcases expFixed_spec (KMax := 1) (S := A + 5) (dt := 1) (by omega) y₁ (by norm_num) (by rw [Nat.cast_one]; exact e₁) with ⟨-, h⟩ | ⟨h, -, -, -, -⟩
  · norm_num at h; linarith
  set g := expFixed 1 (A + 5) 1 (-(2 * absQ x (A + 5)))
  have sh : (g.scale - (A : ℤ)).toNat = n + 5 := by rw [g₁]; push_cast; omega
  rw [sh]
  set B : ℝ := 2 ^ A with hB
  have B₁ : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
  have B₀ : 0 < B := by linarith
  set G := exp y
  -- g at scale 2^A
  have v₁ := nearDiv_err g.value (d := 2 ^ (n + 5)) (by positivity)
  set v := nearDiv g.value (2 ^ (n + 5))
  have v₂ : |(v : ℝ) - G * B| ≤ 0.875 := by
    have T : (0 : ℝ) < 2 ^ (n + 5) := by positivity
    unfold Approx.Holds at h
    have e : G * 2 ^ g.scale = G * B * 2 ^ (n + 5) := by
      rw [g₁, zpow_natCast, hB, mul_assoc, ← pow_add]; congr 2; omega
    rw [e] at h
    have g₂' : (g.error : ℝ) ≤ 0.375 * 2 ^ (n + 5) := by
      have : (g.error : ℝ) ≤ 12 * 2 ^ n := by exact_mod_cast g₂
      rw [pow_add]; linarith
    have d : |(g.value : ℝ) / 2 ^ (n + 5) - G * B| ≤ 0.375 := by
      have : (g.value : ℝ) / 2 ^ (n + 5) - G * B = -(G * B * 2 ^ (n + 5) - g.value) / 2 ^ (n + 5) := by field_simp; ring
      rw [this, abs_div, abs_neg, abs_of_pos T, div_le_iff₀ T]; linarith
    push_cast at v₁
    calc _ = |((v : ℝ) - g.value / 2 ^ (n + 5)) + (g.value / 2 ^ (n + 5) - G * B)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have v₀ : 0 ≤ v := by
    have : (-1 : ℝ) < v := by have : 0 < G * B := by positivity
                              linarith [(abs_le.1 v₂).1]
    have : -1 < v := by exact_mod_cast this
    omega
  have v₀' : (0 : ℝ) ≤ v := by exact_mod_cast v₀
  have ne : (2 ^ A + v).toNat = 2 ^ A + v.toNat := by
    rw [Int.toNat_add (by positivity) v₀]; rfl
  have ve : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, Int.toNat_of_nonneg v₀]
  have t₁ := truncDiv_err ((2 ^ A - v) * 2 ^ A) (d := (2 ^ A + v).toNat) (by rw [ne]; positivity)
  set t := truncDiv ((2 ^ A - v) * 2 ^ A) (2 ^ A + v).toNat
  rw [ne] at t₁
  push_cast at t₁
  rw [ve, ← hB] at t₁
  have quot : |(B - v) * B / (B + v) - (1 - G) / (1 + G) * B| ≤ 1.75 := by
    have e : (B - v) * B / (B + v) - (1 - G) / (1 + G) * B = -(2 * B * (v - G * B)) / ((B + v) * (1 + G)) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * B), abs_of_pos (by positivity : 0 < (B + v) * (1 + G)),
      div_le_iff₀ (by positivity)]
    calc _ ≤ 2 * B * 0.875 := by gcongr
      _ = 1.75 * (B * 1) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have main : |(t : ℝ) - tanh |(x : ℝ)| * B| ≤ 4 := by
    rw [tanh_eq_exp]
    calc _ = |((t : ℝ) - (B - v) * B / (B + v)) + ((B - v) * B / (B + v) - (1 - G) / (1 + G) * B)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have er : g.error / 2 ^ (n + 5) = 0 := by
    refine Nat.div_eq_of_lt (lt_of_le_of_lt g₂ ?_)
    rw [pow_add]; have : 0 < 2 ^ n := by positivity
    omega
  refine ⟨?_, by rw [er], rfl⟩
  have sign : (0 ≤ x.num) ↔ (0 : ℝ) ≤ x := by rw [Rat.num_nonneg]; exact_mod_cast Iff.rfl
  have sc : (2 : ℝ) ^ ((A : ℕ) : ℤ) = B := by rw [hB, zpow_natCast]
  unfold Approx.Holds
  dsimp only
  rw [sc, abs_sub_comm, er, show (((2 * (0 + 1) + 2 : ℕ)) : ℝ) = 4 by norm_num]
  split_ifs with hs
  · rw [abs_of_nonneg (sign.1 hs)] at main; exact main
  · rw [abs_of_neg (not_le.1 (mt sign.2 hs)), tanh_neg] at main
    rw [← abs_neg]; convert main using 2; push_cast; ring

end Libq
