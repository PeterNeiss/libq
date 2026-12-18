module

public import Libq.InvHypCore

/-!
# atan and atan2 of the integer path

`atan_core` and `atan2_core` (include/q/math/detail/cores.hpp), with `atan_exact`, `atan_series`, `atan_eighths` and
`atan_fixed` (adaptive.hpp): each within its stated error at every precision up to 2¹³ bits. A core takes a fraction as
the code holds it, not reduced, since the reduction picks its step from the top bits of the numerator and the
denominator.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- `series_terms` for `series::atanh`: whether the series may stop after the term of index `n`, the next one being
`R^(2n+3)/(2n+3)` with `R = 0.18`. -/
def atanLastTerm (S n : ℕ) : Prop := (9 / 50 : ℚ) ^ (2 * n + 3) / ((2 * n + 3 : ℕ) : ℚ) < 1 / 2 ^ (S + 4)
instance (S n : ℕ) : Decidable (atanLastTerm S n) := inferInstanceAs (Decidable (_ < _))
def atanTerms (S : ℕ) : ℕ := ((List.range (S + 4)).find? fun n => atanLastTerm S n).getD (S + 4)

/-- `atan_series`: atan u at scale `2^S`, from z = u² and the alternating series in z (`mul_unit` cuts toward 0). -/
def atanSeries (S : ℕ) (u : ℤ) : ℤ :=
  truncDiv (seriesQ (fun k => 2 * k + 1) (truncDiv (u * u) (2 ^ S)) S (atanTerms S) 0 * u) (2 ^ S)

/-- One half-angle step `t ← t/(1 + √(1 + t²))` at scale `2^T`: `div_q`, `sqrt_q` and `mul_q` on values ≥ 0. -/
def halfStep (T t : ℕ) : ℕ := t * 2 ^ T / (2 ^ T + Nat.sqrt ((2 ^ T + t * t / 2 ^ T) * 2 ^ T))

/-- `odd_series`: the powers `x·(x²)^k`, each product cut, and the sum of their quotients by `2k + 1` with alternating
signs. The code stops at the first power that is 0; the rest add nothing. -/
def oddPow (T x x2 : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => oddPow T x x2 k * x2 / 2 ^ T
def oddSeries (T x x2 N : ℕ) : ℤ := ∑ k ∈ range N, (-1) ^ k * ((oddPow T x x2 k / (2 * k + 1) : ℕ) : ℤ)

/-- `atan_eighths`: atan(j/8) at scale `2^S`, from three half-angle steps and the plain series at `2^(S+16)`. -/
def atanEighths (S j : ℕ) : ℤ :=
  let T := S + 16
  let t := (halfStep T)^[3] (j * 2 ^ T / 8)
  nearDiv (8 * oddSeries T t (t * t / 2 ^ T) (T + 1)) (2 ^ 16)

/-- `atan_fixed`: atan t at scale `2^S` for |t| ≤ 1: c = j/8 nearest t, then atan c + atan((t − c)/(1 + t·c)). -/
def atanFixed (S : ℕ) (t : ℤ) : ℤ :=
  let j := nearDiv t (2 ^ (S - 3))
  let c := j * 2 ^ (S - 3)
  let base := atanEighths S j.natAbs
  (if j < 0 then -base else base) + atanSeries S (truncDiv ((t - c) * 2 ^ S) (2 ^ S + truncDiv (t * c) (2 ^ S)).toNat)

/-- `atan_exact`: atan(n/d) at scale `2^S` for `d > 0`, from p/q = |n/d| or its inverse, whichever is at most 1:
c = j/8 from the top 58 bits of q, and u = (8p − jq)/(8q + jp) to nearest. -/
def atanExact (S : ℕ) (n d : ℤ) : ℤ :=
  let N := n.natAbs
  let D := d.natAbs
  let p := if D < N then D else N
  let q := if D < N then N else D
  let sh := q.size - 58
  let j := (16 * (p / 2 ^ sh) + q / 2 ^ sh) / (2 * (q / 2 ^ sh))
  let v := atanEighths S j + atanSeries S (nearDiv ((((8 * p : ℕ) : ℤ) - ((j * q : ℕ) : ℤ)) * 2 ^ S) (8 * q + j * p))
  let v := if D < N then piQ (S - 1) - v else v
  if n < 0 then -v else v

/-- `atan_core::run<W>`. -/
def atanCore (n d : ℤ) (W : ℕ) : Approx := ⟨atanExact (W + 10) n d, W + 10, 9⟩

/-- `wide_rational`'s quotient: its denominator made positive. -/
def ratDiv (an ad bn bd : ℤ) : ℤ × ℤ := if ad * bn < 0 then (-(an * bd), -(ad * bn)) else (an * bd, ad * bn)

/-- `atan2_core::run<W>` for y = yn/yd and x = xn/xd, `yd, xd > 0`. -/
def atan2Core (yn yd xn xd : ℤ) (W : ℕ) : Approx :=
  let S := W + 10
  if |yn| * xd ≤ |xn| * yd then
    let q := ratDiv yn yd xn xd
    if 0 ≤ xn then ⟨atanExact S q.1 q.2, S, 9⟩
    else ⟨atanExact S q.1 q.2 + (if yn < 0 then -piQ S else piQ S), S, 10⟩
  else
    let q := ratDiv xn xd yn yd
    ⟨(if yn < 0 then -piQ (S - 1) else piQ (S - 1)) - atanExact S q.1 q.2, S, 10⟩

/-- The angle of the point (x, y) in [−π, π]: `atan2`, with 0 at the origin. -/
noncomputable def atan2R (y x : ℝ) : ℝ :=
  if 0 < x then arctan (y / x)
  else if x < 0 then (if 0 ≤ y then arctan (y / x) + π else arctan (y / x) - π)
  else if 0 < y then π / 2 else if y < 0 then -(π / 2) else 0

/-! ## The series -/

theorem atanTerms_spec (S : ℕ) : atanLastTerm S (atanTerms S) := by
  unfold atanTerms
  cases hf : (List.range (S + 4)).find? fun n => atanLastTerm S n with
  | some n => simpa using List.find?_some hf
  | none =>
    rw [Option.getD_none, atanLastTerm]
    have h₁ : (9 / 50 : ℚ) ^ (2 * (S + 4) + 3) ≤ (1 / 2) ^ (S + 5) := by
      calc (9 / 50 : ℚ) ^ (2 * (S + 4) + 3) = ((9 / 50) ^ 2) ^ (S + 5) * (9 / 50) := by
            rw [← pow_mul, ← pow_succ]; ring_nf
        _ ≤ ((9 / 50) ^ 2) ^ (S + 5) * 1 := by gcongr; norm_num
        _ ≤ (1 / 2) ^ (S + 5) := by rw [mul_one]; gcongr; norm_num
    have h₂ : (1 : ℚ) ≤ ((2 * (S + 4) + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ 2 * (S + 4) + 3)
    calc _ ≤ (9 / 50 : ℚ) ^ (2 * (S + 4) + 3) := div_le_self (by positivity) h₂
      _ ≤ (1 / 2) ^ (S + 5) := h₁
      _ < 1 / 2 ^ (S + 4) := by
        rw [one_div_pow]; gcongr 1 / ?_; exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- `seriesQ_err` for a small argument known within 3 units: within 5. -/
theorem seriesQ_small {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) (mono : Monotone den) {S : ℕ} (hS : 20 ≤ S) {x : ℤ} {y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1 / 200) (hxy : |(x : ℝ) - y * 2 ^ S| ≤ 3) (n j : ℕ) :
    |(seriesQ den x S n j : ℝ) - altSum den y n j * 2 ^ S| ≤ 5 := by
  have s₀ : (1048576 : ℝ) ≤ 2 ^ S := by
    calc (1048576 : ℝ) = 2 ^ 20 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₁ : (0 : ℝ) < 2 ^ S := by linarith
  have hx' : |(x : ℝ)| ≤ 0.0051 * 2 ^ S := by
    have : (0 : ℝ) ≤ x := by exact_mod_cast hx
    rw [abs_of_nonneg this]
    have := (abs_le.1 hxy).2
    have : y * 2 ^ S ≤ 1 / 200 * 2 ^ S := mul_le_mul_of_nonneg_right hy' s₁.le
    linarith
  induction n generalizing j with
  | zero =>
    have h := coefQ_err (h₀ j) S
    have e : (1 : ℝ) / den j * 2 ^ S = 2 ^ S / den j := by ring
    rw [seriesQ, altSum, e]; linarith
  | succ n ih =>
    have h := coefQ_err (h₀ j) S
    have i := ih (j + 1)
    obtain ⟨a, b⟩ := altSum_mem h₀ mono hy (by linarith : y ≤ 1) n (j + 1)
    have b' : altSum den y n (j + 1) ≤ 1 := b.trans (by
      have : (1 : ℝ) ≤ den (j + 1) := by exact_mod_cast h₀ (j + 1)
      exact div_le_one_of_le₀ this (by positivity))
    have t := truncDiv_err (seriesQ den x S n (j + 1) * x) (d := 2 ^ S) (by positivity)
    rw [seriesQ, altSum]
    push_cast at t ⊢
    generalize (seriesQ den x S n (j + 1) : ℝ) = p at *
    generalize altSum den y n (j + 1) = A at *
    generalize (truncDiv _ _ : ℝ) = c at *
    have m : |p * x / 2 ^ S - A * y * 2 ^ S| ≤ 3.03 := by
      have e : p * x / 2 ^ S - A * y * 2 ^ S = ((p - A * 2 ^ S) * x + A * 2 ^ S * (x - y * 2 ^ S)) / 2 ^ S := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos s₁, div_le_iff₀ s₁]
      calc _ ≤ |(p - A * 2 ^ S) * x| + |A * 2 ^ S * (x - y * 2 ^ S)| := abs_add_le _ _
        _ = |p - A * 2 ^ S| * |(x : ℝ)| + A * 2 ^ S * |(x : ℝ) - y * 2 ^ S| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * 2 ^ S)]
        _ ≤ 5 * (0.0051 * 2 ^ S) + 1 * 2 ^ S * 3 := by gcongr
        _ ≤ _ := by linarith
    have e : (coefQ (den j) S : ℝ) - c - (1 / den j - A * y) * 2 ^ S
        = (coefQ (den j) S - 2 ^ S / den j) - (c - p * x / 2 ^ S) - (p * x / 2 ^ S - A * y * 2 ^ S) := by ring
    rw [e]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    linarith

theorem atanSum_neg (n : ℕ) (x : ℝ) : atanSum n (-x) = -atanSum n x := by
  unfold atanSum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Odd.neg_pow ⟨k, rfl⟩]; ring

/-- The alternating sum of `atan_series`, times its argument, against arctan. -/
theorem atan_altSum (U : ℝ) (N : ℕ) :
    |arctan U - U * altSum (fun k => 2 * k + 1) (U ^ 2) N 0| ≤ |U| ^ (2 * N + 3) / (2 * N + 3) := by
  have e : U * altSum (fun k => 2 * k + 1) (U ^ 2) N 0 = atanSum (N + 1) U := by
    rw [altSum_eq, atanSum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    rw [zero_add, ← pow_mul, pow_succ]; ring
  rw [e]
  have h : ∀ x : ℝ, 0 ≤ x → |arctan x - atanSum (N + 1) x| ≤ x ^ (2 * N + 3) / (2 * N + 3) := fun x hx => by
    have := atan_sub_atanSum (N + 1) hx
    push_cast at this
    rw [show 2 * (N + 1) + 1 = 2 * N + 3 by ring, show 2 * ((N : ℝ) + 1) + 1 = 2 * N + 3 by ring] at this
    exact this
  rcases le_total 0 U with hU | hU
  · rw [abs_of_nonneg hU]; exact h U hU
  · have := h (-U) (by linarith)
    rw [arctan_neg, atanSum_neg, show -arctan U - -atanSum (N + 1) U = -(arctan U - atanSum (N + 1) U) by ring,
      abs_neg] at this
    rw [abs_of_nonpos hU]; exact this

/-- **`atan_series`** for |U| ≤ 0.0627 and an argument within `du ≤ 15` units: within `du + 2`. -/
theorem atanSeries_err {S : ℕ} (hS : 20 ≤ S) {u : ℤ} {U du : ℝ} (hU : |U| ≤ 0.0627) (hdu : du ≤ 15)
    (hu : |(u : ℝ) - U * 2 ^ S| ≤ du) : |(atanSeries S u : ℝ) - arctan U * 2 ^ S| ≤ du + 2 := by
  have s₀ : (1048576 : ℝ) ≤ 2 ^ S := by
    calc (1048576 : ℝ) = 2 ^ 20 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₁ : (0 : ℝ) < 2 ^ S := by linarith
  have du₀ : 0 ≤ du := (abs_nonneg _).trans hu
  set N := atanTerms S
  set z := truncDiv (u * u) (2 ^ S) with hz
  have z₀ : 0 ≤ z := (truncDiv_nonneg (mul_self_nonneg u) (by positivity)).1
  have U₂ : U ^ 2 ≤ 1 / 200 := by
    rw [← sq_abs]; calc |U| ^ 2 ≤ 0.0627 ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  -- z within 3 units of U²
  have zU : |(z : ℝ) - U ^ 2 * 2 ^ S| ≤ 3 := by
    have t := truncDiv_err (u * u) (d := 2 ^ S) (by positivity)
    rw [← hz] at t
    push_cast at t
    have uU : |(u : ℝ)| ≤ 0.0627 * 2 ^ S + du := by
      have : |(u : ℝ)| ≤ |U * 2 ^ S| + |(u : ℝ) - U * 2 ^ S| := by
        calc |(u : ℝ)| = |U * 2 ^ S + ((u : ℝ) - U * 2 ^ S)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_pos s₁] at this
      have : |U| * 2 ^ S ≤ 0.0627 * 2 ^ S := by gcongr
      linarith
    have sq : |(u : ℝ) * u / 2 ^ S - U ^ 2 * 2 ^ S| ≤ 1.99 := by
      have e : (u : ℝ) * u / 2 ^ S - U ^ 2 * 2 ^ S = ((u - U * 2 ^ S) * (u + U * 2 ^ S)) / 2 ^ S := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos s₁, abs_mul, div_le_iff₀ s₁]
      have a₁ : |(u : ℝ) + U * 2 ^ S| ≤ 0.1254 * 2 ^ S + du := by
        have : |(u : ℝ) + U * 2 ^ S| ≤ |(u : ℝ)| + |U * 2 ^ S| := abs_add_le _ _
        rw [abs_mul, abs_of_pos s₁] at this
        have : |U| * 2 ^ S ≤ 0.0627 * 2 ^ S := by gcongr
        linarith
      calc _ ≤ du * (0.1254 * 2 ^ S + du) := by gcongr
        _ ≤ 15 * (0.1254 * 2 ^ S + 15) := by gcongr
        _ ≤ _ := by linarith
    calc |(z : ℝ) - U ^ 2 * 2 ^ S| = |((z : ℝ) - u * u / 2 ^ S) + ((u : ℝ) * u / 2 ^ S - U ^ 2 * 2 ^ S)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + 1.99 := add_le_add t sq
      _ ≤ 3 := by norm_num
  have h₀ : ∀ k, 0 < 2 * k + 1 := fun k => by omega
  have mono : Monotone fun k => 2 * k + 1 := fun a b h => by dsimp only; omega
  have P := seriesQ_small h₀ mono hS z₀ (sq_nonneg U) U₂ zU N 0
  obtain ⟨A₀, A₁⟩ := altSum_mem h₀ mono (sq_nonneg U) (by linarith) N 0
  have A₁' : altSum (fun k => 2 * k + 1) (U ^ 2) N 0 ≤ 1 := by simpa using A₁
  have T := atan_altSum U N
  have last := atanTerms_spec S
  unfold atanLastTerm at last
  have last' : |U| ^ (2 * N + 3) / (2 * N + 3) * 2 ^ S ≤ 1 / 16 := by
    have c : ((9 / 50 : ℚ) ^ (2 * N + 3) / ((2 * N + 3 : ℕ) : ℚ) : ℝ) ≤ ((1 / 2 ^ (S + 4) : ℚ) : ℝ) := by
      exact_mod_cast last.le
    push_cast at c
    have : |U| ^ (2 * N + 3) / (2 * N + 3) ≤ (9 / 50) ^ (2 * N + 3) / (2 * N + 3) := by
      gcongr; linarith
    have e : (1 : ℝ) / 2 ^ (S + 4) * 2 ^ S = 1 / 16 := by rw [pow_add]; field_simp; norm_num
    rw [← e]
    exact mul_le_mul_of_nonneg_right (this.trans c) s₁.le
  unfold atanSeries
  rw [← hz]
  set p := seriesQ (fun k => 2 * k + 1) z S N 0
  set A := altSum (fun k => 2 * k + 1) (U ^ 2) N 0
  have t := truncDiv_err (p * u) (d := 2 ^ S) (by positivity)
  push_cast at t P
  have m : |(p : ℝ) * u / 2 ^ S - U * A * 2 ^ S| ≤ du + 0.32 := by
    have e : (p : ℝ) * u / 2 ^ S - U * A * 2 ^ S = ((p - A * 2 ^ S) * u + A * 2 ^ S * (u - U * 2 ^ S)) / 2 ^ S := by
      field_simp; ring
    have uU : |(u : ℝ)| ≤ 0.0627 * 2 ^ S + du := by
      have : |(u : ℝ)| ≤ |U * 2 ^ S| + |(u : ℝ) - U * 2 ^ S| := by
        calc |(u : ℝ)| = |U * 2 ^ S + ((u : ℝ) - U * 2 ^ S)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_of_pos s₁] at this
      have : |U| * 2 ^ S ≤ 0.0627 * 2 ^ S := by gcongr
      linarith
    rw [e, abs_div, abs_of_pos s₁, div_le_iff₀ s₁]
    calc _ ≤ |((p : ℝ) - A * 2 ^ S) * u| + |A * 2 ^ S * ((u : ℝ) - U * 2 ^ S)| := abs_add_le _ _
      _ = |(p : ℝ) - A * 2 ^ S| * |(u : ℝ)| + A * 2 ^ S * |(u : ℝ) - U * 2 ^ S| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * 2 ^ S)]
      _ ≤ 5 * (0.0627 * 2 ^ S + du) + 1 * 2 ^ S * du := by gcongr
      _ ≤ _ := by nlinarith
  have tail : |U * A * 2 ^ S - arctan U * 2 ^ S| ≤ 1 / 16 := by
    rw [← sub_mul, abs_mul, abs_of_pos s₁, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right T s₁.le).trans last'
  calc _ = |((truncDiv (p * u) (2 ^ S) : ℝ) - p * u / 2 ^ S) + ((p : ℝ) * u / 2 ^ S - U * A * 2 ^ S)
        + (U * A * 2 ^ S - arctan U * 2 ^ S)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 1 + (du + 0.32) + 1 / 16 := by linarith
    _ ≤ du + 2 := by linarith

/-! ## The table of atan(j/8) -/

/-- tan(θ/2) from tan θ. -/
noncomputable def halfTan (τ : ℝ) : ℝ := τ / (1 + √(1 + τ ^ 2))

theorem halfTan_arctan (τ : ℝ) : 2 * arctan (halfTan τ) = arctan τ := by
  set r := √(1 + τ ^ 2) with hr
  have r₁ : 1 ≤ r := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg τ])
  have r₂ : r ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hτ : |τ| < r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have d₀ : 0 < 1 + r := by linarith
  have s₁ : |halfTan τ| < 1 := by
    unfold halfTan; rw [← hr, abs_div, abs_of_pos d₀, div_lt_one d₀]; linarith
  rw [two_mul_arctan (abs_lt.1 s₁).1 (abs_lt.1 s₁).2]
  congr 1
  unfold halfTan
  rw [← hr]
  have e₁ : 1 - (τ / (1 + r)) ^ 2 = 2 / (1 + r) := by
    field_simp; linear_combination r₂
  rw [e₁]; field_simp

theorem halfTan_mem {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ halfTan τ ∧ halfTan τ ≤ τ / 2 := by
  have r₁ : 1 ≤ √(1 + τ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg τ])
  unfold halfTan
  exact ⟨by positivity, div_le_div_of_nonneg_left h (by norm_num) (by linarith)⟩

/-- **One half-angle step** keeps a value of [0, 1] within 6 units. -/
theorem halfStep_err {T t : ℕ} (hT : 40 ≤ T) {τ e : ℝ} (τ₀ : 0 ≤ τ) (τ₁ : τ ≤ 1) (he : e ≤ 6)
    (h : |(t : ℝ) - τ * 2 ^ T| ≤ e) : |(halfStep T t : ℝ) - halfTan τ * 2 ^ T| ≤ 6 := by
  have B₀ : (2 : ℝ) ^ 40 ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT
  have e₀ : 0 ≤ e := (abs_nonneg _).trans h
  have Bp : (0 : ℝ) < 2 ^ T := by positivity
  -- m = t²/B, cut
  have hm := natDiv_near (t * t) (d := 2 ^ T) (by positivity)
  set m : ℕ := t * t / 2 ^ T with hm'
  push_cast at hm
  have tB : |(t : ℝ) + τ * 2 ^ T| ≤ 2 * 2 ^ T + e := by
    have : |(t : ℝ) + τ * 2 ^ T| ≤ |(t : ℝ) - τ * 2 ^ T| + 2 * |τ * 2 ^ T| := by
      calc |(t : ℝ) + τ * 2 ^ T| = |((t : ℝ) - τ * 2 ^ T) + 2 * (τ * 2 ^ T)| := by congr 1; ring
        _ ≤ |(t : ℝ) - τ * 2 ^ T| + |2 * (τ * 2 ^ T)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_two]
    rw [abs_of_nonneg (by positivity : 0 ≤ τ * 2 ^ T)] at this
    have : τ * 2 ^ T ≤ 1 * 2 ^ T := by gcongr
    linarith
  have mE : |(m : ℝ) - τ ^ 2 * 2 ^ T| ≤ 2 * e + 1.01 := by
    have sq : |(t : ℝ) * t / 2 ^ T - τ ^ 2 * 2 ^ T| ≤ 2 * e + 0.01 := by
      have q : (t : ℝ) * t / 2 ^ T - τ ^ 2 * 2 ^ T = ((t - τ * 2 ^ T) * (t + τ * 2 ^ T)) / 2 ^ T := by
        field_simp; ring
      rw [q, abs_div, abs_of_pos Bp, abs_mul, div_le_iff₀ Bp]
      calc _ ≤ e * (2 * 2 ^ T + e) := by gcongr
        _ ≤ _ := by nlinarith
    have : |(m : ℝ) - t * t / 2 ^ T| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ = |((m : ℝ) - t * t / 2 ^ T) + ((t : ℝ) * t / 2 ^ T - τ ^ 2 * 2 ^ T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- s = ⌊√(a·B)⌋ with a = B + m
  set a : ℕ := 2 ^ T + m with ha
  have a₁ : (2 : ℝ) ^ T ≤ a := by rw [ha]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have aE : |(a : ℝ) - (1 + τ ^ 2) * 2 ^ T| ≤ 2 * e + 1.01 := by
    rw [ha]; push_cast
    calc _ = |(m : ℝ) - τ ^ 2 * 2 ^ T| := by congr 1; ring
      _ ≤ _ := mE
  set s := Nat.sqrt (a * 2 ^ T) with hs
  have s₁ : (s : ℝ) ≤ √((a : ℝ) * 2 ^ T) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' (a * 2 ^ T)
  have s₂ : √((a : ℝ) * 2 ^ T) < s + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' (a * 2 ^ T)
  set R := √(1 + τ ^ 2) * 2 ^ T with hR
  have r₁ : 1 ≤ √(1 + τ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg τ])
  have R₁ : (2 : ℝ) ^ T ≤ R := by rw [hR]; nlinarith
  have Rsq : R ^ 2 = (1 + τ ^ 2) * 2 ^ T * 2 ^ T := by
    rw [hR, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have q₁ : (2 : ℝ) ^ T ≤ √((a : ℝ) * 2 ^ T) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]; gcongr
  have sR : |√((a : ℝ) * 2 ^ T) - R| ≤ e + 0.505 := by
    set w := √((a : ℝ) * 2 ^ T)
    have w₂ : w ^ 2 = a * 2 ^ T := Real.sq_sqrt (by positivity)
    have q : w - R = ((a : ℝ) - (1 + τ ^ 2) * 2 ^ T) * 2 ^ T / (w + R) := by
      rw [eq_div_iff (by linarith)]; linear_combination w₂ - Rsq
    rw [q, abs_div, abs_mul, abs_of_pos Bp, abs_of_pos (show (0 : ℝ) < w + R by linarith),
      div_le_iff₀ (show (0 : ℝ) < w + R by linarith)]
    calc _ ≤ (2 * e + 1.01) * 2 ^ T := by gcongr
      _ ≤ _ := by nlinarith
  set den := 2 ^ T + s with hd
  have dE : |(den : ℝ) - (2 ^ T + R)| ≤ e + 1.505 := by
    rw [hd]; push_cast
    have : |(s : ℝ) - √((a : ℝ) * 2 ^ T)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ = |((s : ℝ) - √((a : ℝ) * 2 ^ T)) + (√((a : ℝ) * 2 ^ T) - R)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have d₁ : 1.99 * 2 ^ T ≤ (den : ℝ) := by
    have := (abs_le.1 dE).1
    linarith
  have d₀ : 0 < den := by
    have : (0 : ℝ) < den := by linarith
    exact_mod_cast this
  -- the quotient
  have hq := natDiv_near (t * 2 ^ T) (d := den) d₀
  push_cast at hq
  have ht : halfTan τ * 2 ^ T = τ * 2 ^ T * 2 ^ T / (2 ^ T + R) := by
    unfold halfTan; rw [hR]; field_simp
  rw [ht]
  set D := (2 : ℝ) ^ T + R
  have D₁ : 2 * 2 ^ T ≤ D := by linarith
  have k₁ : (2 : ℝ) ^ T / den ≤ 0.5026 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have k₂ : (2 : ℝ) ^ T * 2 ^ T / (den * D) ≤ 0.2513 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1.99 * 2 ^ T * (2 * 2 ^ T) ≤ (den : ℝ) * D := by gcongr
    nlinarith
  have dne : (den : ℝ) ≠ 0 := by positivity
  have Dne : D ≠ 0 := by positivity
  have split : (t : ℝ) * 2 ^ T / den - τ * 2 ^ T * 2 ^ T / D
      = ((t : ℝ) - τ * 2 ^ T) * (2 ^ T / den) + τ * (D - den) * (2 ^ T * 2 ^ T / (den * D)) := by
    field_simp; ring
  have main : |(t : ℝ) * 2 ^ T / den - τ * 2 ^ T * 2 ^ T / D| ≤ 0.5026 * e + 0.2513 * (e + 1.505) := by
    rw [split]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ T / den)]
      calc |(t : ℝ) - τ * 2 ^ T| * (2 ^ T / den) ≤ e * 0.5026 := mul_le_mul h k₁ (by positivity) e₀
        _ = 0.5026 * e := by ring
    · rw [abs_mul, abs_mul, abs_of_nonneg τ₀, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ T * 2 ^ T / (den * D)),
        abs_sub_comm]
      calc τ * |(den : ℝ) - D| * (2 ^ T * 2 ^ T / (den * D)) ≤ 1 * (e + 1.505) * 0.2513 := by gcongr
        _ = _ := by ring
  have cut : |(halfStep T t : ℝ) - t * 2 ^ T / den| ≤ 1 := by
    unfold halfStep
    rw [abs_le]; constructor <;> linarith
  calc _ = |((halfStep T t : ℝ) - t * 2 ^ T / den) + ((t : ℝ) * 2 ^ T / den - τ * 2 ^ T * 2 ^ T / D)| := by
        congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 + (0.5026 * e + 0.2513 * (e + 1.505)) := add_le_add cut main
    _ ≤ 6 := by nlinarith

/-- Three steps from j/8: within 6 units of tan(θ/8), which is at most 1/8, where 8θ = atan(j/8). -/
theorem halfSteps_err {T : ℕ} (hT : 40 ≤ T) {j : ℕ} (hj : j ≤ 8) :
    |(((halfStep T)^[3] (j * 2 ^ T / 8) : ℕ) : ℝ) - halfTan (halfTan (halfTan (j / 8))) * 2 ^ T| ≤ 6
      ∧ 0 ≤ halfTan (halfTan (halfTan (j / 8 : ℝ))) ∧ halfTan (halfTan (halfTan (j / 8 : ℝ))) ≤ 1 / 8
      ∧ 8 * arctan (halfTan (halfTan (halfTan (j / 8 : ℝ)))) = arctan (j / 8) := by
  have j₀ : (0 : ℝ) ≤ j / 8 := by positivity
  have j₁ : (j : ℝ) / 8 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hj
  obtain ⟨a₀, a₁⟩ := halfTan_mem j₀
  obtain ⟨b₀, b₁⟩ := halfTan_mem a₀
  obtain ⟨c₀, c₁⟩ := halfTan_mem b₀
  have e₀ : |((j * 2 ^ T / 8 : ℕ) : ℝ) - j / 8 * 2 ^ T| ≤ 0 := by
    have d : 8 ∣ j * 2 ^ T :=
      Dvd.dvd.mul_left (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)) j
    rw [Nat.cast_div d (by norm_num)]; push_cast; rw [sub_eq_zero.2 (by ring)]; simp
  have s₁ := halfStep_err hT j₀ j₁ (by norm_num) e₀
  have s₂ := halfStep_err hT a₀ (by linarith) le_rfl s₁
  have s₃ := halfStep_err hT b₀ (by linarith) le_rfl s₂
  refine ⟨s₃, c₀, by linarith, ?_⟩
  have h₁ := halfTan_arctan (j / 8 : ℝ)
  have h₂ := halfTan_arctan (halfTan (j / 8 : ℝ))
  have h₃ := halfTan_arctan (halfTan (halfTan (j / 8 : ℝ)))
  linarith

theorem oddPow_le {T x x2 : ℕ} (h : 63 * x2 ≤ 2 ^ T) (k : ℕ) : 63 ^ k * oddPow T x x2 k ≤ x := by
  induction k with
  | zero => simp [oddPow]
  | succ k ih =>
    rw [oddPow, pow_succ, mul_assoc]
    refine le_trans (Nat.mul_le_mul_left (63 ^ k) ?_) ih
    calc 63 * (oddPow T x x2 k * x2 / 2 ^ T) ≤ 63 * (oddPow T x x2 k * x2) / 2 ^ T := Nat.mul_div_le_mul_div_assoc _ _ _
      _ ≤ oddPow T x x2 k * 2 ^ T / 2 ^ T := by
        refine Nat.div_le_div_right ?_
        calc 63 * (oddPow T x x2 k * x2) = oddPow T x x2 k * (63 * x2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = oddPow T x x2 k := Nat.mul_div_cancel _ (by positivity)

/-- The powers of `odd_series`: within 6 units at first, then 1.5. -/
theorem oddPow_err {T x x2 : ℕ} (hT : 40 ≤ T) {τ : ℝ} (τ₀ : 0 ≤ τ) (τ₁ : τ ≤ 1 / 8) (hx : |(x : ℝ) - τ * 2 ^ T| ≤ 6)
    (h2 : |(x2 : ℝ) - τ ^ 2 * 2 ^ T| ≤ 2.6) (k : ℕ) :
    |(oddPow T x x2 k : ℝ) - τ ^ (2 * k + 1) * 2 ^ T| ≤ if k = 0 then 6 else 1.5 := by
  have B₀ : (2 : ℝ) ^ 40 ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT
  have Bp : (0 : ℝ) < 2 ^ T := by positivity
  have x2B : (x2 : ℝ) / 2 ^ T ≤ 0.0157 := by
    rw [div_le_iff₀ Bp]
    have := (abs_le.1 h2).2
    have : τ ^ 2 ≤ (1 / 8) ^ 2 := by gcongr
    have : τ ^ 2 * 2 ^ T ≤ (1 / 8) ^ 2 * 2 ^ T := by gcongr
    linarith
  induction k with
  | zero => simpa [oddPow] using hx
  | succ k ih =>
    rw [ite_eq_right (by omega)]
    have ε : |(oddPow T x x2 k : ℝ) - τ ^ (2 * k + 1) * 2 ^ T| ≤ 6 := by
      refine ih.trans ?_; split_ifs <;> norm_num
    have hq := natDiv_near (oddPow T x x2 k * x2) (d := 2 ^ T) (by positivity)
    push_cast at hq
    rw [oddPow]
    have τk : τ ^ (2 * k + 1) ≤ 1 / 8 := (pow_le_of_le_one τ₀ (by linarith) (by omega)).trans τ₁
    have τk₀ : 0 ≤ τ ^ (2 * k + 1) := by positivity
    have e : (oddPow T x x2 k : ℝ) * x2 / 2 ^ T - τ ^ (2 * (k + 1) + 1) * 2 ^ T
        = ((oddPow T x x2 k : ℝ) - τ ^ (2 * k + 1) * 2 ^ T) * (x2 / 2 ^ T)
          + τ ^ (2 * k + 1) * ((x2 : ℝ) - τ ^ 2 * 2 ^ T) := by
      field_simp; ring
    have m : |(oddPow T x x2 k : ℝ) * x2 / 2 ^ T - τ ^ (2 * (k + 1) + 1) * 2 ^ T| ≤ 6 * 0.0157 + 1 / 8 * 2.6 := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x2 / 2 ^ T)]
        exact mul_le_mul ε x2B (by positivity) (by norm_num)
      · rw [abs_mul, abs_of_nonneg τk₀]
        exact mul_le_mul τk h2 (abs_nonneg _) (by norm_num)
    have : |((oddPow T x x2 k * x2 / 2 ^ T : ℕ) : ℝ) - oddPow T x x2 k * x2 / 2 ^ T| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc _ = |(((oddPow T x x2 k * x2 / 2 ^ T : ℕ) : ℝ) - oddPow T x x2 k * x2 / 2 ^ T)
          + ((oddPow T x x2 k : ℝ) * x2 / 2 ^ T - τ ^ (2 * (k + 1) + 1) * 2 ^ T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1.5 := by linarith

theorem geom_half (n : ℕ) : ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have : ∑ k ∈ range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [this]; have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

/-- **`odd_series`** at tan(θ/8) known within 6 units, at scale `2^T`: within `0.3·T + 9`. -/
theorem oddSeries_err {T x : ℕ} (hT : 40 ≤ T) {τ : ℝ} (τ₀ : 0 ≤ τ) (τ₁ : τ ≤ 1 / 8) (hx : |(x : ℝ) - τ * 2 ^ T| ≤ 6) :
    |(oddSeries T x (x * x / 2 ^ T) (T + 1) : ℝ) - arctan τ * 2 ^ T| ≤ 0.3 * T + 9 := by
  have B₀ : (2 : ℝ) ^ 40 ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT
  have Bp : (0 : ℝ) < 2 ^ T := by positivity
  set x2 := x * x / 2 ^ T with hx2
  -- x² within 2.6 units
  have h2 : |(x2 : ℝ) - τ ^ 2 * 2 ^ T| ≤ 2.6 := by
    have hm := natDiv_near (x * x) (d := 2 ^ T) (by positivity)
    push_cast at hm
    have xB : |(x : ℝ) + τ * 2 ^ T| ≤ 0.25 * 2 ^ T + 6 := by
      have : |(x : ℝ) + τ * 2 ^ T| ≤ |(x : ℝ) - τ * 2 ^ T| + |2 * (τ * 2 ^ T)| := by
        calc _ = |((x : ℝ) - τ * 2 ^ T) + 2 * (τ * 2 ^ T)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ τ * 2 ^ T)] at this
      have : τ * 2 ^ T ≤ 1 / 8 * 2 ^ T := by gcongr
      linarith
    have sq : |(x : ℝ) * x / 2 ^ T - τ ^ 2 * 2 ^ T| ≤ 1.6 := by
      have q : (x : ℝ) * x / 2 ^ T - τ ^ 2 * 2 ^ T = ((x - τ * 2 ^ T) * (x + τ * 2 ^ T)) / 2 ^ T := by
        field_simp; ring
      rw [q, abs_div, abs_of_pos Bp, abs_mul, div_le_iff₀ Bp]
      calc _ ≤ (6 : ℝ) * (0.25 * 2 ^ T + 6) := by gcongr
        _ ≤ _ := by linarith
    have : |(x2 : ℝ) - x * x / 2 ^ T| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ = |((x2 : ℝ) - x * x / 2 ^ T) + ((x : ℝ) * x / 2 ^ T - τ ^ 2 * 2 ^ T)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the powers vanish from K on
  set K := T / 5 + 1 with hK
  have small : 63 * x2 ≤ 2 ^ T := by
    have : (63 : ℝ) * x2 ≤ 2 ^ T := by
      have := (abs_le.1 h2).2
      have : τ ^ 2 * 2 ^ T ≤ (1 / 8) ^ 2 * 2 ^ T := by gcongr
      linarith
    exact_mod_cast this
  have xT : x < 2 ^ T := by
    have : (x : ℝ) < 2 ^ T := by
      have := (abs_le.1 hx).2
      have : τ * 2 ^ T ≤ 1 / 8 * 2 ^ T := by gcongr
      linarith
    exact_mod_cast this
  have big : ∀ k, K ≤ k → 2 ^ T < 63 ^ k := fun k hk => by
    calc 2 ^ T ≤ 2 ^ (5 * (T / 5) + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 32 ^ (T / 5) * 32 := by rw [pow_add, pow_mul]; norm_num
      _ < 63 ^ (T / 5) * 63 := by
        have : 32 ^ (T / 5) ≤ 63 ^ (T / 5) := Nat.pow_le_pow_left (by norm_num) _
        have : 0 < 63 ^ (T / 5) := by positivity
        nlinarith
      _ = 63 ^ K := by rw [hK, pow_succ]
      _ ≤ 63 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have zero : ∀ k, K ≤ k → oddPow T x x2 k = 0 := fun k hk => by
    have h₁ := oddPow_le small (x := x) k
    have h₂ := big k hk
    by_contra hc
    have : 63 ^ k ≤ 63 ^ k * oddPow T x x2 k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)
    omega
  -- each term
  have term : ∀ k, |((oddPow T x x2 k / (2 * k + 1) : ℕ) : ℝ) - τ ^ (2 * k + 1) * 2 ^ T / (2 * k + 1)|
      ≤ (if k < K then 1.5 else 0) + (if k = 0 then 5.5 else 0) + (1 / 2) ^ (k + 1) := fun k => by
    have d₀ : (0 : ℝ) < 2 * k + 1 := by positivity
    have d₁ : (1 : ℝ) ≤ 2 * k + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                                        linarith
    by_cases hk : K ≤ k
    · rw [zero k hk, Nat.zero_div, Nat.cast_zero, zero_sub, abs_neg, ite_eq_right (by omega), ite_eq_right (by omega),
        abs_of_nonneg (by positivity)]
      -- τ^(2k+1)·2^T ≤ 2^T/8^(2k+1) ≤ 2^-(k+1), as 32^k ≥ 2^T
      have p₁ : τ ^ (2 * k + 1) ≤ (1 / 8) ^ (2 * k + 1) := by gcongr
      have p₂ : (2 : ℝ) ^ T ≤ 32 ^ k := by
        have : 2 ^ T ≤ 32 ^ k := by
          calc 2 ^ T ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 32 ^ k := by rw [pow_mul]; norm_num
        exact_mod_cast this
      calc τ ^ (2 * k + 1) * 2 ^ T / (2 * k + 1) ≤ τ ^ (2 * k + 1) * 2 ^ T := div_le_self (by positivity) d₁
        _ ≤ (1 / 8) ^ (2 * k + 1) * 32 ^ k := by gcongr
        _ = (1 / 2) ^ (k + 1) * (1 / 4) := by
          rw [pow_succ, pow_mul, mul_right_comm, ← mul_pow]; norm_num; ring
        _ ≤ 0 + 0 + (1 / 2) ^ (k + 1) := by
          have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
          linarith
    · rw [ite_eq_left (by omega)]
      have ε := oddPow_err hT τ₀ τ₁ hx h2 k
      have hq := natDiv_near (oddPow T x x2 k) (d := 2 * k + 1) (by omega)
      push_cast at hq
      have c : |((oddPow T x x2 k / (2 * k + 1) : ℕ) : ℝ) - oddPow T x x2 k / (2 * k + 1)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have q : |(oddPow T x x2 k : ℝ) / (2 * k + 1) - τ ^ (2 * k + 1) * 2 ^ T / (2 * k + 1)|
          ≤ if k = 0 then 6 else 0.5 := by
        rw [← sub_div, abs_div, abs_of_pos d₀, div_le_iff₀ d₀]
        split_ifs at ε ⊢ with h₀
        · subst h₀; norm_num at ε ⊢; exact ε
        · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h₀
          nlinarith
      have h₃ : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
      calc _ = |(((oddPow T x x2 k / (2 * k + 1) : ℕ) : ℝ) - oddPow T x x2 k / (2 * k + 1))
            + ((oddPow T x x2 k : ℝ) / (2 * k + 1) - τ ^ (2 * k + 1) * 2 ^ T / (2 * k + 1))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by split_ifs at q ⊢ <;> linarith
  -- the sum
  have tail := atan_sub_atanSum (T + 1) τ₀
  have tail' : |arctan τ - atanSum (T + 1) τ| * 2 ^ T ≤ 1 / 500 := by
    refine (mul_le_mul_of_nonneg_right tail Bp.le).trans ?_
    have : τ ^ (2 * (T + 1) + 1) ≤ (1 / 8) ^ (2 * (T + 1) + 1) := by gcongr
    have p : (2 : ℝ) ^ T * (1 / 8) ^ (2 * (T + 1) + 1) ≤ (1 / 2) ^ 9 := by
      rw [show 2 * (T + 1) + 1 = 2 * T + 3 by ring, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
      have : (2 * (1 / 8 : ℝ) ^ 2) ^ T ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc _ ≤ 1 * (1 / 8 : ℝ) ^ 3 := by gcongr
        _ ≤ _ := by norm_num
    have d : (1 : ℝ) ≤ 2 * ((T + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    calc τ ^ (2 * (T + 1) + 1) / (2 * ((T + 1 : ℕ) : ℝ) + 1) * 2 ^ T ≤ τ ^ (2 * (T + 1) + 1) * 2 ^ T := by
          gcongr; exact div_le_self (by positivity) d
      _ ≤ (1 / 8) ^ (2 * (T + 1) + 1) * 2 ^ T := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact p.trans (by norm_num)
  have e : (oddSeries T x x2 (T + 1) : ℝ) - atanSum (T + 1) τ * 2 ^ T
      = ∑ k ∈ range (T + 1), (-1) ^ k * (((oddPow T x x2 k / (2 * k + 1) : ℕ) : ℝ)
        - τ ^ (2 * k + 1) * 2 ^ T / (2 * k + 1)) := by
    unfold oddSeries atanSum
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have S₁ : |(oddSeries T x x2 (T + 1) : ℝ) - atanSum (T + 1) τ * 2 ^ T| ≤ 1.5 * K + 5.5 + 1 := by
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ k ∈ range (T + 1), |(-1 : ℝ) ^ k * (((oddPow T x x2 k / (2 * k + 1) : ℕ) : ℝ)
        - τ ^ (2 * k + 1) * 2 ^ T / (2 * k + 1))| ≤ (if k < K then 1.5 else 0) + (if k = 0 then 5.5 else 0)
          + (1 / 2) ^ (k + 1) := fun k _ => by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact term k
    refine (sum_le_sum pt).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have a₁ : ∑ k ∈ range (T + 1), (if k < K then (1.5 : ℝ) else 0) ≤ 1.5 * K := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have : ((range (T + 1)).filter (· < K)).card ≤ K := by
        calc _ ≤ (range K).card := card_le_card fun k hk => by simp at hk ⊢; omega
          _ = K := card_range K
      have : (((range (T + 1)).filter (· < K)).card : ℝ) ≤ K := by exact_mod_cast this
      linarith
    have a₂ : ∑ k ∈ range (T + 1), (if k = 0 then (5.5 : ℝ) else 0) = 5.5 := by
      rw [sum_ite_eq' (range (T + 1)) 0 (fun _ => (5.5 : ℝ))]; simp
    have a₃ := geom_half (T + 1)
    linarith
  have K₁ : (K : ℝ) ≤ T / 5 + 1 := by
    rw [hK]; push_cast
    have : ((T / 5 : ℕ) : ℝ) ≤ T / 5 := Nat.cast_div_le
    linarith
  calc _ = |((oddSeries T x x2 (T + 1) : ℝ) - atanSum (T + 1) τ * 2 ^ T) - (arctan τ - atanSum (T + 1) τ) * 2 ^ T| := by
        congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ (1.5 * K + 5.5 + 1) + 1 / 500 := by rw [abs_mul, abs_of_pos Bp]; linarith
    _ ≤ _ := by linarith

/-- **`atan_eighths`** for j ≤ 8, at scales from 2^24 to 2^8192: within one unit. -/
theorem atanEighths_err {S j : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 8192) (hj : j ≤ 8) :
    |(atanEighths S j : ℝ) - arctan (j / 8) * 2 ^ S| ≤ 1 := by
  obtain ⟨h₁, τ₀, τ₁, h₈⟩ := halfSteps_err (T := S + 16) (by omega) hj
  set τ := halfTan (halfTan (halfTan (j / 8 : ℝ)))
  set t := (halfStep (S + 16))^[3] (j * 2 ^ (S + 16) / 8)
  have o := oddSeries_err (T := S + 16) (by omega) τ₀ τ₁ h₁
  have n := nearDiv_err (8 * oddSeries (S + 16) t (t * t / 2 ^ (S + 16)) (S + 16 + 1)) (d := 2 ^ 16) (by norm_num)
  have key : atanEighths S j = nearDiv (8 * oddSeries (S + 16) t (t * t / 2 ^ (S + 16)) (S + 16 + 1)) (2 ^ 16) := rfl
  rw [key]
  simp only [Int.cast_mul, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at n
  set σ := (oddSeries (S + 16) t (t * t / 2 ^ (S + 16)) (S + 16 + 1) : ℝ)
  have T₁ : ((S + 16 : ℕ) : ℝ) ≤ 8208 := by exact_mod_cast (by omega : S + 16 ≤ 8208)
  have e : 8 * σ / 2 ^ 16 - arctan (j / 8) * 2 ^ S = 8 * (σ - arctan τ * 2 ^ (S + 16)) / 2 ^ 16 := by
    rw [← h₈, pow_add]; field_simp
  have m : |8 * σ / 2 ^ 16 - arctan (j / 8) * 2 ^ S| ≤ 1 / 2 := by
    rw [e, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16),
      div_le_iff₀ (by norm_num)]
    have : 0.3 * ((S + 16 : ℕ) : ℝ) + 9 ≤ 0.3 * 8208 + 9 := by linarith
    push_cast at o this
    nlinarith
  calc _ = |((nearDiv (8 * oddSeries (S + 16) t (t * t / 2 ^ (S + 16)) (S + 16 + 1)) (2 ^ 16) : ℝ) - 8 * σ / 2 ^ 16)
        + (8 * σ / 2 ^ 16 - arctan (j / 8) * 2 ^ S)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add n m
    _ = 1 := by norm_num

/-! ## The reductions -/

theorem roundedDiv_zero (m : Mode) (d : ℕ) : roundedDiv m 0 d = 0 := by
  simp [roundedDiv, classify, roundsAway, signed]

theorem arctan_add_step {C U τ : ℝ} (hC : |C| ≤ 1) (hτC : 0 ≤ τ * C) (hU : U = (τ - C) / (1 + τ * C)) (hU' : |U| < 1) :
    arctan C + arctan U = arctan τ := by
  have d₀ : 0 < 1 + τ * C := by linarith
  have cu : C * U < 1 := by
    have : |C * U| < 1 := by
      rw [abs_mul]
      calc |C| * |U| ≤ 1 * |U| := by gcongr
        _ < 1 := by linarith
    exact (abs_lt.1 this).2
  rw [arctan_add cu]
  congr 1
  have dne : 1 + τ * C ≠ 0 := by linarith
  have hU2 : U * (1 + τ * C) = τ - C := by rw [hU]; exact div_mul_cancel₀ _ dne
  have e₁ : 1 - C * U = (1 + C ^ 2) / (1 + τ * C) := by
    rw [eq_div_iff dne]; linear_combination (-C) * hU2
  have e₂ : C + U = τ * (1 + C ^ 2) / (1 + τ * C) := by
    rw [eq_div_iff dne]; linear_combination hU2
  rw [e₁, e₂]
  have : (1 + C ^ 2) ≠ 0 := by positivity
  field_simp

/-- **`atan_fixed`** for |τ| ≤ 1 known within `dt ≤ 7` units: within `dt + 5`. -/
theorem atanFixed_err {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 8192) {t : ℤ} {τ dt : ℝ} (hτ : |τ| ≤ 1) (hdt : dt ≤ 7)
    (ht : |(t : ℝ) - τ * 2 ^ S| ≤ dt) : |(atanFixed S t : ℝ) - arctan τ * 2 ^ S| ≤ dt + 5 := by
  have B₀ : (16777216 : ℝ) ≤ 2 ^ S := scale_big hS
  have Bp : (0 : ℝ) < 2 ^ S := by positivity
  have dt₀ : 0 ≤ dt := (abs_nonneg _).trans ht
  have e8 : (2 : ℝ) ^ (S - 3) * 8 = 2 ^ S := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  set j := nearDiv t (2 ^ (S - 3)) with hj
  have hj' := nearDiv_err t (d := 2 ^ (S - 3)) (by positivity)
  rw [← hj] at hj'
  push_cast at hj'
  have j8 : |(j : ℝ) - 8 * t / 2 ^ S| ≤ 1 / 2 := by
    rw [← e8] at *
    calc _ = |(j : ℝ) - t / 2 ^ (S - 3)| := by congr 1; field_simp
      _ ≤ _ := hj'
  have tB : |(t : ℝ)| ≤ 2 ^ S + dt := by
    have : |(t : ℝ)| ≤ |τ * 2 ^ S| + |(t : ℝ) - τ * 2 ^ S| := by
      calc |(t : ℝ)| = |τ * 2 ^ S + ((t : ℝ) - τ * 2 ^ S)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_pos Bp] at this
    have : |τ| * 2 ^ S ≤ 1 * 2 ^ S := by gcongr
    linarith
  have tB8 : |8 * (t : ℝ) / 2 ^ S| ≤ 8.001 := by
    rw [abs_div, abs_mul, abs_of_pos Bp, div_le_iff₀ Bp]; norm_num; linarith
  have j₈ : |j| ≤ 8 := by
    have : |(j : ℝ)| < 9 := by
      have := abs_sub_abs_le_abs_sub (j : ℝ) (8 * t / 2 ^ S)
      linarith
    have : |j| < 9 := by exact_mod_cast this
    omega
  set C : ℝ := j / 8 with hC
  have C₁ : |C| ≤ 1 := by
    rw [hC, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_one (by norm_num)]; exact_mod_cast j₈
  have c_eq : ((j * 2 ^ (S - 3) : ℤ) : ℝ) = C * 2 ^ S := by
    push_cast; rw [hC, ← e8]; ring
  -- t and c have one sign, and so have τ and C
  have tC : 0 ≤ (t : ℝ) * C := by
    rcases lt_trichotomy j 0 with h | h | h
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have : 8 * (t : ℝ) / 2 ^ S < 0 := by linarith [(abs_le.1 j8).1, (abs_le.1 j8).2]
      have : (t : ℝ) < 0 := by
        by_contra hc; push Not at hc; have : 0 ≤ 8 * (t : ℝ) / 2 ^ S := by positivity
        linarith
      rw [hC]; nlinarith
    · rw [hC, h]; simp
    · have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have : 0 < 8 * (t : ℝ) / 2 ^ S := by linarith [(abs_le.1 j8).1, (abs_le.1 j8).2]
      have : (0 : ℝ) < t := by
        by_contra hc; push Not at hc
        have : 8 * (t : ℝ) / 2 ^ S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) Bp.le
        linarith
      rw [hC]; nlinarith
  have τC₀ : |τ - C| ≤ 1 / 16 + dt / 2 ^ S := by
    have h₁ : |τ - (t : ℝ) / 2 ^ S| ≤ dt / 2 ^ S := by
      rw [show τ - (t : ℝ) / 2 ^ S = -(((t : ℝ) - τ * 2 ^ S) / 2 ^ S) by field_simp; ring, abs_neg, abs_div,
        abs_of_pos Bp]
      exact div_le_div_of_nonneg_right ht Bp.le
    have h₂ : |(t : ℝ) / 2 ^ S - C| ≤ 1 / 16 := by
      rw [hC, show (t : ℝ) / 2 ^ S - j / 8 = -((j - 8 * t / 2 ^ S) / 8) by ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    calc _ = |(τ - (t : ℝ) / 2 ^ S) + ((t : ℝ) / 2 ^ S - C)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have small : dt / 2 ^ S ≤ 1 / 2000000 := by
    rw [div_le_iff₀ Bp]; linarith
  have τC : 0 ≤ τ * C := by
    rcases eq_or_ne C 0 with h | h
    · rw [h, mul_zero]
    · have : 1 / 8 ≤ |C| := by
        rw [hC, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have : j ≠ 0 := fun h' => h (by rw [hC, h']; simp)
        have : (1 : ℝ) ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
        linarith
      -- τ has C's sign, being within 1/16 and a hair of it
      rcases le_total 0 C with hc | hc
      · rw [abs_of_nonneg hc] at this
        have := (abs_le.1 τC₀).1
        nlinarith
      · rw [abs_of_nonpos hc] at this
        have := (abs_le.1 τC₀).2
        nlinarith
  have d₀ : 1 ≤ 1 + τ * C := by linarith
  set U := (τ - C) / (1 + τ * C) with hU
  have U₁ : |U| ≤ 0.0627 := by
    rw [hU, abs_div, abs_of_pos (show (0 : ℝ) < 1 + τ * C by linarith),
      div_le_iff₀ (show (0 : ℝ) < 1 + τ * C by linarith)]
    linarith
  -- the denominator and the quotient
  set m := truncDiv (t * (j * 2 ^ (S - 3))) (2 ^ S) with hm
  have tc₀ : 0 ≤ t * (j * 2 ^ (S - 3)) := by
    have : (0 : ℝ) ≤ ((t * (j * 2 ^ (S - 3)) : ℤ) : ℝ) := by
      push_cast; rw [show (j : ℝ) * 2 ^ (S - 3) = C * 2 ^ S by rw [hC, ← e8]; ring]
      have : (0 : ℝ) ≤ t * C * 2 ^ S := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨m₀, -⟩ := truncDiv_nonneg tc₀ (d := 2 ^ S) (by positivity)
  have mE := truncDiv_err (t * (j * 2 ^ (S - 3))) (d := 2 ^ S) (by positivity)
  rw [← hm] at mE
  push_cast at mE
  rw [show (t : ℝ) * (j * 2 ^ (S - 3)) = t * C * 2 ^ S by rw [hC, ← e8]; ring] at mE
  have mE' : |(m : ℝ) - τ * C * 2 ^ S| ≤ 1 + dt := by
    have : |(t : ℝ) * C * 2 ^ S / 2 ^ S - τ * C * 2 ^ S| ≤ dt := by
      rw [show (t : ℝ) * C * 2 ^ S / 2 ^ S - τ * C * 2 ^ S = C * ((t : ℝ) - τ * 2 ^ S) by field_simp, abs_mul]
      calc |C| * |(t : ℝ) - τ * 2 ^ S| ≤ 1 * dt := by gcongr
        _ = dt := one_mul dt
    calc _ = |((m : ℝ) - t * C * 2 ^ S / 2 ^ S) + ((t : ℝ) * C * 2 ^ S / 2 ^ S - τ * C * 2 ^ S)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  set den := 2 ^ S + m with hden
  have den₁ : (2 : ℝ) ^ S ≤ den := by rw [hden]; push_cast; linarith [(by exact_mod_cast m₀ : (0 : ℝ) ≤ m)]
  have den₀ : 0 < den.toNat := by
    have : (0 : ℝ) < den := by linarith
    have : 0 < den := by exact_mod_cast this
    omega
  have den_cast : ((den.toNat : ℕ) : ℝ) = den := by
    have : (0 : ℤ) < 2 ^ S := by positivity
    have h := Int.toNat_of_nonneg (show 0 ≤ den by omega)
    exact_mod_cast h
  set u := truncDiv ((t - j * 2 ^ (S - 3)) * 2 ^ S) den.toNat with hu
  have uE := truncDiv_err ((t - j * 2 ^ (S - 3)) * 2 ^ S) den₀
  rw [← hu, den_cast] at uE
  push_cast at uE
  rw [show (j : ℝ) * 2 ^ (S - 3) = C * 2 ^ S by rw [hC, ← e8]; ring] at uE
  have uU : |(u : ℝ) - U * 2 ^ S| ≤ dt + 1.51 := by
    set D := (1 + τ * C) * 2 ^ S with hD
    have D₁ : (2 : ℝ) ^ S ≤ D := by nlinarith
    have δ : |D - (den : ℝ)| ≤ 1 + dt := by
      rw [hden]; push_cast
      rw [show (1 + τ * C) * 2 ^ S - (2 ^ S + (m : ℝ)) = -((m : ℝ) - τ * C * 2 ^ S) by ring, abs_neg]; exact mE'
    have split : ((t : ℝ) - C * 2 ^ S) * 2 ^ S / den - U * 2 ^ S
        = ((t : ℝ) - τ * 2 ^ S) * (2 ^ S / den) + (τ - C) * (D - den) * (2 ^ S * 2 ^ S / (den * D)) := by
      have : (den : ℝ) ≠ 0 := by linarith
      have : D ≠ 0 := by linarith
      have : 1 + τ * C ≠ 0 := by linarith
      have : 1 + C * τ ≠ 0 := by rw [mul_comm]; linarith
      rw [hU, hD]; field_simp; ring
    have k₁ : (2 : ℝ) ^ S / den ≤ 1 := by rw [div_le_one (by linarith)]; exact den₁
    have k₂ : (2 : ℝ) ^ S * 2 ^ S / (den * D) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact mul_le_mul den₁ D₁ Bp.le (by linarith)
    have q : |((t : ℝ) - C * 2 ^ S) * 2 ^ S / den - U * 2 ^ S| ≤ dt + 0.51 := by
      rw [split]
      refine (abs_add_le _ _).trans ?_
      have a₁ : |((t : ℝ) - τ * 2 ^ S) * (2 ^ S / den)| ≤ dt := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ S / den)]
        calc _ ≤ dt * 1 := mul_le_mul ht k₁ (by positivity) dt₀
          _ = dt := mul_one dt
      have a₂ : |(τ - C) * (D - den) * (2 ^ S * 2 ^ S / (den * D))| ≤ 0.51 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ S * 2 ^ S / (den * D))]
        have h₁ : |τ - C| ≤ 1 / 16 + 1 / 2000000 := by linarith
        have h₂ : |D - (den : ℝ)| ≤ 1 + 7 := by linarith
        calc _ ≤ (1 / 16 + 1 / 2000000) * (1 + 7) * 1 :=
              mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) k₂ (by positivity) (by norm_num)
          _ ≤ 0.51 := by norm_num
      linarith
    calc _ = |((u : ℝ) - ((t : ℝ) - C * 2 ^ S) * 2 ^ S / den) + (((t : ℝ) - C * 2 ^ S) * 2 ^ S / den - U * 2 ^ S)| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have a := atanSeries_err (by omega) U₁ (by linarith) uU
  -- the table
  have tab := atanEighths_err hS hS' (j := j.natAbs) (by have := Int.abs_eq_natAbs j; omega)
  have arcC : |((if j < 0 then -atanEighths S j.natAbs else atanEighths S j.natAbs : ℤ) : ℝ) - arctan C * 2 ^ S| ≤ 1 := by
    split_ifs with h
    · have : ((j.natAbs : ℕ) : ℝ) = -j := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      rw [this] at tab
      rw [hC, show (-(j : ℝ)) / 8 = -(j / 8) by ring, arctan_neg] at *
      push_cast
      rw [show -(atanEighths S j.natAbs : ℝ) - arctan (j / 8) * 2 ^ S
          = -((atanEighths S j.natAbs : ℝ) - -arctan (j / 8) * 2 ^ S) by ring, abs_neg]
      exact tab
    · have : ((j.natAbs : ℕ) : ℝ) = j := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.1 h)]
      rw [this] at tab
      exact tab
  have sum := arctan_add_step C₁ τC hU (by linarith)
  unfold atanFixed
  dsimp only
  rw [← hj, ← hm, ← hden, ← hu]
  push_cast
  rw [← sum]
  calc _ = |(((if j < 0 then -atanEighths S j.natAbs else atanEighths S j.natAbs : ℤ) : ℝ) - arctan C * 2 ^ S)
        + ((atanSeries S u : ℝ) - arctan U * 2 ^ S)| := by
        congr 1; push_cast; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 + (dt + 1.51 + 2) := add_le_add arcC a
    _ ≤ dt + 5 := by linarith

/-- The step of `atan_exact` from the top bits: within 2^-55 of p/q, for p ≤ q. -/
theorem top_ratio {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    0 < q / 2 ^ (q.size - 58) ∧ p / 2 ^ (q.size - 58) ≤ q / 2 ^ (q.size - 58)
      ∧ |((p / 2 ^ (q.size - 58) : ℕ) : ℝ) / (q / 2 ^ (q.size - 58) : ℕ) - p / q| ≤ 1 / 2 ^ 55 := by
  set sh := q.size - 58 with hsh
  have mono : p / 2 ^ sh ≤ q / 2 ^ sh := Nat.div_le_div_right hpq
  rcases Nat.eq_zero_or_pos sh with h | h
  · rw [h, pow_zero, Nat.div_one, Nat.div_one]
    refine ⟨hq, hpq, ?_⟩
    rw [sub_self, abs_zero]; positivity
  · have big : 2 ^ (sh + 57) ≤ q := Nat.lt_size.1 (by omega)
    have Q₁ : 2 ^ 57 ≤ q / 2 ^ sh := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, add_comm]; exact big
    refine ⟨lt_of_lt_of_le (by positivity) Q₁, mono, ?_⟩
    have hp := natDiv_near p (d := 2 ^ sh) (by positivity)
    have hq' := natDiv_near q (d := 2 ^ sh) (by positivity)
    push_cast at hp hq'
    set P := (p : ℝ) / 2 ^ sh
    set Q := (q : ℝ) / 2 ^ sh
    have Q₁' : (2 : ℝ) ^ 57 ≤ ((q / 2 ^ sh : ℕ) : ℝ) := by exact_mod_cast Q₁
    have PQ : P ≤ Q := by
      have : (p : ℝ) ≤ q := by exact_mod_cast hpq
      exact div_le_div_of_nonneg_right this (by positivity)
    have e : (p : ℝ) / q = P / Q := by
      rw [div_div_div_cancel_right₀ (by positivity : (2 : ℝ) ^ sh ≠ 0)]
    rw [e]
    set a := ((p / 2 ^ sh : ℕ) : ℝ)
    set c := ((q / 2 ^ sh : ℕ) : ℝ)
    have c₀ : 0 < c := lt_of_lt_of_le (by positivity) Q₁'
    have Q₀ : 0 < Q := by linarith
    have split : a / c - P / Q = (a - P) / c + P * (Q - c) / (c * Q) := by field_simp; ring
    rw [split]
    have r₁ : |(a - P) / c| ≤ 1 / c := by
      rw [abs_div, abs_of_pos c₀]; gcongr; rw [abs_le]; constructor <;> linarith
    have r₂ : |P * (Q - c) / (c * Q)| ≤ 1 / c := by
      have P₀ : 0 ≤ P := by positivity
      rw [abs_div, abs_mul, abs_of_nonneg P₀, abs_of_pos (by positivity : 0 < c * Q), div_le_div_iff₀ (by positivity) c₀]
      have : |Q - c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc P * |Q - c| * c ≤ Q * 1 * c := by gcongr
        _ = 1 * (c * Q) := by ring
    have : 1 / c ≤ 1 / 2 ^ 57 := by gcongr
    calc _ ≤ |(a - P) / c| + |P * (Q - c) / (c * Q)| := abs_add_le _ _
      _ ≤ 1 / 2 ^ 57 + 1 / 2 ^ 57 := by linarith
      _ ≤ _ := by norm_num

/-- **`atan_exact`** of n/d, `d > 0`, at scales from 2^24 to 2^8192: within 5 units. -/
theorem atanExact_err {S : ℕ} (hS : 24 ≤ S) (hS' : S ≤ 8192) {n d : ℤ} (hd : 0 < d) :
    |(atanExact S n d : ℝ) - arctan ((n : ℝ) / d) * 2 ^ S| ≤ 5 := by
  have Bp : (0 : ℝ) < 2 ^ S := by positivity
  set N := n.natAbs with hN
  set D := d.natAbs with hD
  have D₀ : 0 < D := by omega
  have Dd : (D : ℝ) = d := by rw [hD, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hd)]
  have Nn : (N : ℝ) = |(n : ℝ)| := by rw [hN, Nat.cast_natAbs, Int.cast_abs]
  -- the quotient at most 1 and its arctan
  set p := if D < N then D else N with hp
  set q := if D < N then N else D with hq
  have q₀ : 0 < q := by rw [hq]; split_ifs <;> omega
  have pq : p ≤ q := by rw [hp, hq]; split_ifs <;> omega
  obtain ⟨qh₀, mono, top⟩ := top_ratio q₀ pq
  set sh := q.size - 58
  set ph := p / 2 ^ sh
  set qh := q / 2 ^ sh
  set j := (16 * ph + qh) / (2 * qh) with hj
  have q₀' : (0 : ℝ) < q := by exact_mod_cast q₀
  have qh₀' : (0 : ℝ) < qh := by exact_mod_cast qh₀
  set ρ : ℝ := p / q with hρ
  have ρ₀ : 0 ≤ ρ := by positivity
  have ρ₁ : ρ ≤ 1 := by rw [hρ, div_le_one q₀']; exact_mod_cast pq
  -- j = round(8·ph/qh)
  have j₁ : 2 * qh * j ≤ 16 * ph + qh := by rw [hj, mul_comm]; exact Nat.div_mul_le_self _ _
  have j₂ : 16 * ph + qh < 2 * qh * (j + 1) := by
    have := Nat.lt_div_mul_add (a := 16 * ph + qh) (b := 2 * qh) (by omega)
    rw [← hj] at this
    calc _ < j * (2 * qh) + 2 * qh := this
      _ = _ := by ring
  have j₁' : 2 * (qh : ℝ) * j ≤ 16 * ph + qh := by exact_mod_cast j₁
  have j₂' : 16 * (ph : ℝ) + qh < 2 * qh * (j + 1) := by exact_mod_cast j₂
  have jr : |(j : ℝ) - 8 * ((ph : ℝ) / qh)| ≤ 1 / 2 := by
    have e : (j : ℝ) - 8 * ((ph : ℝ) / qh) = (2 * qh * j - (16 * ph + qh)) / (2 * qh) + 1 / 2 := by
      field_simp; ring
    rw [abs_le]
    constructor
    · have : -1 * (2 * (qh : ℝ)) < 2 * qh * j - (16 * ph + qh) := by linarith
      have : -1 < (2 * (qh : ℝ) * j - (16 * ph + qh)) / (2 * qh) := by rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    · have : (2 * (qh : ℝ) * j - (16 * ph + qh)) / (2 * qh) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
  have j₈ : j ≤ 8 := by
    have m' : (ph : ℝ) ≤ qh := by exact_mod_cast mono
    have : (j : ℝ) < 9 := by
      have : 2 * (qh : ℝ) * j < 2 * qh * 9 := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    have : j < 9 := by exact_mod_cast this
    omega
  set C : ℝ := j / 8 with hC
  have C₀ : 0 ≤ C := by positivity
  have C₁ : |C| ≤ 1 := by
    rw [abs_of_nonneg C₀, hC, div_le_one (by norm_num)]; exact_mod_cast j₈
  have ρC : |ρ - C| ≤ 1 / 16 + 1 / 2 ^ 55 := by
    have h₁ : |(ph : ℝ) / qh - C| ≤ 1 / 16 := by
      rw [hC, show (ph : ℝ) / qh - j / 8 = -(((j : ℝ) - 8 * ((ph : ℝ) / qh)) / 8) by ring, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    have h₂ : |ρ - (ph : ℝ) / qh| ≤ 1 / 2 ^ 55 := by rw [abs_sub_comm]; exact top
    calc |ρ - C| = |(ρ - (ph : ℝ) / qh) + ((ph : ℝ) / qh - C)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have ρC₀ : 0 ≤ ρ * C := by positivity
  set U := (ρ - C) / (1 + ρ * C) with hU
  have U₁ : |U| ≤ 0.0627 := by
    rw [hU, abs_div, abs_of_pos (show (0 : ℝ) < 1 + ρ * C by linarith),
      div_le_iff₀ (show (0 : ℝ) < 1 + ρ * C by linarith)]
    have : (1 : ℝ) / 2 ^ 55 ≤ 0.0001 := by norm_num
    nlinarith
  -- u, the reduced argument
  set den := 8 * q + j * p with hden
  have den₀ : 0 < den := by omega
  have den₀' : (0 : ℝ) < den := by exact_mod_cast den₀
  set u := nearDiv ((((8 * p : ℕ) : ℤ) - ((j * q : ℕ) : ℤ)) * 2 ^ S) den with hu
  have uE := nearDiv_err ((((8 * p : ℕ) : ℤ) - ((j * q : ℕ) : ℤ)) * 2 ^ S) den₀
  rw [← hu] at uE
  have uU : |(u : ℝ) - U * 2 ^ S| ≤ 1 / 2 := by
    have : (((((8 * p : ℕ) : ℤ) - ((j * q : ℕ) : ℤ)) * 2 ^ S : ℤ) : ℝ) / (den : ℕ) = U * 2 ^ S := by
      rw [hU, hρ, hC, hden]; push_cast
      field_simp
    rw [this] at uE; exact uE
  have a := atanSeries_err (by omega) U₁ (by norm_num) uU
  have tab := atanEighths_err hS hS' j₈
  have sum := arctan_add_step C₁ ρC₀ hU (by linarith)
  set v := atanEighths S j + atanSeries S u with hv
  have vE : |(v : ℝ) - arctan ρ * 2 ^ S| ≤ 3.5 := by
    rw [hv, ← sum]; push_cast
    calc _ = |((atanEighths S j : ℝ) - arctan (j / 8) * 2 ^ S) + ((atanSeries S u : ℝ) - arctan U * 2 ^ S)| := by
          congr 1; rw [hC]; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + (1 / 2 + 2) := add_le_add tab a
      _ = 3.5 := by norm_num
  -- the inverse, and the sign
  set w := if D < N then piQ (S - 1) - v else v with hw
  have wE : |(w : ℝ) - arctan ((N : ℝ) / D) * 2 ^ S| ≤ 4.5 := by
    rw [hw]
    split_ifs with h
    · have hp' : p = D := by rw [hp, ite_eq_left h]
      have hq' : q = N := by rw [hq, ite_eq_left h]
      have N₀ : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have inv : arctan ((N : ℝ) / D) = π / 2 - arctan ρ := by
        rw [hρ, hp', hq', ← arctan_inv_of_pos (by positivity), inv_div]
      have pq := piQ_err (S - 1)
      have e : (π : ℝ) * 2 ^ (S - 1) = π / 2 * 2 ^ S := by
        rw [show S = S - 1 + 1 by omega, pow_succ]; simp only [show S - 1 + 1 - 1 = S - 1 by omega]; ring
      rw [inv]; push_cast
      calc _ = |((piQ (S - 1) : ℝ) - π * 2 ^ (S - 1)) - ((v : ℝ) - arctan ρ * 2 ^ S)| := by rw [e]; congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ 1 + 3.5 := add_le_add pq vE
        _ = 4.5 := by norm_num
    · have hp' : p = N := by rw [hp, ite_eq_right h]
      have hq' : q = D := by rw [hq, ite_eq_right h]
      rw [hρ, hp', hq'] at vE
      linarith
  have key : atanExact S n d = if n < 0 then -w else w := rfl
  rw [key]
  have nd : (N : ℝ) / D = |(n : ℝ) / d| := by rw [Nn, Dd, abs_div, abs_of_pos (by exact_mod_cast hd : (0 : ℝ) < d)]
  rw [nd] at wE
  split_ifs with h
  · have hn : (n : ℝ) / d < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) (by exact_mod_cast hd)
    rw [abs_of_neg hn, arctan_neg] at wE
    push_cast
    calc _ = |(w : ℝ) - -arctan ((n : ℝ) / d) * 2 ^ S| := by rw [← abs_neg]; congr 1; ring
      _ ≤ _ := by linarith
  · have hn : 0 ≤ (n : ℝ) / d := div_nonneg (by exact_mod_cast not_lt.1 h) (by exact_mod_cast hd.le)
    rw [abs_of_nonneg hn] at wE
    linarith

/-! ## The cores -/

theorem coreSpec_atan {W : ℕ} {v : ℤ} {e : ℕ} {y : ℝ} (h : |(v : ℝ) - y * 2 ^ (W + 10)| ≤ e) (he : e ≤ 10) :
    CoreSpec ⟨v, (W + 10 : ℕ), e⟩ y W := by
  refine ⟨?_, by dsimp only; omega, ?_⟩
  · unfold Approx.Holds; dsimp only; rw [zpow_natCast, abs_sub_comm]; exact h
  · dsimp only
    have : (e : ℝ) ≤ 10 := by exact_mod_cast he
    rw [zpow_neg, zpow_natCast, pow_add]
    have P : (0 : ℝ) < 2 ^ W := by positivity
    rw [show (1 : ℝ) / 2 ^ (W + 4) = 1 / (2 ^ W * 16) by rw [pow_add]; norm_num]
    rw [show 2 * (e : ℝ) * (2 ^ W * 2 ^ 10)⁻¹ = 2 * e / (2 ^ W * 1024) by norm_num; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **`atan_core`** is within its error at every precision up to 2^8000, for n/d as the code holds it. -/
theorem atanCore_spec {W : ℕ} (hW : 16 ≤ W) (hW' : W ≤ 8000) {n d : ℤ} (hd : 0 < d) :
    CoreSpec (atanCore n d W) (arctan ((n : ℝ) / d)) W :=
  coreSpec_atan (by have := atanExact_err (S := W + 10) (by omega) (by omega) (n := n) hd; push_cast at this ⊢; linarith)
    (by norm_num)

theorem atanSeries_zero (S : ℕ) : atanSeries S 0 = 0 := by
  unfold atanSeries; rw [mul_zero]; exact roundedDiv_zero _ _

theorem atanEighths_zero (S : ℕ) : atanEighths S 0 = 0 := by
  have h : ∀ T, (halfStep T)^[3] 0 = 0 := fun T => by simp [halfStep]
  have p : ∀ T x2 k, oddPow T 0 x2 k = 0 := fun T x2 k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [oddPow, ih]; simp
  unfold atanEighths
  simp only [zero_mul, Nat.zero_div, h, oddSeries, p, Nat.zero_div, Nat.cast_zero, mul_zero, sum_const_zero]
  exact roundedDiv_zero _ _

theorem atanExact_zero (S : ℕ) (d : ℤ) : atanExact S 0 d = 0 := by
  have hj : d.natAbs / 2 ^ (d.natAbs.size - 58) / (2 * (d.natAbs / 2 ^ (d.natAbs.size - 58))) = 0 := by
    rcases Nat.eq_zero_or_pos (d.natAbs / 2 ^ (d.natAbs.size - 58)) with h | h
    · simp [h]
    · exact Nat.div_eq_of_lt (by omega)
  unfold atanExact
  simp only [Int.natAbs_zero, Nat.not_lt_zero, ite_false, Nat.zero_div, mul_zero, Nat.add_zero, lt_self_iff_false,
    zero_add, hj, zero_mul, Nat.cast_zero, sub_zero, atanEighths_zero]
  simp only [nearDiv, roundedDiv_zero, atanSeries_zero]

theorem atan2R_swap (y x : ℝ) (hy : y ≠ 0) : atan2R y x = (if y < 0 then -(π / 2) else π / 2) - arctan (x / y) := by
  unfold atan2R
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [ite_eq_right (by linarith), ite_eq_left hx, ite_eq_right (by linarith), ite_eq_left hy',
      show y / x = (x / y)⁻¹ by rw [inv_div], arctan_inv_of_pos (div_pos_of_neg_of_neg hx hy')]
    ring
  · rw [ite_eq_right (by linarith), ite_eq_left hx, ite_eq_left hy'.le, ite_eq_right (by linarith),
      show y / x = (x / y)⁻¹ by rw [inv_div], arctan_inv_of_neg (div_neg_of_neg_of_pos hx hy')]
    ring
  · simp [hy', show ¬ (0 < y) by linarith]
  · simp [hy', show ¬ (y < 0) by linarith]
  · rw [ite_eq_left hx, ite_eq_left hy', show y / x = (x / y)⁻¹ by rw [inv_div],
      arctan_inv_of_neg (div_neg_of_pos_of_neg hx hy')]
  · rw [ite_eq_left hx, ite_eq_right (by linarith), show y / x = (x / y)⁻¹ by rw [inv_div],
      arctan_inv_of_pos (div_pos hx hy')]

theorem ratDiv_spec {an ad bn bd : ℤ} (ha : 0 < ad) (hb : 0 < bd) (hbn : bn ≠ 0) :
    0 < (ratDiv an ad bn bd).2 ∧ ((ratDiv an ad bn bd).1 : ℝ) / (ratDiv an ad bn bd).2 = (an / ad) / (bn / bd) := by
  have ha' : (0 : ℝ) < ad := by exact_mod_cast ha
  have hb' : (0 : ℝ) < bd := by exact_mod_cast hb
  have hbn' : (bn : ℝ) ≠ 0 := by exact_mod_cast hbn
  unfold ratDiv
  split_ifs with h
  · refine ⟨by linarith, ?_⟩
    push_cast; field_simp
  · refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hbn with h' | h'
      · nlinarith
      · positivity
    · push_cast; field_simp

theorem piQ_near (S : ℕ) : |(piQ S : ℝ) - π * 2 ^ S| ≤ 1 := piQ_err S

/-- **`atan2_core`** is within its error at every precision up to 2^8000, for y = yn/yd and x = xn/xd as the code holds
them. -/
theorem atan2Core_spec {W : ℕ} (hW : 16 ≤ W) (hW' : W ≤ 8000) {yn yd xn xd : ℤ} (hy : 0 < yd) (hx : 0 < xd) :
    CoreSpec (atan2Core yn yd xn xd W) (atan2R ((yn : ℝ) / yd) ((xn : ℝ) / xd)) W := by
  have hy' : (0 : ℝ) < yd := by exact_mod_cast hy
  have hx' : (0 : ℝ) < xd := by exact_mod_cast hx
  have ex : ∀ a b : ℤ, 0 < b → |(atanExact (W + 10) a b : ℝ) - arctan ((a : ℝ) / b) * 2 ^ (W + 10)| ≤ 5 :=
    fun a b hb => atanExact_err (by omega) (by omega) hb
  have pq := piQ_near (W + 10)
  have pq' : |(piQ (W + 9) : ℝ) - π / 2 * 2 ^ (W + 10)| ≤ 1 := by
    have := piQ_near (W + 9)
    rwa [show (π : ℝ) * 2 ^ (W + 9) = π / 2 * 2 ^ (W + 10) by rw [pow_succ]; ring] at this
  unfold atan2Core
  dsimp only
  by_cases h₁ : |yn| * xd ≤ |xn| * yd
  · rw [ite_eq_left h₁]
    by_cases h₂ : 0 ≤ xn
    · rw [ite_eq_left h₂]
      rcases eq_or_lt_of_le h₂ with h₀ | h₀
      · -- x = 0, so y = 0
        have hyn : yn = 0 := by
          rw [← h₀, abs_zero, zero_mul] at h₁
          have : |yn| * xd = 0 := le_antisymm h₁ (by positivity)
          exact abs_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by omega))
        subst hyn; rw [← h₀]
        have : (ratDiv 0 yd 0 xd).1 = 0 := by unfold ratDiv; simp
        rw [this, atanExact_zero]
        refine coreSpec_atan ?_ (by norm_num)
        simp [atan2R]
      · obtain ⟨q₀, q₁⟩ := ratDiv_spec (an := yn) (bn := xn) hy hx (by omega)
        refine coreSpec_atan ?_ (by norm_num)
        have hxn : (0 : ℝ) < xn / xd := div_pos (by exact_mod_cast h₀) hx'
        rw [atan2R, ite_eq_left hxn, ← q₁]
        have := ex (ratDiv yn yd xn xd).1 _ q₀; push_cast at this ⊢; linarith
    · rw [ite_eq_right h₂]
      have hxn : (xn : ℝ) / xd < 0 := div_neg_of_neg_of_pos (by exact_mod_cast (not_le.1 h₂)) hx'
      obtain ⟨q₀, q₁⟩ := ratDiv_spec (an := yn) (bn := xn) hy hx (by omega)
      have e := ex (ratDiv yn yd xn xd).1 _ q₀
      rw [q₁] at e
      refine coreSpec_atan ?_ (by norm_num)
      rw [atan2R, ite_eq_right (not_lt.2 hxn.le), ite_eq_left hxn]
      by_cases h₄ : yn < 0
      · have hyl : (yn : ℝ) / yd < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h₄) hy'
        rw [ite_eq_left h₄, ite_eq_right (not_le.2 hyl)]
        push_cast
        calc _ = |((atanExact (W + 10) (ratDiv yn yd xn xd).1 (ratDiv yn yd xn xd).2 : ℝ)
              - arctan ((yn : ℝ) / yd / (xn / xd)) * 2 ^ (W + 10)) - ((piQ (W + 10) : ℝ) - π * 2 ^ (W + 10))| := by
              congr 1; ring
          _ ≤ _ := abs_sub _ _
          _ ≤ 5 + 1 := add_le_add e pq
          _ ≤ _ := by norm_num
      · have hyl : 0 ≤ (yn : ℝ) / yd := div_nonneg (by exact_mod_cast not_lt.1 h₄) hy'.le
        rw [ite_eq_right h₄, ite_eq_left hyl]
        push_cast
        calc _ = |((atanExact (W + 10) (ratDiv yn yd xn xd).1 (ratDiv yn yd xn xd).2 : ℝ)
              - arctan ((yn : ℝ) / yd / (xn / xd)) * 2 ^ (W + 10)) + ((piQ (W + 10) : ℝ) - π * 2 ^ (W + 10))| := by
              congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ ≤ 5 + 1 := add_le_add e pq
          _ ≤ _ := by norm_num
  · rw [ite_eq_right h₁]
    have hyn : yn ≠ 0 := by
      intro h; apply h₁; rw [h, abs_zero, zero_mul]; positivity
    have hyn' : (yn : ℝ) / yd ≠ 0 := div_ne_zero (by exact_mod_cast hyn) hy'.ne'
    obtain ⟨q₀, q₁⟩ := ratDiv_spec (an := xn) (bn := yn) hx hy hyn
    have e := ex (ratDiv xn xd yn yd).1 _ q₀
    rw [q₁] at e
    refine coreSpec_atan ?_ (by norm_num)
    rw [atan2R_swap _ _ hyn', show W + 10 - 1 = W + 9 by omega]
    by_cases h₄ : yn < 0
    · have hyl : (yn : ℝ) / yd < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h₄) hy'
      rw [ite_eq_left h₄, ite_eq_left hyl]
      push_cast
      calc _ = |((atanExact (W + 10) (ratDiv xn xd yn yd).1 (ratDiv xn xd yn yd).2 : ℝ)
            - arctan ((xn : ℝ) / xd / (yn / yd)) * 2 ^ (W + 10)) + ((piQ (W + 9) : ℝ) - π / 2 * 2 ^ (W + 10))| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 5 + 1 := add_le_add e pq'
        _ ≤ _ := by norm_num
    · have hyl : ¬ ((yn : ℝ) / yd < 0) := not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 h₄) hy'.le)
      rw [ite_eq_right h₄, ite_eq_right hyl]
      push_cast
      calc _ = |((piQ (W + 9) : ℝ) - π / 2 * 2 ^ (W + 10)) - ((atanExact (W + 10) (ratDiv xn xd yn yd).1
            (ratDiv xn xd yn yd).2 : ℝ) - arctan ((xn : ℝ) / xd / (yn / yd)) * 2 ^ (W + 10))| := by
            congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ 1 + 5 := add_le_add pq' e
        _ ≤ _ := by norm_num

end Libq
