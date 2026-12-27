module

public import Libq.Trig
public import Libq.Pi

/-!
# sin and cos of the integer path

`trig_core` (include/q/math/detail/cores.hpp) with the fixed-point series of adaptive.hpp, at any precision: its result
is within the error that it states. The code's magnitudes with separate signs are plain integers here.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The code -/

/-- `series_coef`: `1/den` at scale `2^S`, from 16 guard bits. -/
def coefQ (den S : ℕ) : ℤ := nearDiv ((2 ^ (S + 16) / den : ℕ) : ℤ) (2 ^ 16)

/-- `horner` for an alternating series at `x ≥ 0`: `Σ_{i≤n} (-1)^i x^i / den (j + i)`, each product truncated. -/
def seriesQ (den : ℕ → ℕ) (x : ℤ) (S : ℕ) : ℕ → ℕ → ℤ
  | 0, j => coefQ (den j) S
  | n + 1, j => coefQ (den j) S - truncDiv (seriesQ den x S n (j + 1) * x) (2 ^ S)

/-- Whether a series for |x| ≤ R may stop after the term of index `n`: the next one, `R^m / m!` with `m = 2n + off`, is
below `2^-(S+3)` by its exponent (`series_terms`, `scaled_bound::below`): that is, below half of it. -/
def lastTerm (R : ℚ) (off S n : ℕ) : Prop := R ^ (2 * n + off) / (2 * n + off).factorial < 1 / 2 ^ (S + 4)
instance (R : ℚ) (off S n : ℕ) : Decidable (lastTerm R off S n) := inferInstanceAs (Decidable (_ < _))
def seriesTerms (R : ℚ) (off S : ℕ) : ℕ := ((List.range (S + 4)).find? fun n => lastTerm R off S n).getD (S + 4)

/-- The quarter turn nearest `xq`, at scale `2^T`, and the rest at scale `2^S`. -/
def quarterQ (T : ℕ) (xq : ℤ) : ℤ := nearDiv (truncDiv (xq * twoOverPiQ T) (2 ^ T)) (2 ^ T)
def restQ (S T : ℕ) (xq : ℤ) : ℤ := nearDiv (xq - quarterQ T xq * piQ (T - 1)) (2 ^ (T - S))

/-- `sin (r + q · π/2)` by the series of the rest `r`. -/
def quadrantQ (S : ℕ) (r q : ℤ) : Approx :=
  let z := truncDiv (r * r) (2 ^ S)
  let q := q % 4
  let v := if q % 2 = 1 then seriesQ (fun k => (2 * k).factorial) z S (seriesTerms (4 / 5) 2 S) 0
    else truncDiv (seriesQ (fun k => (2 * k + 1).factorial) z S (seriesTerms (4 / 5) 3 S) 0 * r) (2 ^ S)
  ⟨if 2 ≤ q then -v else v, S, if q % 2 = 1 then 20 else 18⟩

/-- `trig_core::run<W>` for `|x| ≤ 2^Mag`: sin for `shift` 0, cos for 1. -/
def trigCore (Mag : ℕ) (shift : ℤ) (x : ℚ) (W : ℕ) : Approx :=
  let S := W + 10
  let T := S + Mag + 4
  let xq := nearDiv (x.num * 2 ^ T) x.den
  quadrantQ S (restQ S T xq) (quarterQ T xq + shift)

/-! ## The series -/

theorem coefQ_err {den : ℕ} (hd : 0 < den) (S : ℕ) : |(coefQ den S : ℝ) - 2 ^ S / den| ≤ 0.51 := by
  have h := nearDiv_err ((2 ^ (S + 16) / den : ℕ) : ℤ) (d := 2 ^ 16) (by norm_num)
  have d₀ : (0 : ℝ) < den := by exact_mod_cast hd
  have h₁ := Nat.div_mul_le_self (2 ^ (S + 16)) den
  have h₂ := Nat.lt_div_mul_add (a := 2 ^ (S + 16)) hd
  have h₁ : ((2 ^ (S + 16) / den : ℕ) : ℝ) * den ≤ 2 ^ (S + 16) := by exact_mod_cast h₁
  have h₂ : (2 : ℝ) ^ (S + 16) < ((2 ^ (S + 16) / den : ℕ) : ℝ) * den + den := by exact_mod_cast h₂
  unfold coefQ
  rw [Int.cast_natCast] at h
  generalize (nearDiv _ _ : ℝ) = c at *
  generalize ((2 ^ (S + 16) / den : ℕ) : ℝ) = n at *
  have e : (2 : ℝ) ^ (S + 16) = 2 ^ S / den * den * 65536 := by rw [pow_add]; field_simp; norm_num
  rw [e] at h₁ h₂
  have h₃ : n ≤ 2 ^ S / den * 65536 := le_of_mul_le_mul_right (by linarith) d₀
  have h₄ : 2 ^ S / den * 65536 < n + 1 := lt_of_mul_lt_mul_right (by linarith) d₀.le
  push_cast at h
  norm_num at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The alternating sum without rounding. -/
noncomputable def altSum (den : ℕ → ℕ) (y : ℝ) : ℕ → ℕ → ℝ
  | 0, j => 1 / den j
  | n + 1, j => 1 / den j - altSum den y n (j + 1) * y

theorem altSum_eq (den : ℕ → ℕ) (y : ℝ) (n j : ℕ) :
    altSum den y n j = ∑ i ∈ range (n + 1), (-1) ^ i * y ^ i / den (j + i) := by
  induction n generalizing j with
  | zero => simp [altSum]
  | succ n ih =>
    rw [altSum, ih, sum_range_succ' _ (n + 1), sum_mul, sub_eq_add_neg, ← sum_neg_distrib, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i + 1) by ring, pow_succ, pow_succ]; ring
    · simp

/-- With falling terms it stays between 0 and its first term. -/
theorem altSum_mem {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) (mono : Monotone den) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (n j : ℕ) :
    0 ≤ altSum den y n j ∧ altSum den y n j ≤ 1 / den j := by
  have d₀ : ∀ k, (0 : ℝ) < den k := fun k => by exact_mod_cast h₀ k
  induction n generalizing j with
  | zero => exact ⟨(by have := d₀ j; unfold altSum; positivity), le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (j + 1)
    have c : (1 : ℝ) / den (j + 1) ≤ 1 / den j := by
      have := d₀ j
      gcongr; exact_mod_cast mono (Nat.le_succ j)
    have : altSum den y n (j + 1) * y ≤ altSum den y n (j + 1) := mul_le_of_le_one_right a hy'
    have : 0 ≤ altSum den y n (j + 1) * y := mul_nonneg a hy
    rw [altSum]; constructor <;> linarith

/-- The fixed-point series against the sum it computes: within any `E` that covers the coefficient's error, the
division's, and those of the sum so far (`E`, times |x| ≤ Y) and of the argument (`d`, times the sum's size `A`). -/
theorem seriesQ_near {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) {S : ℕ} (hS : 10 ≤ S) {x : ℤ} {y Y d A E : ℝ} (hy : |y| ≤ Y)
    (hxy : |(x : ℝ) - y * 2 ^ S| ≤ d) (hA : ∀ n j, |altSum den y n j| ≤ A) (E₀ : 0 ≤ E)
    (hE : 1.51 + E * (Y + d / 1024) + A * d ≤ E)
    (n j : ℕ) : |(seriesQ den x S n j : ℝ) - altSum den y n j * 2 ^ S| ≤ E := by
  have s₀ : (1024 : ℝ) ≤ 2 ^ S := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS
  have s₁ : (0 : ℝ) < 2 ^ S := by linarith
  have Y₀ := (abs_nonneg _).trans hy
  have d₀ := (abs_nonneg _).trans hxy
  have A₀ := (abs_nonneg _).trans (hA 0 0)
  have h := fun j => coefQ_err (h₀ j) S
  have E₁ : 0.51 ≤ E := by have : 0 ≤ E * (Y + d / 1024) + A * d := by positivity
                           linarith
  induction n generalizing j with
  | zero => rw [seriesQ, altSum, one_div_mul_eq_div]; exact (h j).trans E₁
  | succ n ih =>
    have t := truncDiv_err (seriesQ den x S n (j + 1) * x) (d := 2 ^ S) (by positivity)
    have i := ih (j + 1); have a := hA n (j + 1); have h := h j
    rw [seriesQ, altSum]
    push_cast at t ⊢
    generalize (seriesQ den x S n (j + 1) : ℝ) = p at *
    generalize altSum den y n (j + 1) = B at *
    generalize (truncDiv _ _ : ℝ) = c at *
    have hx : |(x : ℝ)| ≤ (Y + d / 1024) * 2 ^ S := by
      have h₁ : |y * 2 ^ S| ≤ Y * 2 ^ S := by rw [abs_mul, abs_of_pos s₁]; gcongr
      have h₂ : d * 1024 ≤ d * 2 ^ S := by gcongr
      tri
    -- the product against the exact one
    have m : |p * x / 2 ^ S - B * y * 2 ^ S| ≤ E * (Y + d / 1024) + A * d := by
      rw [show p * x / 2 ^ S - B * y * 2 ^ S = ((p - B * 2 ^ S) * x + B * (x - y * 2 ^ S) * 2 ^ S) / 2 ^ S by field_simp; ring,
        abs_div, abs_of_pos s₁, div_le_iff₀ s₁]
      calc _ ≤ |(p - B * 2 ^ S) * x| + |B * (x - y * 2 ^ S)| * 2 ^ S := (abs_add_le _ _).trans (by rw [abs_mul _ (2 ^ S), abs_of_pos s₁])
        _ ≤ E * ((Y + d / 1024) * 2 ^ S) + A * d * 2 ^ S := by gcongr <;> exact abs_mul_le ‹_› ‹_›
        _ = _ := by ring
    rw [show (1 / den j - B * y) * 2 ^ S = 2 ^ S / den j - B * y * 2 ^ S by ring]
    tri

/-- The sum's size, for an argument of any sign. -/
theorem altSum_abs_le {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) {y Y A : ℝ} (hy : |y| ≤ Y) (hA : 1 + A * Y ≤ A) (A₁ : 1 ≤ A) (n j : ℕ) :
    |altSum den y n j| ≤ A := by
  have one : ∀ j, |(1 : ℝ) / den j| ≤ 1 := fun j => by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast h₀ j) (by positivity)
  induction n generalizing j with
  | zero => exact (one j).trans A₁
  | succ n ih => exact (abs_sub _ _).trans ((add_le_add (one j) (abs_mul_le (ih _) hy)).trans hA)

/-- **Each series is within 7 units** for `x` within a unit of `y`, `y ≤ 0.63`, at every precision and length. -/
theorem seriesQ_err {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) (mono : Monotone den) {S : ℕ} (hS : 10 ≤ S) {x : ℤ} {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 0.63) (hxy : |(x : ℝ) - y * 2 ^ S| ≤ 1) (n j : ℕ) :
    |(seriesQ den x S n j : ℝ) - altSum den y n j * 2 ^ S| ≤ 7 := by
  refine seriesQ_near h₀ hS (A := 1) ((abs_of_nonneg hy).trans_le hy') hxy (fun n j => ?_) (by norm_num) (by norm_num) n j
  obtain ⟨a, b⟩ := altSum_mem h₀ mono hy (by linarith) n j
  exact (abs_of_nonneg a).trans_le (b.trans (div_le_one_of_le₀ (by exact_mod_cast h₀ j) (by positivity)))

/-! ## The lengths -/

theorem two_pow_le_factorial (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ (n + 1), pow_succ]
    calc 2 ^ n * 2 ≤ (n + 1).factorial * (n + 1 + 1) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

theorem of_half {a : ℚ} {S : ℕ} (h : a < 1 / 2 ^ (S + 4)) : a < 1 / 2 ^ (S + 3) :=
  h.trans (by gcongr 1 / ?_; exact pow_lt_pow_right₀ (by norm_num) (by omega))

/-- The code's rule holds for the length it gives: some length does, as `m!` grows past every power of 2. -/
theorem seriesTerms_spec {R : ℚ} (R₀ : 0 ≤ R) (R₁ : R ≤ 1) {off : ℕ} (h : 2 ≤ off) (S : ℕ) :
    lastTerm R off S (seriesTerms R off S) := by
  unfold seriesTerms
  cases hf : (List.range (S + 4)).find? fun n => lastTerm R off S n with
  | some n => simpa using List.find?_some hf
  | none =>
    rw [Option.getD_none, lastTerm]
    have f : 2 ^ (S + 5) ≤ (2 * (S + 4) + off).factorial := by
      calc 2 ^ (S + 5) ≤ (S + 5 + 1).factorial := two_pow_le_factorial _
        _ ≤ _ := Nat.factorial_le (by omega)
    have f' : ((2 ^ (S + 5) : ℕ) : ℚ) ≤ (2 * (S + 4) + off).factorial := by exact_mod_cast f
    push_cast at f'
    calc R ^ (2 * (S + 4) + off) / (2 * (S + 4) + off).factorial ≤ 1 / 2 ^ (S + 5) := by
          gcongr; exact pow_le_one₀ R₀ R₁
      _ < 1 / 2 ^ (S + 4) := by
          gcongr 1 / ?_; exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-! ## The reduction -/

/-- **`r` is the argument's rest within a unit**, for `|x| ≤ 2^Mag` read within a unit of `2^-T`:
`k` is the quarter turn nearest `x`. -/
theorem trig_reduce {Mag S : ℕ} (hMag : 1 ≤ Mag) (hS : 26 ≤ S) {x : ℝ} (hx : |x| ≤ 2 ^ Mag) {xq : ℤ}
    (hq : |(xq : ℝ) - x * 2 ^ (S + Mag + 4)| ≤ 1) :
    |x - quarterQ (S + Mag + 4) xq * (π / 2)| ≤ 0.786
      ∧ |(restQ S (S + Mag + 4) xq : ℝ) - (x - quarterQ (S + Mag + 4) xq * (π / 2)) * 2 ^ S| ≤ 0.6 := by
  unfold restQ
  set T := S + Mag + 4 with hT
  set k := quarterQ T xq with hk
  rw [quarterQ] at hk
  have π₁ := pi_gt_d2
  have π₂ := pi_lt_d2
  have π₀ := pi_pos
  -- the scales: D = 16·M·s
  set s : ℝ := 2 ^ S with hs
  set M : ℝ := 2 ^ Mag with hM
  have M₂ : 2 ≤ M := le_two_pow 1 hMag
  have s₁ : 67108864 ≤ s := le_two_pow 26 hS
  have hD : (2 : ℝ) ^ T = 16 * M * s := by rw [hT, pow_add, pow_add]; norm_num; ring
  have hTS : ((2 ^ (T - S) : ℕ) : ℝ) = 16 * M := by
    rw [show T - S = Mag + 4 by omega, pow_add]; push_cast; ring
  -- x, π/2 and 2/π at scale T
  have e₁ : |(xq : ℝ) - x * (16 * M * s)| ≤ 1 := by rw [← hD]; exact hq
  have e₂ : |(piQ (T - 1) : ℝ) - π / 2 * (16 * M * s)| ≤ 1 := by
    have h := piQ_err (T - 1)
    have : π * 2 ^ (T - 1) = π / 2 * (16 * M * s) := by
      rw [← hD, show T = (T - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
    rwa [this] at h
  have e₃ := twoOverPiQ_err T
  rw [hD] at e₃
  have e₄ := truncDiv_err (xq * twoOverPiQ T) (d := 2 ^ T) (by positivity)
  have e₅ := nearDiv_err (truncDiv (xq * twoOverPiQ T) (2 ^ T)) (d := 2 ^ T) (by positivity)
  have e₆ := nearDiv_err (xq - k * piQ (T - 1)) (d := 2 ^ (T - S)) (by positivity)
  rw [hTS] at e₆
  rw [← hk] at e₅
  push_cast at e₄ e₅ e₆
  rw [hD] at e₄ e₅
  set D : ℝ := 16 * M * s with hD'
  have D₀ : 0 < D := by positivity
  have D₁ : 2000000000 ≤ D := by rw [hD']; nlinarith
  generalize (twoOverPiQ T : ℝ) = tp at *
  generalize (piQ (T - 1) : ℝ) = hp at *
  generalize (truncDiv _ _ : ℝ) = g at *
  generalize (nearDiv (xq - k * piQ (T - 1)) (2 ^ (T - S)) : ℝ) = r at *
  have two_pi : 2 / π ≤ 0.6370 ∧ 0 < 2 / π := by
    constructor
    · rw [div_le_iff₀ π₀]; linarith
    · positivity
  set c := 2 / π with hc
  have cπ : c * (π / 2) = 1 := by rw [hc]; field_simp
  -- k against x·2/π
  have m₁ : |(xq : ℝ) * tp / D - x * c * D| ≤ 1.1 * M + 0.7 := by
    have e : (xq : ℝ) * tp / D - x * c * D = ((xq - x * D) * tp + x * D * (tp - c * D)) / D := by field_simp; ring
    rw [e, abs_div, abs_of_pos D₀, div_le_iff₀ D₀]
    have tp₁ : |tp| ≤ 0.6371 * D := by
      calc |tp| = |(tp - c * D) + c * D| := by congr 1; ring
        _ ≤ |tp - c * D| + |c * D| := abs_add_le _ _
        _ ≤ 1.1 + 0.6370 * D := by rw [abs_of_pos (by positivity : 0 < c * D)]; gcongr; exact two_pi.1
        _ ≤ _ := by linarith
    calc _ ≤ |(xq - x * D) * tp| + |x * D * (tp - c * D)| := abs_add_le _ _
      _ = |xq - x * D| * |tp| + |(x : ℝ)| * D * |tp - c * D| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos D₀]
      _ ≤ 1 * (0.6371 * D) + M * D * 1.1 := by gcongr
      _ ≤ _ := by nlinarith
  have k₁ : |(k : ℝ) - x * c| ≤ 0.50000001 := by
    have e : (k : ℝ) - x * c = (k - g / D) + ((g - xq * tp / D) + (xq * tp / D - x * c * D)) / D := by field_simp; ring
    rw [e]
    have : |((g - xq * tp / D) + (xq * tp / D - x * c * D)) / D| ≤ 0.00000001 := by
      rw [abs_div, abs_of_pos D₀, div_le_iff₀ D₀]
      have : M * 67108864 ≤ D / 16 := by rw [hD']; nlinarith
      exact (abs_add_le _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have k₂ : |(k : ℝ)| ≤ 0.9 * M := by
    calc |(k : ℝ)| = |(k - x * c) + x * c| := by congr 1; ring
      _ ≤ |(k : ℝ) - x * c| + |(x : ℝ)| * c := (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos two_pi.2])
      _ ≤ 0.50000001 + M * 0.6370 := by gcongr; exact two_pi.1
      _ ≤ _ := by linarith
  constructor
  · have e : (x : ℝ) - k * (π / 2) = -((k - x * c) * (π / 2)) := by
      have : (x : ℝ) * c * (π / 2) = x := by rw [mul_assoc, cπ, mul_one]
      linarith
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    have π₃ := pi_lt_d4
    calc _ ≤ 0.50000001 * (π / 2) := by gcongr
      _ ≤ _ := by linarith
  · have e : r - (x - k * (π / 2)) * s = (r - (xq - k * hp) / (16 * M))
        + ((xq - x * D) - k * (hp - π / 2 * D)) / (16 * M) := by rw [hD']; field_simp; ring
    have : |((xq - x * D) - k * (hp - π / 2 * D)) / (16 * M)| ≤ 0.1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 16 * M), div_le_iff₀ (by positivity)]
      calc _ ≤ |xq - x * D| + |(k : ℝ) * (hp - π / 2 * D)| := abs_sub _ _
        _ ≤ 1 + 0.9 * M * 1 := by rw [abs_mul]; gcongr
        _ ≤ _ := by linarith
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)

/-! ## The core -/

/-- **The series of a quadrant stay within their stated error**, for a rest `ρ` read within 0.6 units. -/
theorem quadrantQ_holds {S : ℕ} (hS : 26 ≤ S) {ρ : ℝ} (h₁ : |ρ| ≤ 0.786) {r : ℤ} (h₂ : |(r : ℝ) - ρ * 2 ^ S| ≤ 0.6) (q : ℤ) :
    (quadrantQ S r q).Holds (sin (ρ + q * (π / 2))) := by
  unfold quadrantQ Approx.Holds
  dsimp only
  rw [sin_quadrant]
  rw [show (2 : ℝ) ^ ((S : ℕ) : ℤ) = 2 ^ S from zpow_natCast _ _]
  have s₁ : (67108864 : ℝ) ≤ 2 ^ S := le_two_pow 26 (by omega)
  have s₀ : (0 : ℝ) < 2 ^ S := by linarith
  -- R, the rest that the series see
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
  -- the first omitted term, at scale S
  have omitted : ∀ off n, lastTerm (4 / 5) off S n → |R| ^ (2 * n + off) / (2 * n + off).factorial * 2 ^ S ≤ 1 / 8 := fun off n h => by
    have h' : ((4 / 5 : ℝ)) ^ (2 * n + off) / (2 * n + off).factorial < 1 / 2 ^ (S + 3) := by
      have : (((4 / 5 : ℚ) ^ (2 * n + off) / (2 * n + off).factorial : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) :=
        Rat.cast_lt.2 (of_half h)
      push_cast at this; exact this
    calc _ ≤ (4 / 5 : ℝ) ^ (2 * n + off) / (2 * n + off).factorial * 2 ^ S := by gcongr; linarith
      _ ≤ 1 / 2 ^ (S + 3) * 2 ^ S := by gcongr
      _ = 1 / 8 := by rw [pow_add]; field_simp; norm_num
  have cosCase : |cos ρ * 2 ^ S - (seriesQ (fun k => (2 * k).factorial) z S (seriesTerms (4 / 5) 2 S) 0 : ℝ)| ≤ 20 := by
    have h := seriesQ_err (den := fun k => (2 * k).factorial) (fun _ => Nat.factorial_pos _)
      (fun a b h => Nat.factorial_le (by omega)) (by omega) y₀ y₁ z₁ (seriesTerms (4 / 5) 2 S) 0
    have o := omitted 2 _ (seriesTerms_spec (by norm_num) (by norm_num) le_rfl S)
    generalize seriesTerms (4 / 5) 2 S = n at *
    have eq : altSum (fun k => (2 * k).factorial) (R ^ 2) n 0 = cosSum (n + 1) R := by
      rw [altSum_eq, cosSum]
      refine sum_congr rfl fun i _ => ?_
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
      (fun a b h => Nat.factorial_le (by omega)) (by omega) y₀ y₁ z₁ (seriesTerms (4 / 5) 3 S) 0
    have o := omitted 3 _ (seriesTerms_spec (by norm_num) (by norm_num) (by norm_num) S)
    generalize seriesTerms (4 / 5) 3 S = n at *
    have eq : altSum (fun k => (2 * k + 1).factorial) (R ^ 2) n 0 * R = sinSum (n + 1) R := by
      rw [altSum_eq, sinSum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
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
  by_cases odd : q % 4 % 2 = 1 <;> by_cases half : 2 ≤ q % 4 <;>
    simp only [odd, half, ite_true, ite_false] <;> push_cast
  · rw [neg_mul, ← neg_sub', abs_neg]; exact cosCase
  · exact cosCase
  · rw [neg_mul, ← neg_sub', abs_neg]; exact sinCase
  · exact sinCase

theorem quadrantQ_error (S : ℕ) (r q : ℤ) : (quadrantQ S r q).error = 20 ∨ (quadrantQ S r q).error = 18 := by
  unfold quadrantQ
  dsimp only
  by_cases h : q % 4 % 2 = 1
  · left; rw [ite_eq_left h]
  · right; rw [ite_eq_right h]

/-- **`trig_core` stays within its stated error** at every precision of at least 16 bits. -/
theorem trigCore_holds {Mag W : ℕ} (hMag : 1 ≤ Mag) (hW : 16 ≤ W) (shift : ℤ) {x : ℚ} (hx : |(x : ℝ)| ≤ 2 ^ Mag) :
    (trigCore Mag shift x W).Holds (sin (x + shift * (π / 2))) := by
  have hq : |(nearDiv (x.num * 2 ^ (W + 10 + Mag + 4)) x.den : ℝ) - x * 2 ^ (W + 10 + Mag + 4)| ≤ 1 := by
    have h := nearDiv_err (x.num * 2 ^ (W + 10 + Mag + 4)) x.den_pos
    have d₀ : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
    have : ((x.num * 2 ^ (W + 10 + Mag + 4) : ℤ) : ℝ) / x.den = x * 2 ^ (W + 10 + Mag + 4) := by
      rw [Rat.cast_def x]; push_cast; field_simp
    rw [this] at h; linarith
  obtain ⟨h₁, h₂⟩ := trig_reduce (S := W + 10) hMag (by omega) hx hq
  have h := quadrantQ_holds (by omega) h₁ h₂ (quarterQ (W + 10 + Mag + 4) (nearDiv (x.num * 2 ^ (W + 10 + Mag + 4)) x.den) + shift)
  unfold trigCore
  dsimp only
  convert h using 2
  push_cast; ring

end Libq
