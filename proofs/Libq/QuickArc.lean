module

public import Libq.AsinLean
public import Libq.QuickAHyp

/-!
# The quick kernels of asin and acos

`quick_arc_value` (include/q/math/detail/dd.hpp) of a double x: θ = jπ/128 from the first bits of the smaller of x² and
1 − x², the root of 1 − x² with one step of Newton, and asin x = θ + asin d, d = x·cos θ − w·sin θ, whose high part is exact.
In every build the parts lie within `1.6·10^-21` of the value, their roundings included.
-/

@[expose] public section

namespace Libq
open Real

/-! ## The code -/

/-- `QuickAsinStep`: for each of 32 parts of an octave of m² from 2^-13 to ½, the j whose angle is nearest asin m. -/
def quickAsinStep : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 12,
  12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16,
  16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 22,
  22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 30, 30, 30, 31, 31,
  31, 32, 32, 32]

/-- The part of m², 0 for all below 2^-13. -/
def quickAsinPart {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (m : α) : ℕ :=
  if m < 1 / 8192 then 0 else (32 * (Int.log 2 m + 13)).toNat + ⌊(m / 2 ^ Int.log 2 m - 1) * 32⌋₊

/-- |j| from x² and 1 − x². -/
def quickArcSize {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (p h : α) : ℕ :=
  let k := quickAsinStep.getD (quickAsinPart (if h < p then h else p)) 0
  if h < p then 64 - k else k

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] [FloorSemiring α] (b : Machine α)

/-- The root and its rest, of h + l. -/
def quickArcRoot (h l : α) : DD α :=
  let y := b.root h
  ⟨y, b.rnd (b.rnd (b.rnd (h - y * y) + l) / b.rnd (2 * y + 1 / 2 ^ 1000))⟩
/-- d in two parts. -/
def quickArcD (x : α) (w s c : DD α) : DD α :=
  let p1 := b.twoProd x c.hi
  let p2 := b.twoProd w.hi s.hi
  ⟨b.rnd (p1.hi - p2.hi), b.rnd (b.rnd (x * c.lo + b.rnd (p1.lo - p2.lo)) - b.rnd (w.hi * s.lo + b.rnd (w.lo * s.hi)))⟩
/-- n·π/128 ± asin d. -/
def quickArcSum (n side : α) (d : DD α) : QuickParts α :=
  let t := b.rnd (d.hi * d.hi)
  let q := b.twoProd n b.ddPiStep.hi
  let v := b.fastTwoSum q.hi (side * d.hi)
  let e := b.rnd (d.lo * (1 / 2 * t) + d.lo)
  ⟨v.hi, side * b.rnd (d.hi * t), b.horner b.leanAsinCoef t 4 0, b.rnd (v.lo + b.rnd (q.lo + b.rnd (n * b.ddPiStep.lo + side * e)))⟩
/-- `quick_arc_value`, with the table of sines as an argument. -/
def quickArcWith (sine : ℤ → DD α) (acos : Bool) (x : α) : QuickParts α :=
  let p := b.twoProd x x
  let h := b.fastTwoSum 1 (-p.hi)
  let k := quickArcSize p.hi h.hi
  let j : ℤ := if x < 0 then -k else k
  let d := b.quickArcD x (b.quickArcRoot h.hi (b.rnd (h.lo - p.lo))) (sine j) (sine (j + 64))
  b.quickArcSum (if acos then 64 - j else j : ℤ) (if acos then -1 else 1) d
def quickArcParts (acos : Bool) (x : α) : QuickParts α := b.quickArcWith b.sinTable acos x
end Machine

/-! ## The table -/

/-- The part's ends for m², a little apart. -/
def partLow (i : ℕ) : ℚ := if i = 0 then 0 else 2 ^ (i / 32) / 8192 * (1 + (i % 32 : ℕ) / 32) * (1 - 1 / 10 ^ 9)
def partEnd (i : ℕ) : ℚ := 2 ^ ((i + 1) / 32) / 8192 * (1 + ((i + 1) % 32 : ℕ) / 32)
def partHigh (i : ℕ) : ℚ := min (partEnd i) (1 / 2 : ℚ) * (1 + 1 / 10 ^ 9)

/-- sin²(θ ± 0.0165) against the ends, as in `stepOk`; and for j = 1 the least m² of 0.01235². -/
def quickStepOk (i : ℕ) : Bool :=
  let j := quickAsinStep.getD i 0
  let S := sinApprox j
  let C := sinApprox (64 - j)
  let δ : ℚ := 165 / 10000
  let L := (S + sinErr) * (1 - δ ^ 2 / 2 + 5 * δ ^ 4 / 96) - (C - sinErr) * (δ - δ ^ 3 / 6)
  let H := min ((S - sinErr) * (1 - δ ^ 2 / 2)) (S - sinErr) + (C - sinErr) * (δ - δ ^ 3 / 6)
  j ≤ 32 && 0 ≤ C - sinErr && (L ≤ 0 || L ^ 2 ≤ partLow i) && 0 ≤ H && partHigh i ≤ H ^ 2
    && (j ≠ 1 || (1235 / 100000) ^ 2 ≤ partLow i)

set_option maxHeartbeats 40000000 in
theorem quickStepOk_all : ∀ i < 385, quickStepOk i = true := by decide +kernel

theorem partEnds {M : ℝ} (M₀ : 0 ≤ M) (M₁ : M ≤ 0.51) :
    quickAsinPart M < 385 ∧ (M < 1 / 8192 → partLow (quickAsinPart M) = 0) ∧ ((partLow (quickAsinPart M) : ℚ) : ℝ) ≤ M * (1 - 1 / 10 ^ 9)
      ∧ M ≤ ((partEnd (quickAsinPart M) : ℚ) : ℝ) := by
  unfold partEnd
  unfold quickAsinPart
  split_ifs with h
  · refine ⟨by norm_num, fun _ => rfl, by simp only [partLow, ite_true, Rat.cast_zero]; positivity, ?_⟩
    norm_num; linarith
  push Not at h
  have Mp : 0 < M := by linarith
  have l₁ := Int.zpow_log_le_self (b := 2) (by norm_num) Mp
  have l₂ := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) M
  push_cast at l₁ l₂
  have e₀ : -13 ≤ Int.log 2 M := by
    by_contra hc
    have : (2 : ℝ) ^ (Int.log 2 M + 1) ≤ 2 ^ (-13 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this h; linarith
  have e₁ : Int.log 2 M ≤ -1 := by
    by_contra hc
    have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ Int.log 2 M := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Int.log 2 M = n - 13 := ⟨(Int.log 2 M + 13).toNat, by omega⟩
  have n₁ : n ≤ 12 := by omega
  rw [hn] at l₁ l₂ ⊢
  have ez : (2 : ℝ) ^ ((n : ℤ) - 13) = 2 ^ n / 8192 := by rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  have ez' : (2 : ℝ) ^ ((n : ℤ) - 13 + 1) = 2 ^ (n + 1) / 8192 := by
    rw [zpow_add_one₀ (by norm_num), ez, pow_succ]; ring
  rw [ez] at l₁ ⊢; rw [ez'] at l₂
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have g₀ : 0 ≤ (M / (2 ^ n / 8192) - 1) * 32 := by
    have : 1 ≤ M / (2 ^ n / 8192) := (one_le_div (by positivity)).2 l₁
    linarith
  have g₁ : (M / (2 ^ n / 8192) - 1) * 32 < 32 := by
    have : M / (2 ^ n / 8192) < 2 := by rw [div_lt_iff₀ (by positivity)]; rw [pow_succ] at l₂; linarith
    linarith
  have f₁ := Nat.floor_le g₀
  have f₂ := Nat.lt_floor_add_one ((M / (2 ^ n / 8192) - 1) * 32)
  have f₃ := (Nat.floor_lt' (n := 32) (by norm_num)).2 g₁
  set f := ⌊(M / (2 ^ n / 8192) - 1) * 32⌋₊
  have eM : M = 2 ^ n / 8192 * (1 + (M / (2 ^ n / 8192) - 1)) := by field_simp; ring
  set g := M / (2 ^ n / 8192) - 1
  have i : (32 * ((n : ℤ) - 13 + 13)).toNat + f = 32 * n + f := by omega
  rw [i]
  have low : (2 : ℝ) ^ n / 8192 * (1 + f / 32) ≤ M := by
    rw [eM]; gcongr; linarith
  refine ⟨?_, fun k => absurd k (not_lt.2 h), ?_, ?_⟩
  · -- the last part is ½ alone
    by_contra hc
    have n12 : n = 12 := by omega
    have f1 : 1 ≤ f := by omega
    have : (1 : ℝ) ≤ f := by exact_mod_cast f1
    rw [n12] at low; norm_num at low; linarith
  · unfold partLow
    rw [show (32 * n + f) / 32 = n by omega, show (32 * n + f) % 32 = f by omega]
    split_ifs
    · rw [Rat.cast_zero]; positivity
    · push_cast; exact mul_le_mul_of_nonneg_right low (by norm_num)
  · rcases Nat.lt_or_ge f 31 with hf | hf
    · rw [show (32 * n + f + 1) / 32 = n by omega, show (32 * n + f + 1) % 32 = f + 1 by omega, eM]
      push_cast; gcongr; linarith
    · rw [show (32 * n + f + 1) / 32 = n + 1 by omega, show (32 * n + f + 1) % 32 = 0 by omega]
      push_cast; linarith

/-- **The table's step**: with m² between a part's ends, asin m is within 0.0165 of jπ/128. -/
theorem quick_step_angle {i : ℕ} (hi : i < 385) {m : ℝ} (m₀ : 0 ≤ m) (h₁ : (partLow i : ℝ) ≤ m ^ 2) (h₂ : m ^ 2 ≤ partHigh i) :
    quickAsinStep.getD i 0 ≤ 32 ∧ |arcsin m - quickAsinStep.getD i 0 * (π / 128)| ≤ 0.0165
      ∧ (quickAsinStep.getD i 0 = 1 → 0.01235 ≤ m) := by
  have c := quickStepOk_all i hi
  simp only [quickStepOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨j₁, -⟩, dn⟩, H₀⟩, up⟩, one⟩ := c
  set j := quickAsinStep.getD i 0
  have hi₁ : ((partHigh i : ℚ) : ℝ) ≤ 0.51 := by
    have : partHigh i ≤ (1 / 2 * (1 + 1 / 10 ^ 9) : ℚ) := by
      unfold partHigh; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
    have := (Rat.cast_le (K := ℝ)).2 this; norm_num at this ⊢; linarith
  have m₁ : m ≤ 1 := by nlinarith
  refine ⟨j₁, angle_of_ends j₁ (by norm_num) (by norm_num) (by linarith) m₁ ?_ ?_, fun h => ?_⟩
  · have a := (Rat.cast_le (K := ℝ)).2 up; have a₀ := (Rat.cast_le (K := ℝ)).2 H₀
    rw [Rat.cast_pow] at a; rw [Rat.cast_zero] at a₀
    have := abs_le_of_sq_le_sq' (h₂.trans a) a₀
    refine this.2.trans (le_of_eq ?_)
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_min, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
    norm_num [sinErr]
  · have k : ((((sinApprox j + sinErr) * (1 - (165 / 10000) ^ 2 / 2 + 5 * (165 / 10000) ^ 4 / 96)
        - (sinApprox (64 - j) - sinErr) * (165 / 10000 - (165 / 10000) ^ 3 / 6) : ℚ)) : ℝ) ≤ m := by
      rcases dn with d | d
      · have := (Rat.cast_le (K := ℝ)).2 d; rw [Rat.cast_zero] at this; exact this.trans m₀
      · have := (Rat.cast_le (K := ℝ)).2 d; rw [Rat.cast_pow] at this
        exact (abs_le_of_sq_le_sq' (this.trans h₁) m₀).2
    refine le_trans (le_of_eq ?_) k
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
    norm_num [sinErr]
  · have a := (Rat.cast_le (K := ℝ)).2 (one.resolve_left (by simpa using h))
    rw [Rat.cast_pow] at a
    have := (abs_le_of_sq_le_sq' (a.trans h₁) m₀).2
    norm_num at this ⊢; linarith

/-- The products sin u·cos v and cos u·sin v are each larger than their difference, sin(u − v). -/
theorem products_apart {m : ℝ} {k : ℕ} (m₀ : 0 ≤ m) (hm : m ^ 2 ≤ 0.51) (k₀ : k ≠ 0) (k₁ : k ≤ 32) (h : |arcsin m - k * (π / 128)| ≤ 0.0165)
    (one : k = 1 → 0.01235 ≤ m) :
    |sin (arcsin m - k * (π / 128))| + 1e-5 ≤ m * cos (k * (π / 128))
      ∧ |sin (arcsin m - k * (π / 128))| + 1e-5 ≤ √(1 - m ^ 2) * sin (k * (π / 128)) := by
  have π₁ := pi_gt_d4; have π₂ := pi_lt_d4
  have m₁ : m ≤ 1 := by nlinarith
  have s : |sin (arcsin m - k * (π / 128))| ≤ |arcsin m - k * (π / 128)| := abs_sin_le_abs
  have ex : sin (arcsin m - k * (π / 128)) = m * cos (k * (π / 128)) - √(1 - m ^ 2) * sin (k * (π / 128)) := by
    rw [sin_sub, sin_arcsin (by linarith) m₁, cos_arcsin]
  have mu : arcsin m - m ≥ 0 := by linarith [le_arcsin_self m₀ m₁]
  have k₂ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 k₀
  have k₃ : (k : ℝ) ≤ 32 := by exact_mod_cast k₁
  have uc : √(1 - m ^ 2) = cos (arcsin m) := (cos_arcsin m).symm
  set u := arcsin m
  set v := (k : ℝ) * (π / 128) with hv
  have v₀ : 0.02454 ≤ v := by rw [hv]; nlinarith
  have v₁ : v ≤ 0.7854 := by rw [hv]; nlinarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have su : m = sin u := (sin_arcsin (by linarith) m₁).symm
  -- the four values
  have cu : 0.695 ≤ cos u := by rw [← uc]; exact le_sqrt_of_sq_le (by linarith)
  have cv : 0.7071 ≤ cos v := by
    have : cos (π / 4) ≤ cos v := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by rw [hv]; nlinarith)
    rw [cos_pi_div_four] at this
    have : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    linarith
  have sv : 0.02453 ≤ sin v := by
    have : sin 0.02454 ≤ sin v := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) v₀
    have := (sin_gt_sub_cube (x := 0.02454) (by norm_num)); norm_num at this ⊢; linarith
  have B : 0.01704 ≤ √(1 - m ^ 2) * sin v := by rw [uc]; nlinarith
  have A : |sin (u - v)| + 1e-5 ≤ m * cos v := by
    rcases le_total 0 (sin (u - v)) with p | p
    · rw [abs_of_nonneg p, ex]; linarith
    by_cases k1 : k = 1
    · have mm := one k1
      have ve : v ≤ 0.024544 := by rw [hv, k1]; push_cast; linarith
      have cv' : 0.9996 ≤ cos v := by have := one_sub_sq_div_two_le_cos (x := v); nlinarith
      have : |sin (u - v)| ≤ 0.0122 := by
        rcases le_total u v with q | q
        · rw [abs_of_nonpos p, ← sin_neg]
          exact (sin_le (by linarith)).trans (by linarith)
        · have := sin_nonneg_of_nonneg_of_le_pi (x := u - v) (by linarith) (by linarith)
          rw [abs_of_nonpos p]; linarith
      nlinarith
    · have k2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have : 0.0325 ≤ u := by have : 0.04908 ≤ v := by rw [hv]; nlinarith
                              linarith
      have : sin 0.0325 ≤ sin u := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) this
      have := (sin_gt_sub_cube (x := 0.0325) (by norm_num))
      have : 0.0324 ≤ m := by rw [su]; norm_num at *; linarith
      nlinarith
  exact ⟨A, by linarith⟩

/-! ## The root -/

/-- One step of Newton from y: the square of what it leaves. -/
theorem newton_second {y W ρ : ℝ} (y₀ : 0 < y) (W₀ : 0 ≤ W) (hρ : ρ = W * W - y * y) (small : |ρ| ≤ 1e-7 * (y * y)) :
    |y + ρ / (2 * y) - W| ≤ ρ ^ 2 / (7.999 * (y * y * y)) := by
  have s := (abs_le.1 small).1
  have W₁ : 0.9999 * y ≤ W := by
    by_contra hc
    push Not at hc
    have := mul_self_lt_mul_self W₀ hc
    have : 0 < y * y := by positivity
    linarith
  have e : y + ρ / (2 * y) - W = ρ ^ 2 / (2 * y * (W + y) ^ 2) := by rw [hρ]; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  have : (1.9999 * y) ^ 2 ≤ (W + y) ^ 2 := by gcongr; linarith
  have : 2 * y * (1.9999 * y) ^ 2 ≤ 2 * y * (W + y) ^ 2 := by gcongr
  have : 0 < y * y * y := by positivity
  linarith

/-- The sizes of what the root leaves: next to |x| = 1 the square's low part is at most (1 − |x|)², elsewhere half a last bit. -/
theorem arcRoot_sizes {y ρ e : ℝ} (y₀ : 0 < y) (yt : y ≤ 1.01)
    (near : e ≤ 7.46e-9 → 1.999999 * e ≤ y * y ∧ y * y ≤ 2.000001 * e ∧ |ρ| ≤ e ^ 2 + 3.03 * U * (y * y))
    (far : 7.46e-9 ≤ e → 1.49196e-8 ≤ y * y) (all : |ρ| ≤ 0.5001 * U + 3.03 * U * (y * y)) :
    |ρ| ≤ 1e-7 * (y * y) ∧ ρ ^ 2 / (7.999 * (y * y * y)) ≤ 2.14e-22 ∧ |ρ| ≤ 5e-13 * y := by
  have hU := U_val; have U₀ := U_pos
  have yy : 0 < y * y := by positivity
  rw [div_le_iff₀ (by positivity), ← sq_abs ρ]
  have ρ₀ := abs_nonneg ρ
  rcases le_total e 7.46e-9 with h | h
  · obtain ⟨h₁, h₂, h₃⟩ := near h
    have y₁ : y ≤ 1.2215e-4 := by
      by_contra hc
      push Not at hc
      have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1.2215e-4) hc.le
      linarith
    have e₀ : 0 ≤ e := by linarith
    have s : e ^ 2 ≤ 7.46e-9 * e := by rw [sq]; gcongr
    have c : |ρ| ≤ 3.7302e-9 * (y * y) := by rw [hU] at h₃; linarith
    refine ⟨by linarith, ?_, ?_⟩
    · calc |ρ| ^ 2 ≤ (3.7302e-9 * (y * y)) ^ 2 := by gcongr
        _ = 3.7302e-9 ^ 2 * (y * y * y) * y := by ring
        _ ≤ 3.7302e-9 ^ 2 * (y * y * y) * 1.2215e-4 := by gcongr
        _ ≤ _ := by have : 0 < y * y * y := by positivity
                    norm_num; linarith
    · calc _ ≤ 3.7302e-9 * (y * y) := c
        _ ≤ 3.7302e-9 * (y * 1.2215e-4) := by gcongr
        _ ≤ _ := by linarith
  · have h₁ := far h
    have y₁ : 1.22145e-4 ≤ y := by
      by_contra hc
      push Not at hc
      have := mul_self_le_mul_self y₀.le hc.le
      linarith
    refine ⟨by rw [hU] at all; linarith, ?_, ?_⟩
    · have a₁ : 1 ≤ (y / 1.22145e-4) := (one_le_div (by norm_num)).2 y₁
      have c : |ρ| ≤ U * (0.5001 + 3.03 * (y * y)) := by linarith
      have y3 : 1.22145e-4 ^ 3 ≤ y * y * y := by
        have := pow_le_pow_left₀ (by norm_num) y₁ 3
        linarith [(by ring : y ^ 3 = y * y * y)]
      have q : (0.5001 + 3.03 * (y * y)) ^ 2 ≤ 1.3742e11 * (y * y * y) := by
        rcases le_total y 1e-2 with g | g
        · have : y * y ≤ 1e-4 := by nlinarith
          calc (0.5001 + 3.03 * (y * y)) ^ 2 ≤ (0.5001 + 3.03 * 1e-4) ^ 2 := by gcongr
            _ ≤ 1.3742e11 * 1.22145e-4 ^ 3 := by norm_num
            _ ≤ _ := by gcongr
        · have t : y * y ≤ 1.0201 := by nlinarith
          have g3 : 1e-2 ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) g 3
          calc (0.5001 + 3.03 * (y * y)) ^ 2 ≤ (0.5001 + 3.03 * 1.0201) ^ 2 := by gcongr
            _ ≤ 1.3742e11 * 1e-2 ^ 3 := by norm_num
            _ ≤ 1.3742e11 * y ^ 3 := by gcongr
            _ = _ := by ring
      calc |ρ| ^ 2 ≤ (U * (0.5001 + 3.03 * (y * y))) ^ 2 := by gcongr
        _ = U ^ 2 * (0.5001 + 3.03 * (y * y)) ^ 2 := by ring
        _ ≤ U ^ 2 * (1.3742e11 * (y * y * y)) := by gcongr
        _ ≤ _ := by have : 0 < y * y * y := by positivity
                    rw [hU]; norm_num; linarith
    · have : y * y ≤ 1.01 * y := by gcongr
      rw [hU] at all; linarith

set_option maxHeartbeats 4000000 in
/-- **The root** of 1 − x² in two doubles, for a double |x| ≤ 1, with what the table's choice reads. -/
theorem quickArcRoot_err (b : Build) {x : ℝ} (hx : IsDouble x) (h : |x| ≤ 1) :
    let p := b.twoProd x x
    let h := b.fastTwoSum 1 (-p.hi)
    let w := b.quickArcRoot h.hi (b.rnd (h.lo - p.lo))
    0 ≤ p.hi ∧ |p.hi - x ^ 2| ≤ U ∧ 0 ≤ h.hi ∧ |h.hi - (1 - x ^ 2)| ≤ 2.01 * U ∧ IsDouble w.hi ∧ 0 ≤ w.hi ∧ w.hi ≤ 1
      ∧ |w.hi + w.lo - √(1 - x ^ 2)| ≤ 2.2e-22 ∧ |w.lo| ≤ 3e-13 ∧ |w.lo| * w.hi ≤ 1.52 * U * w.hi ^ 2 + 0.51 * U := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηt : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have one := isDouble_one
  have xx₀ : 0 ≤ x * x := mul_self_nonneg x
  have xa : |x| * |x| = x * x := abs_mul_abs_self x
  rcases h.eq_or_lt with h1 | h1
  · -- |x| = 1: everything is exact
    have xx : x * x = 1 := by rw [← xa, h1]; norm_num
    have z := b.rnd_zero
    have o := b.rnd_eq one
    have ep : b.twoProd x x = ⟨1, 0⟩ := by simp [Machine.twoProd, xx, o, z]
    have eh : b.fastTwoSum 1 (-1) = ⟨0, 0⟩ := by simp [Machine.fastTwoSum, z, b.rnd_eq one.neg]
    have ew : b.quickArcRoot 0 (b.rnd (0 - 0)) = ⟨0, 0⟩ := by simp [Machine.quickArcRoot, b.root_eq, z]
    intro p h w
    have p' : p = ⟨1, 0⟩ := ep
    have h' : h = ⟨0, 0⟩ := by change b.fastTwoSum 1 (-p.hi) = _; rw [p']; exact eh
    have w' : w = ⟨0, 0⟩ := by change b.quickArcRoot h.hi (b.rnd (h.lo - p.lo)) = _; rw [p', h']; exact ew
    rw [p', h', w', show x ^ 2 = 1 by rw [sq]; exact xx]
    refine ⟨by norm_num, by simp [U₀.le], le_rfl, by simp; positivity, isDouble_zero, le_rfl, by norm_num, by simp; norm_num, by simp; norm_num, by simp; positivity⟩
  have far := hx.abs.below_one h1
  have a₀ := abs_nonneg x
  set e := 1 - |x| with he
  have xe : x * x = 1 - 2 * e + e ^ 2 := by rw [← xa, he]; ring
  have e₀ : U ≤ e := by linarith
  have xx₁ : x * x < 1 := by rw [← xa]; nlinarith
  obtain ⟨p₁, p₂, p₃, -, -⟩ := b.twoProd_spec hx hx
  have near : ∀ d, IsDouble d → |(b.twoProd x x).hi - x * x| ≤ |d - x * x| := b.rnd_nearest (x * x)
  have P₀ : 0 ≤ (b.twoProd x x).hi := b.rnd_nonneg xx₀
  have P₁ : (b.twoProd x x).hi ≤ 1 := by have := b.rnd_mono xx₁.le; rwa [b.rnd_eq one] at this
  have half : |(b.twoProd x x).hi - x * x| ≤ U / 2 := by
    have z : (2 : ℝ) ^ (-53 : ℤ) = U := rfl
    obtain ⟨d, k⟩ := Build.round_spacing (x := x * x) (k := -53) (by norm_num) (by
      rw [abs_of_nonneg xx₀, z, hU]; norm_num; linarith)
    exact (near _ d).trans (by rwa [z] at k)
  obtain ⟨h₁, h₂, h₃⟩ := b.fastTwoSum_spec one p₁.neg (.inl (by rw [abs_neg, abs_one, abs_of_nonneg P₀]; exact P₁))
  intro p h w
  change IsDouble p.hi at p₁; change IsDouble p.lo at p₂
  change |p.val - x * x| ≤ η at p₃
  change ∀ d, IsDouble d → |p.hi - x * x| ≤ |d - x * x| at near
  change 0 ≤ p.hi at P₀; change p.hi ≤ 1 at P₁; change |p.hi - x * x| ≤ U / 2 at half
  change h.Ok at h₁; change h.val = 1 + -p.hi at h₂; change h.hi = b.rnd (1 + -p.hi) at h₃
  have H₀ : 0 ≤ h.hi := by rw [h₃]; exact b.rnd_nonneg (by linarith)
  unfold DD.val at h₂ p₃
  have hl := h₁.small
  rw [abs_of_nonneg H₀] at hl
  obtain ⟨q₁, q₁'⟩ := abs_le.1 half; obtain ⟨q₂, q₂'⟩ := abs_le.1 hl
  have uh : U * h.hi ≤ 1.2e-16 * h.hi := by gcongr; rw [hU]; norm_num
  -- next to |x| = 1
  have dbl : e ≤ 1 / 2 → 2 * e - 2 * e ^ 2 ≤ 1 - p.hi ∧ 1 - p.hi ≤ 2 * e ∧ |p.lo| ≤ e ^ 2 + η := fun h2 => by
    have d : IsDouble (2 * |x| - 1) := by
      obtain ⟨n, hn⟩ := hx.abs.multiple_of (t := -53) (by rw [abs_abs]; norm_num; linarith)
      have z : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
      rw [z] at hn
      have n₁ : (n : ℝ) < 9007199254740992 := by linarith
      have n₀ : (4503599627370496 : ℝ) ≤ n := by linarith
      have n₁' : n < 9007199254740992 := by exact_mod_cast n₁
      have n₀' : 4503599627370496 ≤ n := by exact_mod_cast n₀
      refine ⟨2 * n - 9007199254740992, -53, by rw [abs_lt]; omega, by norm_num, ?_⟩
      rw [z, hn]; push_cast; ring
    have n := near _ d
    rw [show 2 * |x| - 1 - x * x = -(e ^ 2) by rw [xe, he]; ring, abs_neg, abs_of_nonneg (sq_nonneg e)] at n
    have m : 2 * |x| - 1 ≤ p.hi := by
      have := b.rnd_mono (show 2 * |x| - 1 ≤ x * x by rw [xe, he]; nlinarith [sq_nonneg (1 - |x|)])
      rwa [b.rnd_eq d] at this
    have n' := abs_le.1 n
    refine ⟨by linarith, by linarith, ?_⟩
    have t := abs_sub (p.hi + p.lo - x * x) (p.hi - x * x)
    rw [show p.hi + p.lo - x * x - (p.hi - x * x) = p.lo by ring] at t
    linarith
  have plo : |p.lo| ≤ U / 2 + η := by
    have t := abs_sub (p.hi + p.lo - x * x) (p.hi - x * x)
    rw [show p.hi + p.lo - x * x - (p.hi - x * x) = p.lo by ring] at t
    linarith
  have e₁ : e ≤ 1 := by linarith
  have H₁ : e / 1.01 ≤ h.hi := by
    rcases le_total e (1 / 2) with g | g
    · have := (dbl g).1
      have : e ^ 2 ≤ 1 / 2 * e := by rw [sq]; gcongr
      have : e ≤ 1 - p.hi := by linarith
      have : 1 - p.hi ≤ 1.00001 * h.hi := by linarith only [h₂, q₂', uh, H₀]
      rw [div_le_iff₀ (by norm_num)]; linarith only [this, ‹e ≤ 1 - p.hi›, H₀]
    · have : e ^ 2 ≤ 1 * e := by rw [sq]; gcongr
      have : U ≤ 0.001 := by rw [hU]; norm_num
      have : 0.999 * e ≤ 1 - p.hi := by linarith
      have : 1 - p.hi ≤ 1.00001 * h.hi := by linarith only [h₂, q₂', uh, H₀]
      rw [div_le_iff₀ (by norm_num)]; linarith only [this, ‹0.999 * e ≤ 1 - p.hi›, H₀]
  have Hlow : 1 / 2 ^ 60 ≤ h.hi := by rw [hU] at e₀; norm_num at e₀ H₁ ⊢; linarith
  have H₂ : h.hi ≤ 1 := by rw [h₃]; have := b.rnd_mono (by linarith : 1 + -p.hi ≤ 1); rwa [b.rnd_eq one] at this
  obtain ⟨y₁, y₂⟩ := root_sq b Hlow
  have y₃ : b.root h.hi ≤ 1 := by
    rw [b.root_eq]; have := b.rnd_mono (sqrt_le_one.2 H₂); rwa [b.rnd_eq one] at this
  have yd : IsDouble (b.root h.hi) := by rw [b.root_eq]; exact b.rnd_double _
  have ew : w = ⟨b.root h.hi, b.rnd (b.rnd (b.rnd (h.hi - b.root h.hi * b.root h.hi) + b.rnd (h.lo - p.lo))
    / b.rnd (2 * b.root h.hi + 1 / 2 ^ 1000))⟩ := rfl
  have N₀ : 0 ≤ 1 - x * x := by linarith
  have SS := mul_self_sqrt N₀
  have S₀ := sqrt_nonneg (1 - x * x)
  rw [ew]
  dsimp only
  clear ew w
  rw [show x ^ 2 = x * x by ring]
  set W := √(1 - x * x)
  set y := b.root h.hi
  have yy : 0 < y * y := by positivity
  have Hy : h.hi ≤ 1.0000001 * (y * y) := by have := (abs_le.1 y₁).2; linarith
  have uH : U * h.hi ≤ U * (1.0000001 * (y * y)) := by gcongr
  -- what y leaves
  set ρ := W * W - y * y with hρ
  have ρe : |ρ - (h.hi - y * y + (h.lo - p.lo))| ≤ η := by
    rw [hρ, SS, show 1 - x * x - y * y - (h.hi - y * y + (h.lo - p.lo)) = p.hi + p.lo - x * x by linarith]; exact p₃
  have y5 : 1 / 2 ^ 55 ≤ y * y := by
    rw [hU] at e₀; norm_num at e₀ H₁ ⊢; linarith
  have ηy : 10 * η ≤ 1e-10 * (U * (y * y)) := by
    calc 10 * η ≤ 1e-10 * (U * (1 / 2 ^ 55)) := by rw [hU]; norm_num at ηt ⊢; linarith
      _ ≤ _ := by gcongr
  have ρ₁ : |ρ| ≤ 3.02 * (U * (y * y)) + |p.lo| := by
    have t₁ := abs_sub_abs_le_abs_sub ρ (h.hi - y * y + (h.lo - p.lo))
    have t₂ := abs_add_le (h.hi - y * y) (h.lo - p.lo)
    have t₃ := abs_sub h.lo p.lo
    linarith
  have Uy : U * (y * y) ≤ 1.2e-16 * (y * y) := by gcongr; rw [hU]; norm_num
  obtain ⟨q₃, q₃'⟩ := abs_le.1 (y₁.trans (by linarith : 2.01 * U * h.hi ≤ 2.5e-16 * h.hi))
  have near' : e ≤ 7.46e-9 → 1.999999 * e ≤ y * y ∧ y * y ≤ 2.000001 * e ∧ |ρ| ≤ e ^ 2 + 3.03 * U * (y * y) := fun g => by
    obtain ⟨d₁, d₂, d₃⟩ := dbl (by linarith)
    have g₂ : e ^ 2 ≤ 7.46e-9 * e := by rw [sq]; gcongr
    exact ⟨by linarith only [d₁, g₂, q₂, q₂', q₃, q₃', uh, h₂, H₀], by linarith only [d₂, q₂, q₂', q₃, q₃', uh, h₂, H₀, e₀, U₀], by linarith⟩
  have far' : 7.46e-9 ≤ e → 1.49196e-8 ≤ y * y := fun g => by
    have g₂ : 7.46e-9 * (2 - 7.46e-9) ≤ e * (2 - e) := by nlinarith only [g, e₁]
    have : U ≤ 1.2e-16 := by rw [hU]; norm_num
    linarith only [g₂, q₁, q₁', q₂, q₂', q₃, q₃', uh, h₂, H₀, xe, this, H₂]
  have all : |ρ| ≤ 0.5001 * U + 3.03 * U * (y * y) := by
    have : η ≤ 0.00001 * U := by rw [hU]; linarith only [ηt]
    linarith only [this, ρ₁, plo, Uy, U₀, mul_pos U₀ yy]
  obtain ⟨s₁, s₂, s₃⟩ := arcRoot_sizes y₂ (by linarith) near' far' all
  -- the quotient
  have r₁ := b.rnd_err (h.hi - y * y)
  have r₂ := b.rnd_err (h.lo - p.lo)
  set g₁ := b.rnd (h.hi - y * y)
  set g₂ := b.rnd (h.lo - p.lo)
  have r₃ := b.rnd_err (g₁ + g₂)
  set r := b.rnd (g₁ + g₂)
  have G₁ : |h.hi - y * y| ≤ 2.011 * (U * (y * y)) := by linarith
  have G₂ : |h.lo - p.lo| ≤ 1.0001 * (U * (y * y)) + 0.5001 * U := by
    have t := abs_sub h.lo p.lo; have : η ≤ 0.00001 * U := by rw [hU]; linarith
    linarith
  set K := 3.03 * (U * (y * y)) + 0.5001 * U with hK
  have K₀ : 0 < K := by positivity
  have k₁ : U * |h.hi - y * y| + U * |h.lo - p.lo| ≤ U * K := by
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ U₀.le
    have : 0 < U * (y * y) := by positivity
    linarith
  have uK : U * K ≤ 1.2e-16 * K := by gcongr; rw [hU]; norm_num
  have rr : |g₁ + g₂ - ρ| ≤ U * K + 3 * η := by
    have t₁ := abs_add_le (g₁ - (h.hi - y * y)) (g₂ - (h.lo - p.lo))
    rw [show g₁ - (h.hi - y * y) + (g₂ - (h.lo - p.lo)) = g₁ + g₂ - (h.hi - y * y + (h.lo - p.lo)) by ring] at t₁
    have t₂ := abs_sub (g₁ + g₂ - (h.hi - y * y + (h.lo - p.lo))) (ρ - (h.hi - y * y + (h.lo - p.lo)))
    rw [show g₁ + g₂ - (h.hi - y * y + (h.lo - p.lo)) - (ρ - (h.hi - y * y + (h.lo - p.lo))) = g₁ + g₂ - ρ by ring] at t₂
    linarith
  have ρK : |ρ| ≤ K := by
    have : η ≤ 0.00001 * U := by rw [hU]; linarith
    linarith
  have ηK : η ≤ 1e-20 * (U * K) := by
    calc η ≤ 1e-20 * (U * (0.5 * U)) := by rw [hU]; norm_num at ηt ⊢; linarith
      _ ≤ _ := by gcongr; have : 0 < U * (y * y) := by positivity
                  linarith
  have rn : |r - ρ| ≤ 2.01 * (U * K) := by
    have t₁ := abs_add_le (r - (g₁ + g₂)) (g₁ + g₂ - ρ)
    rw [sub_add_sub_cancel] at t₁
    have t₂ := abs_sub_abs_le_abs_sub (g₁ + g₂) ρ
    have : U * |g₁ + g₂| ≤ U * (1.001 * K) := mul_le_mul_of_nonneg_left (by linarith) U₀.le
    linarith
  have y2 : 0 < 2 * y := by linarith
  have y6 : 1 / 2 ^ 28 ≤ y := by
    by_contra hc
    push Not at hc
    have := mul_self_lt_mul_self y₂.le hc
    norm_num at y5 this; linarith
  have quot := ahyp_quot_err b (n := r) (n₀ := ρ) (d₀ := 2 * y) (τ := 1 / 2 ^ 1000) (e := 2.01 * (U * K) / (2 * y)) (q := K / (2 * y))
    (by calc (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-28 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1 / 2 ^ 28 := by norm_num
          _ ≤ _ := by linarith) (by positivity)
    (by have h₁ : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        refine h₁.trans ?_
        rw [hU]; norm_num at y6 ⊢; linarith)
    (by rw [div_mul_cancel₀ _ y2.ne']; exact rn) (by rw [div_mul_cancel₀ _ y2.ne']; exact ρK)
  set l := b.rnd (r / b.rnd (2 * y + 1 / 2 ^ 1000))
  have Ky : K / (2 * y) ≤ 1.1e-8 := by
    rw [div_le_iff₀ y2, hK, hU]
    have : y * y ≤ 1 * y := by gcongr
    norm_num at y6 ⊢; linarith
  have quot' : |l - ρ / (2 * y)| ≤ 5.1e-24 := by
    refine quot.trans ?_
    have a : 2.01 * (U * K) / (2 * y) = 2.01 * U * (K / (2 * y)) := by ring
    rw [a]
    have : U * (K / (2 * y)) ≤ U * 1.1e-8 := by gcongr
    rw [hU] at this ⊢; norm_num at ηt this ⊢; linarith
  have second := newton_second y₂ S₀ hρ s₁
  have lρ : |l| ≤ |ρ| / (2 * y) + 5.1e-24 := by
    have := abs_sub_abs_le_abs_sub l (ρ / (2 * y))
    rw [abs_div, abs_of_pos y2] at this; linarith
  refine ⟨P₀, by linarith, H₀, ?_, yd, y₂.le, y₃, ?_, ?_, ?_⟩
  · have := (abs_le.1 hl)
    have : U * h.hi ≤ U * 1 := by gcongr
    rw [abs_le]; constructor <;> linarith
  · have t := abs_add_le (y + ρ / (2 * y) - W) (l - ρ / (2 * y))
    rw [show y + ρ / (2 * y) - W + (l - ρ / (2 * y)) = y + l - W by ring] at t
    linarith
  · have : |ρ| / (2 * y) ≤ 2.5e-13 := by rw [div_le_iff₀ y2]; linarith
    linarith
  · calc |l| * y ≤ (|ρ| / (2 * y) + 5.1e-24) * y := by gcongr
      _ = |ρ| / 2 + 5.1e-24 * y := by field_simp
      _ ≤ K / 2 + 5.1e-24 * 1 := by gcongr
      _ ≤ _ := by rw [hK]; have : 5.1e-24 ≤ 0.001 * U := by rw [hU]; norm_num
                  have : 0 < U * (y * y) := by positivity
                  linarith

/-! ## The step -/

theorem part_step {M m : ℝ} (m₀ : 0 ≤ m) (M₀ : 0 ≤ M) (hM : |M - m ^ 2| ≤ 2.01 * U) (half : m ^ 2 ≤ 1 / 2 + 2 * U) :
    quickAsinStep.getD (quickAsinPart M) 0 ≤ 32 ∧ |arcsin m - quickAsinStep.getD (quickAsinPart M) 0 * (π / 128)| ≤ 0.0165
      ∧ (quickAsinStep.getD (quickAsinPart M) 0 = 1 → 0.01235 ≤ m) := by
  have hU := U_val
  obtain ⟨h₁, h₂⟩ := abs_le.1 hM
  have u : U ≤ 1.2e-16 := by rw [hU]; norm_num
  obtain ⟨p₁, p₂, p₃, p₄⟩ := partEnds M₀ (by linarith)
  refine quick_step_angle p₁ m₀ ?_ ?_
  · rcases lt_or_ge M (1 / 8192) with h | h
    · rw [p₂ h, Rat.cast_zero]; positivity
    · norm_num at p₃ ⊢; linarith
  · have e : ((partHigh (quickAsinPart M) : ℚ) : ℝ) = min ((partEnd (quickAsinPart M) : ℚ) : ℝ) (1 / 2) * (1 + 1 / 10 ^ 9) := by
      unfold partHigh; push_cast; rfl
    have l : (1 : ℝ) / 8192 ≤ ((partEnd (quickAsinPart M) : ℚ) : ℝ) := by
      have : (1 : ℚ) / 8192 ≤ partEnd (quickAsinPart M) := by
        unfold partEnd
        have : (1 : ℚ) ≤ 2 ^ ((quickAsinPart M + 1) / 32) := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) ≤ (((quickAsinPart M + 1) % 32 : ℕ) : ℚ) / 32 := by positivity
        calc (1 : ℚ) / 8192 = 1 / 8192 * (1 + 0) := by ring
          _ ≤ _ := by gcongr
      have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this ⊢; exact this
    rw [e]
    rcases min_choice ((partEnd (quickAsinPart M) : ℚ) : ℝ) (1 / 2) with h | h <;> rw [h] <;> norm_num at l ⊢ <;> linarith

/-- **|j|** ≤ 64, its angle within 0.0165 of asin |x|, and the two products of d apart from their difference. -/
theorem quickArcSize_spec {x P H : ℝ} (h : |x| ≤ 1) (P₀ : 0 ≤ P) (hP : |P - x ^ 2| ≤ U) (H₀ : 0 ≤ H) (hH : |H - (1 - x ^ 2)| ≤ 2.01 * U) :
    quickArcSize P H ≤ 64 ∧ |arcsin |x| - quickArcSize P H * (π / 128)| ≤ 0.0165
      ∧ (quickArcSize P H = 0 ∨ quickArcSize P H = 64 ∨
        (|sin (arcsin |x| - quickArcSize P H * (π / 128))| + 1e-5 ≤ |x| * cos (quickArcSize P H * (π / 128))
          ∧ |sin (arcsin |x| - quickArcSize P H * (π / 128))| + 1e-5 ≤ √(1 - x ^ 2) * sin (quickArcSize P H * (π / 128))))
      ∧ (√(1 - x ^ 2) < 0.01235 → quickArcSize P H = 64) := by
  have hU := U_val; have U₀ := U_pos
  have a₀ := abs_nonneg x
  have xx : |x| ^ 2 = x ^ 2 := sq_abs x
  have x1 : x ^ 2 ≤ 1 := by rw [← xx]; nlinarith
  have W₀ := sqrt_nonneg (1 - x ^ 2)
  have WW : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt (by linarith)
  obtain ⟨p₁, p₂⟩ := abs_le.1 hP; obtain ⟨h₁, h₂⟩ := abs_le.1 hH
  unfold quickArcSize
  dsimp only
  by_cases c : H < P
  · simp only [c, ite_true]
    set W := √(1 - x ^ 2) with hW
    obtain ⟨k₁, k₂, k₃⟩ := part_step (M := H) (m := W) W₀ H₀ (by rwa [WW]) (by rw [WW]; linarith)
    set k := quickAsinStep.getD (quickAsinPart H) 0
    have aW : arcsin W = π / 2 - arcsin |x| := by
      rw [hW, ← xx, ← arccos_eq_arcsin a₀, arccos_eq_pi_div_two_sub_arcsin]
    have ang : arcsin |x| - ((64 - k : ℕ) : ℝ) * (π / 128) = -(arcsin W - k * (π / 128)) := by
      rw [aW, Nat.cast_sub (by omega)]; push_cast; ring
    have θ' : ((64 - k : ℕ) : ℝ) * (π / 128) = π / 2 - k * (π / 128) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨by omega, by rw [ang, abs_neg]; exact k₂, ?_, fun small => ?_⟩
    · by_cases k0 : k = 0
      · right; left; omega
      · right; right
        obtain ⟨q₁, q₂⟩ := products_apart W₀ (by rw [WW]; rw [hU] at *; linarith) k0 k₁ k₂ k₃
        rw [WW, show 1 - (1 - x ^ 2) = x ^ 2 by ring, sqrt_sq_eq_abs] at q₂
        rw [ang, sin_neg, abs_neg, θ', cos_pi_div_two_sub, sin_pi_div_two_sub]
        exact ⟨q₂, q₁⟩
    · have k0 : k = 0 := by
        by_contra k0
        have k1 : k ≠ 1 := fun h => by linarith [k₃ h]
        have k2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        have π₁ := pi_gt_d4
        have u : 0.0325 ≤ arcsin W := by
          have : 2 * (π / 128) ≤ k * (π / 128) := by gcongr
          linarith [(abs_le.1 k₂).1]
        have := (le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 u
        have := sin_gt_sub_cube (x := 0.0325) (by norm_num)
        norm_num at *; linarith
      omega
  · simp only [c, ite_false]
    push Not at c
    obtain ⟨k₁, k₂, k₃⟩ := part_step (M := P) (m := |x|) a₀ P₀ (by rw [xx]; linarith) (by rw [xx]; linarith)
    set k := quickAsinStep.getD (quickAsinPart P) 0
    refine ⟨by omega, k₂, ?_, fun small => ?_⟩
    · by_cases k0 : k = 0
      · left; exact k0
      · right; right
        have := products_apart a₀ (by rw [xx]; rw [hU] at *; linarith) k0 k₁ k₂ k₃
        rwa [xx] at this
    · have : √(1 - x ^ 2) ^ 2 ≤ 0.01235 ^ 2 := by gcongr
      rw [WW] at this; rw [hU] at *; norm_num at this; linarith

/-! ## d -/

set_option maxHeartbeats 4000000 in
/-- **d = x·cos θ − w·sin θ** in two parts, the first an exact difference. -/
theorem quickArcD_err (b : Build) {x : ℝ} (hx : IsDouble x) (x₁ : |x| ≤ 1) {w : DD ℝ} (wd : IsDouble w.hi) (w₀ : 0 ≤ w.hi)
    (w₁ : w.hi ≤ 1) (we : |w.hi + w.lo - √(1 - x ^ 2)| ≤ 2.2e-22) (wl : |w.lo| ≤ 1e-12) {j : ℤ} {θ : ℝ} (hθ : θ = j * (π / 128))
    (ang : |sin (arcsin x - θ)| ≤ 0.0165)
    (apart : j = 0 ∨ |j| = 64 ∨ (|sin (arcsin x - θ)| + 1e-5 ≤ |x * cos θ| ∧ |sin (arcsin x - θ)| + 1e-5 ≤ |√(1 - x ^ 2) * sin θ|)) :
    let d := b.quickArcD x w (b.sinTable j) (b.sinTable (j + 64))
    IsDouble d.hi ∧ IsDouble d.lo ∧ |d.hi| ≤ 0.01651 ∧ |d.lo| ≤ 1.0001 * |w.lo| + 7 * U
      ∧ |d.hi + d.lo - sin (arcsin x - θ)| ≤ 2.3e-22 ∧ (|j| = 64 → |d.hi| ≤ 1.001 * w.hi) := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηt : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  obtain ⟨x₂, x₃⟩ := abs_le.1 x₁
  set W := √(1 - x ^ 2) with hW
  have W₀ : 0 ≤ W := sqrt_nonneg _
  have W₁ : W ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg x])
  set D := sin (arcsin x - θ) with hD
  have De : D = x * cos θ - W * sin θ := by rw [hD, sin_sub, sin_arcsin x₂ x₃, cos_arcsin]
  -- the table
  obtain ⟨sN, -⟩ := sinTable_near b j
  obtain ⟨cN, -⟩ := sinTable_near b (j + 64)
  rw [← hθ] at sN
  rw [show ((j + 64 : ℤ) : ℝ) * (π / 128) = θ + π / 2 by rw [hθ]; push_cast; ring, sin_add_pi_div_two] at cN
  obtain ⟨T₀, T₁, T₂⟩ := sinTable_edges b
  have zero : j = 0 → b.sinTable j = ⟨0, 0⟩ := fun h => by rw [h]; exact T₀
  have edge : |j| = 64 → b.sinTable (j + 64) = ⟨0, 0⟩ := fun h => by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 64) |>.1 h with h | h <;> rw [h]
    · exact T₂
    · exact T₀
  have ends : |j| = 64 → (b.sinTable j).hi = 1 ∨ (b.sinTable j).hi = -1 := fun h => by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 64) |>.1 h with h | h <;> rw [h]
    · left; rw [T₁]
    · right; unfold Machine.sinTable Machine.sinEntry; simp [Machine.ddNeg]
  set s := b.sinTable j
  set c := b.sinTable (j + 64)
  have size : ∀ {t : DD ℝ} {v : ℝ}, t.Near v (1.0001 / 2 ^ 105) → |v| ≤ 1 → |t.hi| ≤ 1.0001 ∧ |t.lo| ≤ 1.0001 * U
      ∧ |t.hi - v| ≤ 1.001 * U := fun {t v} n hv => by
    have a : |t.val| ≤ 1.000001 := by have := n.err; have := abs_sub_abs_le_abs_sub t.val v; norm_num at *; linarith
    have h : |t.hi| ≤ 1.0001 := n.ok.hi_le.trans (by rw [hU]; linarith)
    have l : |t.lo| ≤ 1.0001 * U := n.ok.small.trans (by rw [mul_comm]; gcongr)
    refine ⟨h, l, ?_⟩
    have k := n.err
    have t' := abs_sub (t.val - v) t.lo
    rw [show t.val - v - t.lo = t.hi - v by unfold DD.val; ring] at t'
    have : |t.lo| ≤ 1.000901 * U := by
      refine n.ok.small.trans ?_
      have : |t.hi| ≤ 1.0009 := h.trans (by norm_num)
      calc U * |t.hi| ≤ U * 1.0009 := by gcongr
        _ ≤ _ := by linarith
    have : (1.0001 : ℝ) / 2 ^ 105 ≤ 0.00001 * U := by rw [hU]; norm_num
    linarith
  obtain ⟨s₁, s₂, s₃⟩ := size sN (abs_sin_le_one θ)
  obtain ⟨c₁, c₂, c₃⟩ := size cN (abs_cos_le_one θ)
  have sv := sN.err; have cv := cN.err
  have tiny : (1.0001 : ℝ) / 2 ^ 105 ≤ 3e-32 := by norm_num
  replace sv := sv.trans tiny; replace cv := cv.trans tiny
  -- the products
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := b.twoProd_spec hx cN.ok.hi
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := b.twoProd_spec wd sN.ok.hi
  have xc : |x * c.hi| ≤ 1.0001 := by rw [abs_mul]; nlinarith [abs_nonneg c.hi]
  have wa : |w.hi| ≤ 1 := by rw [abs_of_nonneg w₀]; exact w₁
  have ys : |w.hi * s.hi| ≤ 1.0001 := by rw [abs_mul]; nlinarith [abs_nonneg s.hi]
  have hd : (b.quickArcD x w s c) = ⟨b.rnd ((b.twoProd x c.hi).hi - (b.twoProd w.hi s.hi).hi),
      b.rnd (b.rnd (x * c.lo + b.rnd ((b.twoProd x c.hi).lo - (b.twoProd w.hi s.hi).lo))
        - b.rnd (w.hi * s.lo + b.rnd (w.lo * s.hi)))⟩ := rfl
  have ph0 : c.hi = 0 → (b.twoProd x c.hi).hi = 0 := fun h => by simp [Machine.twoProd, h, b.rnd_zero]
  have rh0 : s.hi = 0 → (b.twoProd w.hi s.hi).hi = 0 := fun h => by simp [Machine.twoProd, h, b.rnd_zero]
  intro d
  rw [show d = _ from hd]
  dsimp only
  clear hd d
  set p := b.twoProd x c.hi
  set r := b.twoProd w.hi s.hi
  unfold DD.val at p₃ r₃
  have uxc : U * |x * c.hi| ≤ U * 1.0001 := by gcongr
  have uys : U * |w.hi * s.hi| ≤ U * 1.0001 := by gcongr
  have ηU : η ≤ 1e-30 * U := by rw [hU]; norm_num at ηt ⊢; linarith
  -- against the true products
  have P : |p.hi - x * cos θ| ≤ 2.01 * U := by
    have k : |x * (c.hi - cos θ)| ≤ 1 * (1.001 * U) := abs_mul_le x₁ c₃
    have t := abs_add_le (p.hi - x * c.hi) (x * (c.hi - cos θ))
    rw [show p.hi - x * c.hi + x * (c.hi - cos θ) = p.hi - x * cos θ by ring] at t
    linarith
  have wW : |w.hi - W| ≤ 1.0001e-12 := by
    have t := abs_sub (w.hi + w.lo - W) w.lo
    rw [show w.hi + w.lo - W - w.lo = w.hi - W by ring] at t
    norm_num at *; linarith
  have R : |r.hi - W * sin θ| ≤ 1.01e-12 := by
    have k₁ : |w.hi * (s.hi - sin θ)| ≤ 1 * (1.001 * U) := abs_mul_le wa s₃
    have k₂ : |(w.hi - W) * sin θ| ≤ 1.0001e-12 * 1 := abs_mul_le wW (abs_sin_le_one θ)
    have t := abs_add_le (r.hi - w.hi * s.hi) (w.hi * (s.hi - sin θ) + (w.hi - W) * sin θ)
    have t₂ := abs_add_le (w.hi * (s.hi - sin θ)) ((w.hi - W) * sin θ)
    rw [show r.hi - w.hi * s.hi + (w.hi * (s.hi - sin θ) + (w.hi - W) * sin θ) = r.hi - W * sin θ by ring] at t
    rw [hU] at *; norm_num at *; linarith
  have PR : |p.hi - r.hi - D| ≤ 1.1e-12 := by
    have t := abs_sub (p.hi - x * cos θ) (r.hi - W * sin θ)
    rw [show p.hi - x * cos θ - (r.hi - W * sin θ) = p.hi - r.hi - D by rw [De]; ring] at t
    rw [hU] at P; norm_num at *; linarith
  have dv : |p.hi - r.hi| ≤ |D| + 1.1e-12 := by have := abs_sub_abs_le_abs_sub (p.hi - r.hi) D; linarith
  have ex : IsDouble (p.hi - r.hi) := by
    rcases apart with h | h | ⟨h₁, h₂⟩
    · rw [rh0 (by rw [zero h]), sub_zero]; exact p₁
    · rw [ph0 (by rw [edge h]), zero_sub]; exact r₁.neg
    · refine p₁.sub_of_le r₁ ?_ ?_
      · have := abs_sub_abs_le_abs_sub (x * cos θ) p.hi
        rw [abs_sub_comm] at this; rw [hU] at P; norm_num at *; linarith
      · have := abs_sub_abs_le_abs_sub (W * sin θ) r.hi
        rw [abs_sub_comm] at this; norm_num at *; linarith
  rw [b.rnd_eq ex]
  -- the low part
  have a₁ : |x * c.lo| ≤ 1 * (1.0001 * U) := abs_mul_le x₁ c₂
  have a₂ : |w.hi * s.lo| ≤ 1 * (1.0001 * U) := abs_mul_le wa s₂
  have a₃ : |w.lo * s.hi| ≤ |w.lo| * 1.0001 := by rw [abs_mul]; gcongr
  have L₀ := abs_nonneg w.lo
  set L := |w.lo|
  obtain ⟨e₁, m₁⟩ := rnd_bound b (x := p.lo - r.lo) (X := 2.0003 * U) (by have := abs_sub p.lo r.lo; linarith)
  set z₁ := b.rnd (p.lo - r.lo)
  have u1 : U * (2.0003 * U) ≤ 1e-15 * U := by rw [hU]; norm_num
  obtain ⟨e₂, m₂⟩ := rnd_bound b (x := x * c.lo + z₁) (X := 3.0005 * U) (by have := abs_add_le (x * c.lo) z₁; linarith)
  set z₂ := b.rnd (x * c.lo + z₁)
  have u2 : U * (3.0005 * U) ≤ 1e-15 * U := by rw [hU]; norm_num
  obtain ⟨e₃, m₃⟩ := rnd_bound b (x := w.lo * s.hi) (X := L * 1.0001) a₃
  set z₃ := b.rnd (w.lo * s.hi)
  have uL : U * L ≤ 1.2e-16 * L := by gcongr; rw [hU]; norm_num
  obtain ⟨e₄, m₄⟩ := rnd_bound b (x := w.hi * s.lo + z₃) (X := 1.0002 * U + 1.00011 * L) (by
    have := abs_add_le (w.hi * s.lo) z₃; linarith)
  set z₄ := b.rnd (w.hi * s.lo + z₃)
  have u4 : U * (1.0002 * U + 1.00011 * L) ≤ 1e-15 * U + 1.3e-16 * L := by
    have : U * (1.0002 * U) ≤ 1e-15 * U := by rw [hU]; norm_num
    linarith
  obtain ⟨e₅, m₅⟩ := rnd_bound b (x := z₂ - z₄) (X := 4.001 * U + 1.0002 * L) (by have := abs_sub z₂ z₄; linarith)
  set z₅ := b.rnd (z₂ - z₄)
  have u5 : U * (4.001 * U + 1.0002 * L) ≤ 1e-15 * U + 1.3e-16 * L := by
    have : U * (4.001 * U) ≤ 1e-15 * U := by rw [hU]; norm_num
    linarith
  refine ⟨ex, b.rnd_double _, by linarith, ?_, ?_, fun h => ?_⟩
  · have : |z₂ - z₄| ≤ 1.00011 * L + 4.001 * U + 4e-16 * L := by have := abs_sub z₂ z₄; linarith
    have t := abs_sub_abs_le_abs_sub z₅ (z₂ - z₄)
    have : L * 0.00002 ≤ 2e-17 := by linarith
    have : (2e-17 : ℝ) ≤ U := by rw [hU]; norm_num
    linarith
  · have k₁ : |x * (c.val - cos θ)| ≤ 1 * 3e-32 := abs_mul_le x₁ cv
    have k₂ : |w.hi * (s.val - sin θ)| ≤ 1 * 3e-32 := abs_mul_le wa sv
    have k₃ : |w.lo * (s.hi - sin θ)| ≤ 1e-12 * (1.001 * U) := abs_mul_le wl s₃
    have k₄ : |(w.hi + w.lo - W) * sin θ| ≤ 2.2e-22 * 1 := abs_mul_le we (abs_sin_le_one θ)
    have split : p.hi - r.hi + z₅ - D = (z₅ - (z₂ - z₄)) + (z₂ - (x * c.lo + z₁)) + (z₁ - (p.lo - r.lo)) - (z₄ - (w.hi * s.lo + z₃))
        - (z₃ - w.lo * s.hi) + (p.hi + p.lo - x * c.hi) - (r.hi + r.lo - w.hi * s.hi) + x * (c.val - cos θ) - w.hi * (s.val - sin θ)
        - w.lo * (s.hi - sin θ) - (w.hi + w.lo - W) * sin θ := by rw [De]; unfold DD.val; ring
    rw [split]
    have tri : ∀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d₁ d₂ : ℝ, |c₁ + c₂ + c₃ - c₄ - c₅ + c₆ - c₇ + c₈ - c₉ - d₁ - d₂|
        ≤ |c₁| + |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + |c₇| + |c₈| + |c₉| + |d₁| + |d₂| := fun c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ d₁ d₂ => by
      rw [abs_le]
      constructor <;> linarith [le_abs_self c₁, le_abs_self c₂, le_abs_self c₃, le_abs_self c₄, le_abs_self c₅,
        le_abs_self c₆, le_abs_self c₇, le_abs_self c₈, le_abs_self c₉, le_abs_self d₁, le_abs_self d₂, neg_le_abs c₁, neg_le_abs c₂,
        neg_le_abs c₃, neg_le_abs c₄, neg_le_abs c₅, neg_le_abs c₆, neg_le_abs c₇, neg_le_abs c₈, neg_le_abs c₉, neg_le_abs d₁,
        neg_le_abs d₂]
    refine (tri _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [hU] at *; norm_num at *; linarith
  · rw [ph0 (by rw [edge h]), zero_sub, abs_neg]
    have k : r.hi = w.hi ∨ r.hi = -w.hi := by
      change b.rnd (w.hi * s.hi) = _ ∨ b.rnd (w.hi * s.hi) = _
      rcases ends h with e | e <;> rw [e]
      · left; rw [mul_one]; exact b.rnd_eq wd
      · right; rw [mul_neg_one]; exact b.rnd_eq wd.neg
    rcases k with k | k <;> rw [k] <;> simp only [abs_neg, abs_of_nonneg w₀] <;> linarith

/-! ## The sums -/

def tailHB4 : ℚ × ℚ := hornerBound asinA (fun _ => 10001 / 10000 * u) ((173 / 10000) ^ 2) (10001 / 10000 * u) 4 0
theorem tailHB4_facts : tailHB4.1 ≤ 16670 / 100000 ∧ tailHB4.2 ≤ 334 / 1000 * u := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **The tail**: d.hi + e + d.hi·t·P(t) against asin D, P one term shorter than the lean kernel's. `T` bounds what the
low part's slope leaves out. -/
theorem quickArcTail_err (b : Build) {dh dl D : ℝ} (dh₁ : |dh| ≤ 0.01651) (dl₁ : |dl| ≤ 1e-12) (T : |dl| * dh ^ 4 ≤ 4.1e-22)
    (hD : |dh + dl - D| ≤ 2.3e-22) :
    let t := b.rnd (dh * dh)
    let h := b.horner b.leanAsinCoef t 4 0
    |dh + b.rnd (dl * (1 / 2 * t) + dl) + b.rnd (dh * t) * h - arcsin D| ≤ 1.33e-21 ∧ |h| ≤ 0.1668
      ∧ |b.rnd (dh * t) * h| ≤ 7.6e-7 ∧ |b.rnd (dl * (1 / 2 * t) + dl)| ≤ 1.01e-12 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηt : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have uu : U ≤ 1.2e-16 := by rw [hU]; norm_num
  obtain ⟨H₁, H₂⟩ := tailHB4_facts
  have H₁' : ((tailHB4.1 : ℚ) : ℝ) ≤ 0.1667 := by
    have := (Rat.cast_le (K := ℝ)).2 H₁; norm_num at this ⊢; linarith
  have H₂' : ((tailHB4.2 : ℚ) : ℝ) ≤ 0.334 * U := by
    have := (Rat.cast_le (K := ℝ)).2 H₂; rw [Rat.cast_mul, u_cast] at this; norm_num at this ⊢; linarith
  set z := dh * dh with hz
  have z₀ : 0 ≤ z := mul_self_nonneg dh
  have z₁ : z ≤ 2.7259e-4 := by
    have : z ≤ 0.01651 ^ 2 := by rw [hz, ← sq, ← sq_abs]; gcongr
    norm_num at this ⊢; linarith
  have te := b.rnd_err z
  rw [abs_of_nonneg z₀] at te
  intro t h
  have tz' : |t - z| ≤ 2.726e-4 * U := by
    have a : U * z ≤ U * 2.7259e-4 := by gcongr
    have e : η ≤ 0.00001e-4 * U := by rw [hU]; norm_num at ηt ⊢; linarith
    refine te.trans ?_; linarith
  have tz : |t - z| ≤ ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) := by
    have e : ((10001 / 10000 * u : ℚ) : ℝ) * (((173 / 10000) ^ 2 : ℚ) : ℝ) = 1.0001 * U * 0.0173 ^ 2 := by
      rw [← u_cast]; push_cast; norm_num
    rw [e]; refine tz'.trans ?_; linarith
  have zz : |z| ≤ (((173 / 10000) ^ 2 : ℚ) : ℝ) := by rw [abs_of_nonneg z₀]; push_cast; norm_num; linarith
  obtain ⟨hm, he⟩ := horner_err b (c := b.leanAsinCoef) (a := asinA) (e := fun _ => 10001 / 10000 * u)
    (by norm_num) (by norm_num [u]) (fun _ => by norm_num [u]) zz tz 4 0 (fun i hi => by
      simpa using leanAsinCoef_err b (k := 0 + i) (by omega))
  have e5 := polyFrom_getD leanP z 0
  rw [show leanP.length = 5 by rfl, Nat.sub_zero, List.drop_zero] at e5
  have eP : evalP leanP z = polyFrom (fun k => ((asinA k : ℚ) : ℝ)) z 4 0 + 63 / 2816 * z ^ 4 := by
    rw [← e5, polyFrom_eq, polyFrom_eq]; norm_num [Finset.sum_range_succ, asinA, leanP]
  change _ ≤ ((tailHB4.1 : ℚ) : ℝ) at hm
  change _ ≤ ((tailHB4.2 : ℚ) : ℝ) at he
  change |h - _| ≤ _ at he
  set P := polyFrom (fun k => ((asinA k : ℚ) : ℝ)) z 4 0
  have hP : |h| ≤ 0.16671 := by have := abs_sub_abs_le_abs_sub h P; linarith
  have t₁ : |t| ≤ 2.72601e-4 := by have := abs_sub_abs_le_abs_sub t z; rw [abs_of_nonneg z₀] at this; linarith
  have dz : |dh * t| ≤ 0.01651 * 2.72601e-4 := abs_mul_le dh₁ t₁
  have d3 : |dh * z| ≤ 0.01651 * 2.7259e-4 := abs_mul_le dh₁ (by rwa [abs_of_nonneg z₀])
  obtain ⟨p₁, p₂⟩ := rnd_bound b dz
  set p5 := b.rnd (dh * t)
  have p5m : |p5| ≤ 4.5007e-6 := by refine p₂.trans ?_; norm_num at uu ηt ⊢; linarith
  have pq : |p5 * h| ≤ 4.5007e-6 * 0.16671 := abs_mul_le p5m hP
  -- the low part's share
  have L₀ := abs_nonneg dl
  obtain ⟨f₁, f₂⟩ := rnd_bound b (x := dl * (1 / 2 * t) + dl) (X := 1.002e-12) (by
    rw [show dl * (1 / 2 * t) + dl = dl * (1 + t / 2) by ring]
    have : |1 + t / 2| ≤ 1.0002 := by have := abs_le.1 t₁; rw [abs_le]; constructor <;> linarith
    exact (abs_mul_le dl₁ this).trans (by norm_num))
  set F := b.rnd (dl * (1 / 2 * t) + dl)
  refine ⟨?_, hP.trans (by norm_num), pq.trans (by norm_num), f₂.trans (by norm_num at uu ηt ⊢; linarith)⟩
  have zsq : z = dh ^ 2 := by rw [hz]; ring
  -- the mathematics
  have D₁ : |dh + dl| ≤ 0.01652 := by have := abs_add_le dh dl; norm_num at *; linarith
  have sh₁ := asin_shift (x := dh + dl) (e := D - (dh + dl)) (by linarith) (by rw [abs_sub_comm]; norm_num at *; linarith)
  rw [show dh + dl + (D - (dh + dl)) = D by ring] at sh₁
  have g₁ : 0.9998 ≤ √(1 - (dh + dl) ^ 2) := le_sqrt_of_sq_le (by nlinarith [abs_nonneg (dh + dl), sq_abs (dh + dl)])
  have sh₁' : |arcsin D - arcsin (dh + dl)| ≤ 2.301e-22 := by
    have k : |(D - (dh + dl)) / √(1 - (dh + dl) ^ 2)| ≤ 2.3e-22 / 0.9998 := by
      rw [abs_div, abs_of_pos (show 0 < √(1 - (dh + dl) ^ 2) by linarith), abs_sub_comm]
      exact div_le_div₀ (by norm_num) hD (by norm_num) g₁
    have k₂ : 0.04 * (D - (dh + dl)) ^ 2 ≤ 0.04 * (2.3e-22) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; gcongr
    have := abs_sub_abs_le_abs_sub (arcsin D - arcsin (dh + dl)) ((D - (dh + dl)) / √(1 - (dh + dl) ^ 2))
    norm_num at k k₂ ⊢; linarith only [this, sh₁, k, k₂]
  have sh₂ := asin_shift (x := dh) (e := dl) (by linarith) dl₁
  have sh₂' : 0.04 * dl ^ 2 ≤ 0.04 * (1e-12) ^ 2 := by rw [← sq_abs]; gcongr
  have d2 : dh ^ 2 ≤ 2.7259e-4 := by rw [← zsq]; exact z₁
  have iv := invSqrt_near (y := dh ^ 2) (sq_nonneg _) (by linarith)
  have iv' : |dl / √(1 - dh ^ 2) - dl * (1 + dh ^ 2 / 2)| ≤ 1.54e-22 := by
    rw [div_eq_mul_one_div, ← mul_sub, abs_mul]
    calc |dl| * |1 / √(1 - dh ^ 2) - (1 + dh ^ 2 / 2)| ≤ |dl| * (0.3755 * (dh ^ 2) ^ 2) := by gcongr
      _ = 0.3755 * (|dl| * dh ^ 4) := by ring
      _ ≤ _ := by linarith
  have se := asin_series6 (x := dh) (by linarith)
  have se' : 1.155 * |dh| ^ 13 / 13 ≤ 1e-24 := by
    have : |dh| ^ 13 ≤ 0.01651 ^ 13 := by gcongr
    norm_num at this ⊢; linarith
  have cut : |dh ^ 3 * (63 / 2816 * z ^ 4)| ≤ 5.6e-22 := by
    rw [zsq, show dh ^ 3 * (63 / 2816 * (dh ^ 2) ^ 4) = 63 / 2816 * dh ^ 11 by ring, abs_mul, abs_pow, abs_of_pos (by norm_num)]
    have : |dh| ^ 11 ≤ 0.01651 ^ 11 := by gcongr
    norm_num at this ⊢; linarith
  -- the code's sums
  have i₁ : |F - dl * (1 + dh ^ 2 / 2)| ≤ 1e-27 := by
    have e : F - dl * (1 + dh ^ 2 / 2) = (F - (dl * (1 / 2 * t) + dl)) + dl * (1 / 2 * (t - z)) := by rw [zsq]; ring
    rw [e]
    have a₂ : |dl * (1 / 2 * (t - z))| ≤ 1e-12 * (1 / 2 * (2.726e-4 * U)) := by
      refine abs_mul_le dl₁ ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
    have t₁ := abs_add_le (F - (dl * (1 / 2 * t) + dl)) (dl * (1 / 2 * (t - z)))
    linarith only [a₂, f₁, t₁, ηt, uu, U₀]
  have i₂ : |p5 * h - dh ^ 3 * P| ≤ 3.01e-6 * U := by
    have e : p5 * h - dh ^ 3 * P = (p5 - dh * t) * h + dh * (t - z) * h + (dh * z) * (h - P) := by rw [zsq]; ring
    rw [e]
    have a₂ : |(p5 - dh * t) * h| ≤ (U * (0.01651 * 2.72601e-4) + η) * 0.16671 := abs_mul_le p₁ hP
    have a₃ : |dh * (t - z) * h| ≤ 0.01651 * (2.726e-4 * U) * 0.16671 := abs_mul_le (abs_mul_le dh₁ tz') hP
    have a₄ : |(dh * z) * (h - P)| ≤ 0.01651 * 2.7259e-4 * (0.334 * U) := abs_mul_le d3 (he.trans H₂')
    have t₁ := abs_add_le ((p5 - dh * t) * h + dh * (t - z) * h) ((dh * z) * (h - P))
    have t₂ := abs_add_le ((p5 - dh * t) * h) (dh * (t - z) * h)
    have ηU : η ≤ 1e-20 * U := by rw [hU]; norm_num at ηt ⊢; linarith
    linarith only [a₂, a₃, a₄, t₁, t₂, ηU, U₀]
  have e : dh + F + p5 * h - arcsin D = (F - dl * (1 + dh ^ 2 / 2)) + (p5 * h - dh ^ 3 * P) - (arcsin D - arcsin (dh + dl))
      - (arcsin (dh + dl) - arcsin dh - dl / √(1 - dh ^ 2)) - (dl / √(1 - dh ^ 2) - dl * (1 + dh ^ 2 / 2))
      - (arcsin dh - (dh + dh ^ 3 * evalP leanP (dh ^ 2))) - dh ^ 3 * (63 / 2816 * z ^ 4) := by rw [← zsq, eP]; ring
  rw [e]
  have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ, |x₁ + x₂ - x₃ - x₄ - x₅ - x₆ - x₇| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| :=
    fun x₁ x₂ x₃ x₄ x₅ x₆ x₇ => by
      have := abs_add_le x₁ x₂; have := abs_sub (x₁ + x₂) x₃
      have := abs_sub (x₁ + x₂ - x₃) x₄; have := abs_sub (x₁ + x₂ - x₃ - x₄) x₅
      have := abs_sub (x₁ + x₂ - x₃ - x₄ - x₅) x₆; have := abs_sub (x₁ + x₂ - x₃ - x₄ - x₅ - x₆) x₇; linarith
  refine (tri _ _ _ _ _ _ _).trans ?_
  norm_num at *; linarith only [i₁, i₂, sh₁', sh₂, sh₂', iv', se, se', cut, uu]

set_option maxHeartbeats 4000000 in
/-- **nπ/128 + side·asin D** in parts, for an integer |n| ≤ 128. -/
theorem quickArcSum_near (b : Build) {n : ℤ} (hn : |n| ≤ 128) {side D : ℝ} (hs : side = 1 ∨ side = -1) {d : DD ℝ} (d₁ : IsDouble d.hi)
    (dh₁ : |d.hi| ≤ 0.01651) (dl₁ : |d.lo| ≤ 1e-12) (T : |d.lo| * d.hi ^ 4 ≤ 4.1e-22) (hD : |d.hi + d.lo - D| ≤ 2.3e-22) :
    (b.quickArcSum (n : ℝ) side d).Near (n * (π / 128) + side * arcsin D) 1.45e-21 7.7e-7 := by
  have hU := U_val; have U₀ := U_pos; have hη := η_pos
  have ηt : η ≤ 1e-60 := by have := η_le_200; norm_num at this ⊢; linarith
  have uu : U ≤ 1.2e-16 := by rw [hU]; norm_num
  obtain ⟨sa, ss⟩ := side_cases hs
  obtain ⟨t₁, t₂, t₃, t₄⟩ := quickArcTail_err b dh₁ dl₁ T hD
  obtain ⟨Ph, Pl, P₁, P₂, P₃, P₄⟩ := piStep_facts b
  have nd : IsDouble (n : ℝ) := isDouble_int (hn.trans (by norm_num))
  have na : |(n : ℝ)| ≤ 128 := by rw [← Int.cast_abs]; exact_mod_cast hn
  have eq : b.quickArcSum (n : ℝ) side d = ⟨(b.fastTwoSum (b.twoProd (n : ℝ) b.ddPiStep.hi).hi (side * d.hi)).hi,
      side * b.rnd (d.hi * b.rnd (d.hi * d.hi)), b.horner b.leanAsinCoef (b.rnd (d.hi * d.hi)) 4 0,
      b.rnd ((b.fastTwoSum (b.twoProd (n : ℝ) b.ddPiStep.hi).hi (side * d.hi)).lo + b.rnd ((b.twoProd (n : ℝ) b.ddPiStep.hi).lo
        + b.rnd (n * b.ddPiStep.lo + side * b.rnd (d.lo * (1 / 2 * b.rnd (d.hi * d.hi)) + d.lo))))⟩ := rfl
  rw [eq]
  clear eq
  set PS := b.ddPiStep
  set t := b.rnd (d.hi * d.hi)
  set h := b.horner b.leanAsinCoef t 4 0
  set p5 := b.rnd (d.hi * t) with hp5
  set e := b.rnd (d.lo * (1 / 2 * t) + d.lo)
  obtain ⟨q₁, q₂, qv, qh, ql⟩ := b.twoProd_spec nd Ph
  have sd := side_double hs d₁
  have sdh : |side * d.hi| = |d.hi| := by rw [abs_mul, sa, one_mul]
  have lead : Leads (b.twoProd (n : ℝ) PS.hi).hi (side * d.hi) := by
    rcases eq_or_ne n 0 with z | z
    · right; left; simp [Machine.twoProd, z, b.rnd_zero]
    · left
      have n₁ : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs z
      have k : 0.02454 ≤ |(n : ℝ) * PS.hi| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ PS.hi)]; nlinarith
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * PS.hi) (b.twoProd (n : ℝ) PS.hi).hi
      rw [abs_sub_comm] at this
      have : U * |(n : ℝ) * PS.hi| ≤ 1.2e-16 * |(n : ℝ) * PS.hi| := by gcongr
      rw [sdh]; norm_num at *; linarith
  obtain ⟨vO, vv, vh⟩ := b.fastTwoSum_spec q₁ sd lead
  set q := b.twoProd (n : ℝ) PS.hi
  set v := b.fastTwoSum q.hi (side * d.hi)
  have kP : |(n : ℝ) * PS.hi| ≤ 128 * 0.02455 := abs_mul_le na (by rw [abs_of_nonneg (by linarith)]; exact P₂)
  have ukP : U * |(n : ℝ) * PS.hi| ≤ 1.2e-16 * (128 * 0.02455) := mul_le_mul uu kP (abs_nonneg _) (by norm_num)
  have ql₁ : |q.lo| ≤ 4e-16 := by norm_num at *; linarith
  have vl₁ : |v.lo| ≤ 4e-16 := by
    have a : |v.hi| ≤ 3.2 := by
      have := vO.val_le
      have r := b.rnd_err (q.hi + side * d.hi)
      have s := abs_add_le q.hi (side * d.hi)
      have := abs_sub_abs_le_abs_sub q.hi ((n : ℝ) * PS.hi)
      have := abs_sub_abs_le_abs_sub (b.rnd (q.hi + side * d.hi)) (q.hi + side * d.hi)
      have : U * |q.hi + side * d.hi| ≤ 1.2e-16 * |q.hi + side * d.hi| := by gcongr
      rw [vh]; norm_num at *; linarith
    calc |v.lo| ≤ U * |v.hi| := vO.small
      _ ≤ 1.2e-16 * 3.2 := by gcongr
      _ ≤ _ := by norm_num
  have kl : |(n : ℝ) * PS.lo| ≤ 128 * 1e-17 := abs_mul_le na P₃
  have sei : |side * e| ≤ 1.01e-12 := by rw [abs_mul, sa, one_mul]; exact t₄
  obtain ⟨e₁, m₁⟩ := rnd_bound b (x := n * PS.lo + side * e) (X := 1.02e-12) (by
    have := abs_add_le ((n : ℝ) * PS.lo) (side * e); norm_num at *; linarith)
  set z₁ := b.rnd (n * PS.lo + side * e)
  obtain ⟨e₂, m₂⟩ := rnd_bound b (x := q.lo + z₁) (X := 1.03e-12) (by have := abs_add_le q.lo z₁; norm_num at *; linarith)
  set z₂ := b.rnd (q.lo + z₁)
  obtain ⟨e₃, m₃⟩ := rnd_bound b (x := v.lo + z₂) (X := 1.04e-12) (by have := abs_add_le v.lo z₂; norm_num at *; linarith)
  set z₃ := b.rnd (v.lo + z₂)
  have c₁ : |side * p5 * h| ≤ 7.6e-7 := by rw [mul_assoc, abs_mul, sa, one_mul]; exact t₃
  have rest : |side * p5 * h + z₃| ≤ 7.6001e-7 := by have := abs_add_le (side * p5 * h) z₃; norm_num at *; linarith
  refine ⟨vO.hi, side_double hs (b.rnd_double _), b.rnd_double _, ?_, rest.trans (by norm_num), ?_⟩
  · change |h| ≤ _; exact t₂.trans (by norm_num)
  change |v.hi + (side * p5 * h + z₃) - (n * (π / 128) + side * arcsin D)| + U * (|z₃| + |side * p5 * h + z₃|) ≤ _
  have total : |v.hi + (side * p5 * h + z₃) - (n * (π / 128) + side * arcsin D)| ≤ 1.331e-21 := by
    have split : v.hi + (side * p5 * h + z₃) - (n * (π / 128) + side * arcsin D) = side * (d.hi + e + p5 * h - arcsin D)
        + (z₃ - (v.lo + z₂)) + (z₂ - (q.lo + z₁)) + (z₁ - (n * PS.lo + side * e)) + (q.val - n * PS.hi) + n * (PS.val - π / 128) := by
      have : v.hi + v.lo = q.hi + side * d.hi := vv
      unfold DD.val; linear_combination this
    rw [split]
    have k₆ : |(n : ℝ) * (PS.val - π / 128)| ≤ 128 * 1e-33 := abs_mul_le na P₄
    have k₁ : |side * (d.hi + e + p5 * h - arcsin D)| ≤ 1.33e-21 := by rw [abs_mul, sa, one_mul]; exact t₁
    have tri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| :=
      fun x₁ x₂ x₃ x₄ x₅ x₆ => by
        have := abs_add_le x₁ x₂; have := abs_add_le (x₁ + x₂) x₃; have := abs_add_le (x₁ + x₂ + x₃) x₄
        have := abs_add_le (x₁ + x₂ + x₃ + x₄) x₅; have := abs_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆; linarith
    refine (tri _ _ _ _ _ _).trans ?_
    norm_num at *; linarith only [k₁, k₆, e₁, e₂, e₃, qv, uu, ηt]
  have : U * (|z₃| + |side * p5 * h + z₃|) ≤ 1.2e-16 * (1.05e-12 + 7.6001e-7) := by
    refine mul_le_mul uu (add_le_add ?_ rest) (by positivity) (by norm_num)
    norm_num at *; linarith
  norm_num at *; linarith

/-! ## The kernel -/

/-- What the root's rest leaves out of asin's slope: the root is at least 0.01235, or d is the root itself. -/
theorem arc_slope {y l dh dl W : ℝ} (y₀ : 0 ≤ y) (y₁ : y ≤ 1) (yl : |l| * y ≤ 1.52 * U * y ^ 2 + 0.51 * U) (hl : |l| ≤ 3e-13)
    (hW : |y + l - W| ≤ 2.2e-22) (dh₁ : |dh| ≤ 0.01651) (dl₁ : |dl| ≤ 1.0001 * |l| + 7 * U)
    (edge : W < 0.01235 → |dh| ≤ 1.001 * y) : |dl| * dh ^ 4 ≤ 4.1e-22 := by
  have hU := U_val; have U₀ := U_pos
  have l₀ := abs_nonneg l
  have e : dh ^ 4 = |dh| ^ 4 := by rw [show dh ^ 4 = (dh ^ 2) ^ 2 by ring, ← sq_abs dh]; ring
  have h₀ := abs_nonneg dh
  rw [e]
  have a := abs_le.1 hl; have w := abs_le.1 hW
  rcases lt_or_ge W 0.01235 with g | g
  · have k := edge g
    have y₂ : y ≤ 0.01236 := by norm_num at *; linarith
    have ly : |l| * y ≤ 0.5103 * U := by
      have : y ^ 2 ≤ 0.01236 ^ 2 := by gcongr
      have : U * y ^ 2 ≤ U * 0.01236 ^ 2 := by gcongr
      linarith
    have d3 : |dh| ^ 3 ≤ 0.01651 ^ 3 := by gcongr
    calc |dl| * |dh| ^ 4 ≤ (1.0001 * |l| + 7 * U) * |dh| ^ 4 := by gcongr
      _ = 1.0001 * (|l| * |dh|) * |dh| ^ 3 + 7 * U * |dh| ^ 4 := by ring
      _ ≤ 1.0001 * (|l| * (1.001 * y)) * 0.01651 ^ 3 + 7 * U * 0.01651 ^ 4 := by gcongr
      _ = 1.0001 * 1.001 * 0.01651 ^ 3 * (|l| * y) + 7 * 0.01651 ^ 4 * U := by ring
      _ ≤ 1.0001 * 1.001 * 0.01651 ^ 3 * (0.5103 * U) + 7 * 0.01651 ^ 4 * U := by gcongr
      _ ≤ _ := by rw [hU]; norm_num
  · have y₂ : 0.012349 ≤ y := by norm_num at *; linarith
    have l₁ : |l| ≤ 41.5 * U := by
      by_contra hc
      push Not at hc
      have h₁ : 41.5 * U * y < |l| * y := by gcongr
      have h₂ : 0 ≤ U * ((y - 0.012349) * (1 - y)) := mul_nonneg U₀.le (mul_nonneg (by linarith) (by linarith))
      have h₃ : U * y ^ 2 ≤ U * (1.012349 * y - 0.012349) := by linarith
      have h₄ : U * 0.012349 ≤ U * y := by gcongr
      linarith
    calc |dl| * |dh| ^ 4 ≤ (1.0001 * (41.5 * U) + 7 * U) * 0.01651 ^ 4 := by gcongr; linarith
      _ ≤ _ := by rw [hU]; norm_num

set_option maxHeartbeats 1000000 in
/-- **The quick kernel of asin and acos**, in every build. -/
theorem quickArc_near (b : Build) (acos : Bool) {x : ℝ} (hx : IsDouble x) (h : |x| ≤ 1) :
    (b.quickArcParts acos x).Near (if acos then arccos x else arcsin x) 1.45e-21 7.7e-7 := by
  obtain ⟨P₀, hP, H₀, hH, wd, w₀, w₁, we, wl, wy⟩ := quickArcRoot_err b hx h
  obtain ⟨k₁, k₂, k₃, k₄⟩ := quickArcSize_spec h P₀ hP H₀ hH
  have def' : b.quickArcParts acos x = b.quickArcSum (((if acos then 64 - (if x < 0 then
        -(quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi : ℤ)
        else quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi) else (if x < 0 then
        -(quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi : ℤ)
        else quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi) : ℤ)) : ℝ) (if acos then -1 else 1)
      (b.quickArcD x (b.quickArcRoot (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi
          (b.rnd ((b.fastTwoSum 1 (-(b.twoProd x x).hi)).lo - (b.twoProd x x).lo)))
        (b.sinTable (if x < 0 then -(quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi : ℤ)
          else quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi))
        (b.sinTable ((if x < 0 then -(quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi : ℤ)
          else quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi) + 64))) := rfl
  rw [def']
  clear def'
  set w := b.quickArcRoot (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi
    (b.rnd ((b.fastTwoSum 1 (-(b.twoProd x x).hi)).lo - (b.twoProd x x).lo))
  set k := quickArcSize (b.twoProd x x).hi (b.fastTwoSum 1 (-(b.twoProd x x).hi)).hi
  clear P₀ hP H₀ hH
  set j : ℤ := if x < 0 then -(k : ℤ) else k with hj
  -- with x's sign
  have key : |arcsin x - j * (π / 128)| ≤ 0.0165 ∧ (j = 0 ∨ |j| = 64 ∨ (|sin (arcsin x - j * (π / 128))| + 1e-5 ≤ |x * cos (j * (π / 128))|
      ∧ |sin (arcsin x - j * (π / 128))| + 1e-5 ≤ |√(1 - x ^ 2) * sin (j * (π / 128))|)) ∧ (√(1 - x ^ 2) < 0.01235 → |j| = 64) := by
    by_cases c : x < 0
    · have jk : j = -(k : ℤ) := by rw [hj]; simp [c]
      have e : arcsin x - (j : ℝ) * (π / 128) = -(arcsin |x| - k * (π / 128)) := by
        rw [abs_of_neg c, arcsin_neg, jk]; push_cast; ring
      have ja : |j| = k := by rw [jk, abs_neg]; exact abs_of_nonneg (by positivity)
      refine ⟨by rw [e, abs_neg]; exact k₂, ?_, fun h => by rw [ja]; exact_mod_cast k₄ h⟩
      rcases k₃ with h | h | ⟨h₁, h₂⟩
      · left; omega
      · right; left; rw [ja]; exact_mod_cast h
      · right; right
        rw [e, sin_neg, abs_neg, jk]
        push_cast
        rw [neg_mul, cos_neg, sin_neg, abs_mul, mul_neg, abs_neg]
        exact ⟨h₁.trans (by gcongr; exact le_abs_self _), h₂.trans (le_abs_self _)⟩
    · have jk : j = k := by rw [hj]; simp [c]
      have ja : |j| = k := by rw [jk]; exact abs_of_nonneg (by positivity)
      rw [abs_of_nonneg (not_lt.1 c)] at k₂ k₃
      refine ⟨by rw [jk]; exact_mod_cast k₂, ?_, fun h => by rw [ja]; exact_mod_cast k₄ h⟩
      rcases k₃ with h | h | ⟨h₁, h₂⟩
      · left; omega
      · right; left; rw [ja]; exact_mod_cast h
      · right; right
        rw [jk]; push_cast
        exact ⟨h₁.trans (le_abs_self _), h₂.trans (le_abs_self _)⟩
  obtain ⟨ang, apart, edge⟩ := key
  have ja : |j| ≤ 64 := by rw [hj]; split_ifs <;> [rw [abs_neg]; skip] <;> rw [abs_of_nonneg (by positivity)] <;> omega
  clear_value j w
  obtain ⟨d₁, -, d₃, d₄, d₅, d₆⟩ := quickArcD_err b hx h wd w₀ w₁ we (wl.trans (by norm_num)) (j := j) rfl (abs_sin_le_abs.trans ang) apart
  set d := b.quickArcD x w (b.sinTable j) (b.sinTable (j + 64))
  have T := arc_slope w₀ w₁ wy wl we d₃ d₄ (fun h => d₆ (edge h))
  have dl₁ : |d.lo| ≤ 1e-12 := by
    have : U ≤ 1.2e-16 := by rw [U_val]; norm_num
    norm_num at *; linarith
  have aD : arcsin (sin (arcsin x - j * (π / 128))) = arcsin x - j * (π / 128) := by
    have := abs_le.1 ang; have := pi_gt_three
    exact arcsin_sin (by linarith) (by linarith)
  have go := fun (n : ℤ) (hn : |n| ≤ 128) (side : ℝ) (hs : side = 1 ∨ side = -1) => quickArcSum_near b hn hs d₁ d₃ dl₁ T d₅
  cases acos with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have := go j (by omega) 1 (.inl rfl)
    rwa [aD, show (j : ℝ) * (π / 128) + 1 * (arcsin x - j * (π / 128)) = arcsin x by ring] at this
  | true =>
    simp only [ite_true]
    have := go (64 - j) (by have := abs_le.1 ja; rw [abs_le]; omega) (-1) (.inr rfl)
    rwa [aD, show ((64 - j : ℤ) : ℝ) * (π / 128) + -1 * (arcsin x - j * (π / 128)) = arccos x by
      rw [arccos_eq_pi_div_two_sub_arcsin]; push_cast; ring] at this

end Libq
