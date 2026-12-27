module

public import Libq.HypCore
public import Libq.RootCore

/-!
# exp of a multivector on the integer path

`ga_exp_core` (include/q/units/detail/geoalg_exp.hpp) at any precision. For `x = a + y` with `y² = -z` a number,
`e^x = e^a (C + S y)`, where `C = cos √z` and `S = sin √z / √z`, or cosh and sinh of `√-z` for `z < 0`. Each part of the
result is within the error that the core states, even if that bound, a `double` in the code, comes out a tenth lower.
-/

@[expose] public section

namespace Libq
open Finset Real

/-! ## The functions -/

noncomputable def gaCos (z : ℝ) : ℝ := if 0 ≤ z then cos √z else cosh √(-z)
noncomputable def gaSin (z : ℝ) : ℝ := if z = 0 then 1 else if 0 < z then sin √z / √z else sinh √(-z) / √(-z)

/-! ## The code -/

/-- `sqrt_exact_q`: `⌊√x · 2^S⌋`. -/
def sqrtQ (x : ℚ) (S : ℕ) : ℤ := (iroot 2 (x.num.natAbs * x.den * 2 ^ (2 * S)) / x.den : ℕ)

/-- Two fixed-point values and their bounds, in units. -/
structure Pair where
  c : ℤ
  s : ℤ
  ec : ℚ
  es : ℚ

/-- `C` and `S`: by their series in `z` for `|z| ≤ ½`, else from `sin` and `cos`, or `e^λ`, of `λ = √|z|`. -/
def gaPair (MagL H S : ℕ) (z : ℚ) : Pair :=
  let T := S + MagL + 4
  let zq := nearDiv (z.num * 2 ^ S) z.den
  if zq ≤ 2 ^ (S - 1) ∧ -2 ^ (S - 1) ≤ zq then
    ⟨seriesQ (fun k => (2 * k).factorial) zq S (seriesTerms (4 / 5) 2 S) 0,
      seriesQ (fun k => (2 * k + 1).factorial) zq S (seriesTerms (4 / 5) 3 S) 0, 9, 9⟩
  else if 2 ^ (S - 1) < zq then
    let lam := sqrtQ z T
    let s := quadrantQ S (restQ S T lam) (quarterQ T lam)
    let c := quadrantQ S (restQ S T lam) (quarterQ T lam + 1)
    ⟨c.value, truncDiv (s.value * 2 ^ S) (nearDiv lam (2 ^ (T - S))).toNat, c.error, 2 * s.error + 6⟩
  else
    let lam := sqrtQ (-z) S
    let e := expFixed (H + 1) S 1 lam
    let k := (S - e.scale).toNat
    let ev := e.value * 2 ^ k
    let inv := truncDiv (2 ^ (2 * S)) ev.toNat
    let eev : ℚ := e.error * 2 ^ k
    let ec := (eev + (eev / 2.7 + 1)) / 2 + 1
    ⟨nearDiv (ev + inv) 2, truncDiv (nearDiv (ev - inv) 2 * 2 ^ S) lam.toNat, ec, 1.5 * ec + 6 * 2 ^ H⟩

/-- `e^a` at scale `2^S` and its bound; 1 where the argument has no scalar part. -/
def gaScale (KE S : ℕ) : Option ℚ → ℤ × ℕ
  | none => (2 ^ S, 0)
  | some a =>
    let e := expFixed KE S 1 (nearDiv (a.num * 2 ^ S) a.den)
    let k := S - e.scale
    if 0 ≤ k then (e.value * 2 ^ k.toNat, e.error * 2 ^ k.toNat)
    else (nearDiv e.value (2 ^ (-k).toNat), e.error / 2 ^ (-k).toNat + 1)

/-- The part's value and its bound: the scalar part for `y` none, else the coefficient of the blade. -/
def gaPart (MagY MagL KE H S : ℕ) (a : Option ℚ) (z : ℚ) (y : Option ℚ) : ℤ × ℚ :=
  let p := gaPair MagL H S z
  let e := gaScale KE S a
  match y with
  | none => (truncDiv (e.1 * p.c) (2 ^ S), 1.1 * (e.2 * 2 ^ H + p.ec * 2 ^ KE))
  | some y => (truncDiv (truncDiv (e.1 * p.s) (2 ^ S) * nearDiv (y.num * 2 ^ S) y.den) (2 ^ S),
      1.1 * (e.2 * 2 ^ H + p.es * 2 ^ KE) * 2 ^ MagY + 2 ^ (KE + H))

/-- `approx_within<60>`: at the first coarser scale `2^(S-n)` where the bound is below `2^60`. -/
def approxWithin (v : ℤ) (S : ℕ) (e : ℚ) : Approx :=
  let n : ℕ := (⌊e⌋.toNat / 2 ^ 60 : ℕ).size
  if n = 0 then ⟨v, S, ⌊e⌋.toNat + 1⟩ else ⟨nearDiv v (2 ^ n), (S : ℤ) - n, ⌊e / 2 ^ n⌋.toNat + 2⟩

/-- `ga_exp_core::run<W>`, with the bound `e` that the code's `double`s give; `sign` is the part's against its blade. -/
def gaExpCore (MagY MagL KE H : ℕ) (a : Option ℚ) (z : ℚ) (y : Option ℚ) (sign : ℤ) (e : ℚ) (W : ℕ) : Approx :=
  let S := W + 12 + (KE + H + MagY + 2)
  approxWithin (sign * (gaPart MagY MagL KE H S a z y).1) S e

/-! ## Reading the inputs -/

theorem readQ_err (x : ℚ) (S : ℕ) : |(nearDiv (x.num * 2 ^ S) x.den : ℝ) - x * 2 ^ S| ≤ 1 / 2 := by
  have h := nearDiv_err (x.num * 2 ^ S) x.den_pos
  have d₀ : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  have : ((x.num * 2 ^ S : ℤ) : ℝ) / x.den = x * 2 ^ S := by rw [Rat.cast_def x]; push_cast; field_simp
  rwa [this] at h

theorem sqrtQ_err {x : ℚ} (hx : 0 ≤ x) (S : ℕ) : (sqrtQ x S : ℝ) ≤ √x * 2 ^ S ∧ √x * 2 ^ S < sqrtQ x S + 1 := by
  have x₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have key : (√x * 2 ^ S * x.den) ^ 2 = ((x.num.natAbs * x.den * 2 ^ (2 * S) : ℕ) : ℝ) := by
    push_cast
    rw [num_den, abs_of_nonneg x₀, mul_pow, mul_pow, sq_sqrt x₀, ← pow_mul, mul_comm S 2]; ring
  obtain ⟨h₁, h₂⟩ := floor_root (by norm_num) (iroot_spec (.inl rfl) _) x.den_pos (by positivity) key
  unfold sqrtQ
  rw [Int.cast_natCast]
  exact ⟨h₁, h₂⟩

/-! ## The series in z, |z| ≤ ½ -/

/-- Each series is within 5.3 units for an argument of either sign within half a unit of `y`, `|y| ≤ 0.51`. -/
theorem seriesQ_half_err {den : ℕ → ℕ} (h₀ : ∀ k, 0 < den k) {S : ℕ} (hS : 10 ≤ S) {x : ℤ} {y : ℝ} (hy : |y| ≤ 0.51)
    (hxy : |(x : ℝ) - y * 2 ^ S| ≤ 1 / 2) (n j : ℕ) :
    |(seriesQ den x S n j : ℝ) - altSum den y n j * 2 ^ S| ≤ 5.3 ∧ |altSum den y n j| ≤ 2.05 := by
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
    have hx' : |(x : ℝ)| ≤ 0.5105 * 2 ^ S := by
      have h₁ := abs_sub_abs_le_abs_sub (x : ℝ) (y * 2 ^ S)
      rw [abs_mul, abs_of_pos s₁] at h₁
      have : |y| * 2 ^ S ≤ 0.51 * 2 ^ S := by gcongr
      linarith
    have m : |p * x / 2 ^ S - A * y * 2 ^ S| ≤ 3.75 := by
      have e : p * x / 2 ^ S - A * y * 2 ^ S = ((p - A * 2 ^ S) * x + A * 2 ^ S * (x - y * 2 ^ S)) / 2 ^ S := by
        field_simp; ring
      rw [e, abs_div, abs_of_pos s₁, div_le_iff₀ s₁]
      calc _ ≤ |(p - A * 2 ^ S) * x| + |A * 2 ^ S * (x - y * 2 ^ S)| := abs_add_le _ _
        _ = |p - A * 2 ^ S| * |(x : ℝ)| + |A| * 2 ^ S * |(x : ℝ) - y * 2 ^ S| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos s₁]
        _ ≤ 5.3 * (0.5105 * 2 ^ S) + 2.05 * 2 ^ S * (1 / 2) := by gcongr
        _ ≤ _ := by linarith
    constructor
    · have e : (coefQ (den j) S : ℝ) - c - (1 / den j - A * y) * 2 ^ S
          = (coefQ (den j) S - 2 ^ S / den j) - (c - p * x / 2 ^ S) - (p * x / 2 ^ S - A * y * 2 ^ S) := by ring
      rw [e]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
      linarith
    · exact (abs_sub _ _).trans (by linarith [one j])

theorem altSum_zero (den : ℕ → ℕ) (n j : ℕ) : altSum den 0 n j = 1 / den j := by
  cases n <;> simp [altSum]

/-- The omitted term of a series whose length is for `|R| ≤ 4/5`, at scale `2^S`. -/
theorem omitted_le {R : ℝ} (hR : |R| ≤ 0.8) {off S : ℕ} (ho : 2 ≤ off) :
    |R| ^ (2 * seriesTerms (4 / 5) off S + off) / (2 * seriesTerms (4 / 5) off S + off).factorial * 2 ^ S ≤ 1 / 8 := by
  have h := seriesTerms_spec (R := 4 / 5) (by norm_num) (by norm_num) ho S
  generalize seriesTerms (4 / 5) off S = n at *
  have h' : ((4 / 5 : ℝ)) ^ (2 * n + off) / (2 * n + off).factorial < 1 / 2 ^ (S + 3) := by
    have : (((4 / 5 : ℚ) ^ (2 * n + off) / (2 * n + off).factorial : ℚ) : ℝ) < ((1 / 2 ^ (S + 3) : ℚ) : ℝ) :=
      Rat.cast_lt.2 (of_half h)
    push_cast at this; exact this
  calc _ ≤ (4 / 5 : ℝ) ^ (2 * n + off) / (2 * n + off).factorial * 2 ^ S := by gcongr; linarith
    _ ≤ 1 / 2 ^ (S + 3) * 2 ^ S := by gcongr
    _ = 1 / 8 := by rw [pow_add]; field_simp; norm_num

/-- The same after a division by `R`. -/
theorem omitted_div_le {R : ℝ} (R₀ : 0 < R) (hR : R ≤ 0.8) (S : ℕ) :
    R ^ (2 * seriesTerms (4 / 5) 3 S + 3) / (2 * seriesTerms (4 / 5) 3 S + 3).factorial / R * 2 ^ S ≤ 0.16 := by
  have h := omitted_le (R := 0.8) (by norm_num [abs_of_pos]) (off := 3) (S := S) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.8)] at h
  generalize seriesTerms (4 / 5) 3 S = n at *
  have f₀ : (0 : ℝ) < (2 * n + 3).factorial := by exact_mod_cast Nat.factorial_pos _
  have e : R ^ (2 * n + 3) / (2 * n + 3).factorial / R * 2 ^ S = R ^ (2 * n + 2) / (2 * n + 3).factorial * 2 ^ S := by
    rw [pow_succ R (2 * n + 2)]; field_simp
  have e' : (0.8 : ℝ) ^ (2 * n + 3) / (2 * n + 3).factorial * 2 ^ S
      = 0.8 * ((0.8 : ℝ) ^ (2 * n + 2) / (2 * n + 3).factorial * 2 ^ S) := by rw [pow_succ (0.8 : ℝ) (2 * n + 2)]; ring
  rw [e]
  rw [e'] at h
  calc _ ≤ (0.8 : ℝ) ^ (2 * n + 2) / (2 * n + 3).factorial * 2 ^ S := by gcongr
    _ ≤ _ := by linarith

theorem gaSeries_err {S : ℕ} (hS : 26 ≤ S) {z : ℝ} (hz : |z| ≤ 0.51) {zq : ℤ} (hq : |(zq : ℝ) - z * 2 ^ S| ≤ 1 / 2) :
    |(seriesQ (fun k => (2 * k).factorial) zq S (seriesTerms (4 / 5) 2 S) 0 : ℝ) - gaCos z * 2 ^ S| ≤ 9
      ∧ |(seriesQ (fun k => (2 * k + 1).factorial) zq S (seriesTerms (4 / 5) 3 S) 0 : ℝ) - gaSin z * 2 ^ S| ≤ 9 := by
  have s₀ : (0 : ℝ) < 2 ^ S := by positivity
  have hc := (seriesQ_half_err (den := fun k => (2 * k).factorial) (fun _ => Nat.factorial_pos _) (by omega) hz hq
    (seriesTerms (4 / 5) 2 S) 0).1
  have hs := (seriesQ_half_err (den := fun k => (2 * k + 1).factorial) (fun _ => Nat.factorial_pos _) (by omega) hz hq
    (seriesTerms (4 / 5) 3 S) 0).1
  -- what the sums leave out, at scale S
  suffices h : |altSum (fun k => (2 * k).factorial) z (seriesTerms (4 / 5) 2 S) 0 - gaCos z| * 2 ^ S ≤ 0.25
      ∧ |altSum (fun k => (2 * k + 1).factorial) z (seriesTerms (4 / 5) 3 S) 0 - gaSin z| * 2 ^ S ≤ 0.25 by
    obtain ⟨tc, ts⟩ := h
    have scale : ∀ t : ℝ, |t| * 2 ^ S = |t * 2 ^ S| := fun t => by rw [abs_mul, abs_of_pos s₀]
    rw [scale, sub_mul] at tc ts
    constructor
    · exact (abs_sub_le _ _ _).trans (by linarith)
    · exact (abs_sub_le _ _ _).trans (by linarith)
  have oc : ∀ R : ℝ, |R| ≤ 0.8 → _ := fun R h => omitted_le h (off := 2) (S := S) le_rfl
  have os : ∀ R : ℝ, 0 < R → R ≤ 0.8 → _ := fun R h h' => omitted_div_le h h' S
  generalize seriesTerms (4 / 5) 2 S = n at *
  generalize seriesTerms (4 / 5) 3 S = m at *
  have root : ∀ w : ℝ, 0 < w → w ≤ 0.51 → 0 < √w ∧ √w ≤ 0.8 := fun w h h' =>
    ⟨sqrt_pos.2 h, sqrt_le_iff.2 ⟨by norm_num, by linarith⟩⟩
  rcases lt_trichotomy z 0 with h | rfl | h
  · obtain ⟨R₀, R₁⟩ := root (-z) (by linarith) (by linarith [(abs_le.1 hz).1])
    have sq : -√(-z) ^ 2 = z := by rw [sq_sqrt (by linarith)]; ring
    have oc := oc _ (by rwa [abs_of_pos R₀])
    have os := os _ R₀ R₁
    rw [gaCos, gaSin, ite_eq_right (by linarith), ite_eq_right h.ne, ite_eq_right (by linarith)]
    set R := √(-z)
    have aR : |R| ≤ 1 := by rw [abs_of_pos R₀]; linarith
    have tc := cosh_trunc aR n
    have ts := sinh_trunc aR m
    rw [sq] at tc ts
    rw [abs_of_pos R₀] at ts
    constructor
    · rw [abs_sub_comm]
      calc _ ≤ 1.5 * (|R| ^ (2 * n + 2) / (2 * n + 2).factorial) * 2 ^ S := by gcongr
        _ ≤ _ := by linarith
    · generalize altSum _ z m 0 = A at *
      have e : |A - sinh R / R| = |sinh R - A * R| / R := by
        rw [show A - sinh R / R = -((sinh R - A * R) / R) by field_simp; ring, abs_neg, abs_div, abs_of_pos R₀]
      rw [e]
      calc _ ≤ 1.5 * (R ^ (2 * m + 3) / (2 * m + 3).factorial) / R * 2 ^ S := by gcongr
        _ = 1.5 * (R ^ (2 * m + 3) / (2 * m + 3).factorial / R * 2 ^ S) := by ring
        _ ≤ _ := by linarith
  · simp only [altSum_zero, gaCos, gaSin]; norm_num
  · obtain ⟨R₀, R₁⟩ := root z h (by linarith [(abs_le.1 hz).2])
    have sq : √z ^ 2 = z := sq_sqrt h.le
    have oc := oc _ (by rwa [abs_of_pos R₀])
    have os := os _ R₀ R₁
    rw [gaCos, gaSin, ite_eq_left h.le, ite_eq_right h.ne', ite_eq_left h]
    set R := √z
    have ec : altSum (fun k => (2 * k).factorial) z n 0 = cosSum (n + 1) R := by
      rw [altSum_eq, cosSum, ← sq]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, pow_mul]
    have es : altSum (fun k => (2 * k + 1).factorial) z m 0 * R = sinSum (m + 1) R := by
      rw [altSum_eq, sinSum, sum_mul, ← sq]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, ← pow_mul, pow_succ]; ring
    have tc := cos_sub_cosSum n R
    have ts := sin_sub_sinSum m R
    rw [← ec] at tc
    rw [← es, abs_of_pos R₀] at ts
    constructor
    · rw [abs_sub_comm]
      calc _ ≤ |R| ^ (2 * n + 2) / (2 * n + 2).factorial * 2 ^ S := by gcongr
        _ ≤ _ := by linarith
    · generalize altSum _ z m 0 = A at *
      have e : |A - sin R / R| = |sin R - A * R| / R := by
        rw [show A - sin R / R = -((sin R - A * R) / R) by field_simp; ring, abs_neg, abs_div, abs_of_pos R₀]
      rw [e]
      calc _ ≤ R ^ (2 * m + 3) / (2 * m + 3).factorial / R * 2 ^ S := by gcongr
        _ ≤ _ := by linarith

/-! ## A quotient by λ ≥ 0.7 -/

/-- `x/b` at scale `s` for `x` near `α s` and `b` within a unit of `β s`. -/
theorem quotient_near {s α β d x : ℝ} {b : ℤ} (hs : 67108864 ≤ s) (hβ : 0.707 ≤ β) (hx : |x - α * s| ≤ d)
    (hb : |(b : ℝ) - β * s| ≤ 1) : |x * s / b - α / β * s| ≤ 1.42 * d + 2.02 * |α| := by
  have s₀ : 0 < s := by linarith
  have β₀ : 0 < β := by linarith
  have d₀ : 0 ≤ d := (abs_nonneg _).trans hx
  have b₁ : β * s - 1 ≤ b := by linarith [(abs_le.1 hb).1]
  have b₂ : 0.70699 * s ≤ b := by nlinarith
  have b₀ : (0 : ℝ) < b := by nlinarith
  have e : x * s / b - α / β * s = (x - α * s) * (s / b) - α * (b - β * s) * (s / b) / β := by field_simp; ring
  have q : s / b ≤ 1.4145 := by rw [div_le_iff₀ b₀]; linarith
  have q₀ : 0 ≤ s / b := by positivity
  rw [e]
  refine (abs_sub _ _).trans ?_
  have t₁ : |(x - α * s) * (s / b)| ≤ d * 1.4145 := by rw [abs_mul, abs_of_nonneg q₀]; gcongr
  have t₂ : |α * (b - β * s) * (s / b) / β| ≤ |α| * 1 * 1.4145 / 0.707 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg q₀, abs_of_pos β₀]; gcongr
  have : |α| * 1 * 1.4145 / 0.707 ≤ 2.02 * |α| := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg α]
  linarith

/-! ## C and S -/

theorem sixtyfour_le {S : ℕ} (hS : 26 ≤ S) : (67108864 : ℝ) ≤ 2 ^ S := by
  calc (67108864 : ℝ) = 2 ^ 26 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hS

theorem toNat_cast {n : ℤ} (h : 0 ≤ n) : ((n.toNat : ℕ) : ℝ) = n := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

/-- `λ` past ½: from a square past ½. -/
theorem lam_ge {w : ℝ} (h : 1 / 2 ≤ w) : 0.7071 ≤ √w := le_sqrt_of_sq_le (by linarith)

theorem gaTrig_err {MagL S : ℕ} (hM : 1 ≤ MagL) (hS : 26 ≤ S) {z : ℚ} (hz : (1 / 2 : ℝ) ≤ z) (hL : √(z : ℝ) ≤ 2 ^ MagL) :
    let T := S + MagL + 4
    let lam := sqrtQ z T
    let s := quadrantQ S (restQ S T lam) (quarterQ T lam)
    let c := quadrantQ S (restQ S T lam) (quarterQ T lam + 1)
    |(c.value : ℝ) - gaCos z * 2 ^ S| ≤ c.error ∧ 9 ≤ c.error
      ∧ |(truncDiv (s.value * 2 ^ S) (nearDiv lam (2 ^ (T - S))).toNat : ℝ) - gaSin z * 2 ^ S| ≤ 2 * s.error + 6 := by
  intro T lam s c
  have s₁ := sixtyfour_le hS
  have z₀ : (0 : ℚ) ≤ z := by
    have : (0 : ℝ) ≤ z := by linarith
    exact_mod_cast this
  have l₁ := lam_ge hz
  have lq := sqrtQ_err z₀ T
  change (lam : ℝ) ≤ _ ∧ _ < (lam : ℝ) + 1 at lq
  have hq : |(lam : ℝ) - √(z : ℝ) * 2 ^ T| ≤ 1 := by rw [abs_le]; constructor <;> linarith [lq.1, lq.2]
  obtain ⟨r₁, r₂⟩ := trig_reduce hM hS (x := √(z : ℝ)) (by rwa [abs_of_nonneg (sqrt_nonneg _)]) hq
  have hs := quadrantQ_holds hS r₁ r₂ (quarterQ T lam)
  have hc := quadrantQ_holds hS r₁ r₂ (quarterQ T lam + 1)
  change s.Holds _ at hs
  change c.Holds _ at hc
  have scS : s.scale = (S : ℕ) := rfl
  have scC : c.scale = (S : ℕ) := rfl
  have erS : s.error = 20 ∨ s.error = 18 := quadrantQ_error _ _ _
  have erC : c.error = 20 ∨ c.error = 18 := quadrantQ_error _ _ _
  have hTS : 1 ≤ T - S := by omega
  have hT : T = S + (T - S) := by omega
  change |√(z : ℝ) - (quarterQ T lam : ℝ) * (π / 2)| ≤ _ at r₁
  unfold Approx.Holds at hs hc
  rw [scS, zpow_natCast, sub_add_cancel] at hs
  rw [scC, zpow_natCast] at hc
  have shift : √(z : ℝ) - (quarterQ T lam : ℝ) * (π / 2) + ((quarterQ T lam + 1 : ℤ) : ℝ) * (π / 2)
      = √(z : ℝ) + π / 2 := by push_cast; ring
  rw [shift, sin_add_pi_div_two] at hc
  clear_value c s lam T
  have z₁ : (0 : ℝ) < z := by linarith
  rw [gaCos, gaSin, ite_eq_left z₁.le, ite_eq_right z₁.ne', ite_eq_left z₁]
  refine ⟨by rw [abs_sub_comm]; exact hc, ?_, ?_⟩
  · omega
  · -- λ again at scale S
    have b₁ : |(nearDiv lam (2 ^ (T - S)) : ℝ) - √(z : ℝ) * 2 ^ S| ≤ 1 := by
      have h := nearDiv_err lam (d := 2 ^ (T - S)) (by positivity)
      have t₂ : (2 : ℝ) ≤ 2 ^ (T - S) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hTS
      have e : √(z : ℝ) * 2 ^ S = √(z : ℝ) * 2 ^ T / 2 ^ (T - S) := by
        conv_rhs => rw [hT, pow_add, ← hT]
        field_simp
      push_cast at h
      have : |(lam : ℝ) / 2 ^ (T - S) - √(z : ℝ) * 2 ^ S| ≤ 1 / 2 := by
        rw [e, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (T - S)), div_le_iff₀ (by positivity)]
        linarith
      exact (abs_sub_le _ _ _).trans (by linarith)
    set b := nearDiv lam (2 ^ (T - S))
    have b₀ : 0 < b := by
      have : (0 : ℝ) < b := by nlinarith [(abs_le.1 b₁).1]
      exact_mod_cast this
    rw [abs_sub_comm] at hs
    have q := quotient_near s₁ (by linarith) hs b₁
    have t := truncDiv_err (s.value * 2 ^ S) (d := b.toNat) (by omega)
    rw [toNat_cast b₀.le] at t
    push_cast at t
    have e₂ : (s.error : ℝ) ≤ 20 := by
      have : s.error ≤ 20 := by omega
      exact_mod_cast this
    have := abs_sin_le_one √(z : ℝ)
    exact (abs_sub_le _ _ _).trans ((add_le_add t q).trans (by linarith))

/-- `exp_fixed`'s three results. -/
theorem expFixed_form (K S : ℕ) (t : ℤ) :
    expFixed K S 1 t = ⟨1, -(K + 2), 0⟩ ∨ expFixed K S 1 t = ⟨1, S + 2, 1⟩
      ∨ ∃ k : ℤ, k = expSteps S t ∧ k ≤ K ∧ (expFixed K S 1 t).scale = S - k ∧ (expFixed K S 1 t).error = 12 + 2 * k.natAbs := by
  unfold expFixed
  dsimp only
  split_ifs with h₁ h₂
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_, rfl, by omega, rfl, by dsimp only; omega⟩)

/-- `exp_fixed` states its result where the result is below `2^K`: no stand-in for a large value. -/
theorem expFixed_holds {K S : ℕ} (hS : K + 24 ≤ S) {x : ℝ} (hx : |x| ≤ 65536) (xK : exp x < 2 ^ K) {t : ℤ}
    (e₁ : |(t : ℝ) - x * 2 ^ S| ≤ 1) :
    (expFixed K S 1 t).Holds (exp x) ∧ expFixed K S 1 t ≠ ⟨1, -(K + 2), 0⟩ := by
  have hold : (expFixed K S 1 t).Holds (exp x) := by
    rcases expFixed_cases (dt := 1) hS hx (by norm_num) (by exact_mod_cast e₁) with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, -⟩
    · exact absurd xK (not_lt.2 h)
    · rw [h]; exact below_holds (exp_pos x) h'
    · exact h
  refine ⟨hold, fun h => ?_⟩
  rw [h] at hold
  unfold Approx.Holds at hold
  dsimp only at hold
  rw [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero, Int.cast_one] at hold
  have q : exp x * 2 ^ (-(K + 2) : ℤ) < 2 ^ K * 2 ^ (-(K + 2) : ℤ) := by gcongr
  rw [hold, ← zpow_natCast, ← zpow_add₀ (by norm_num), show (K : ℤ) + -(K + 2) = -2 by ring] at q
  norm_num at q

/-- An approx shifted up to scale `2^S`. -/
theorem Approx.up {a : Approx} {y : ℝ} (h : a.Holds y) {S k : ℕ} (hs : a.scale = S - k) :
    |((a.value * 2 ^ k : ℤ) : ℝ) - y * 2 ^ S| ≤ a.error * 2 ^ k := by
  unfold Approx.Holds at h
  rw [hs, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast] at h
  have k₀ : (0 : ℝ) < 2 ^ k := by positivity
  have e : ((a.value * 2 ^ k : ℤ) : ℝ) - y * 2 ^ S = -((y * (2 ^ S / 2 ^ k) - a.value) * 2 ^ k) := by
    push_cast; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos k₀]; gcongr

/-- cosh and sinh from `v` near `L s`, `L = e^λ ≥ 2`, and the truncated `s²/v`. -/
theorem hyp_near {s L v e i : ℝ} (hs : 67108864 ≤ s) (hL : 2 ≤ L) (hv : |v - L * s| ≤ e) (he : e ≤ s / 1000)
    (hi : |i - s * s / v| ≤ 1) :
    |(v + i) / 2 - (L + 1 / L) / 2 * s| ≤ (e + (e / 2.7 + 1)) / 2
      ∧ |(v - i) / 2 - (L - 1 / L) / 2 * s| ≤ (e + (e / 2.7 + 1)) / 2 := by
  have s₀ : 0 < s := by linarith
  have L₀ : 0 < L := by linarith
  have e₀ : 0 ≤ e := (abs_nonneg _).trans hv
  have v₁ : 1.999 * s ≤ v := by nlinarith [(abs_le.1 hv).1]
  have v₀ : 0 < v := by nlinarith
  have k : |s * s / v - 1 / L * s| ≤ e / 2.7 := by
    have : s * s / v - 1 / L * s = -((v - L * s) * (s / (v * L))) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < s / (v * L))]
    have : s / (v * L) ≤ 1 / 2.7 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc _ ≤ e * (1 / 2.7) := by gcongr
      _ = _ := by ring
  have d : |i - 1 / L * s| ≤ e / 2.7 + 1 := (abs_sub_le _ (s * s / v) _).trans (by linarith)
  constructor
  · rw [show (v + i) / 2 - (L + 1 / L) / 2 * s = ((v - L * s) + (i - 1 / L * s)) / 2 by ring, abs_div, abs_two]
    gcongr; exact (abs_add_le _ _).trans (add_le_add hv d)
  · rw [show (v - i) / 2 - (L - 1 / L) / 2 * s = ((v - L * s) - (i - 1 / L * s)) / 2 by ring, abs_div, abs_two]
    gcongr; exact (abs_sub _ _).trans (add_le_add hv d)

/-- `n` units more than the exponent are far below the scale. -/
theorem units_small {n K S : ℕ} (hn : n ≤ K) (hK : K ≤ 2001) (hS : K + 32 ≤ S) :
    ((12 + 2 * n : ℕ) : ℝ) * 2 ^ n ≤ 2 ^ S / 1000000 := by
  have h : ((12 + 2 * n : ℕ) : ℝ) ≤ 4014 := by exact_mod_cast (by omega : 12 + 2 * n ≤ 4014)
  calc _ ≤ (4014 : ℝ) * 2 ^ K := by gcongr; norm_num
    _ ≤ 2 ^ (K + 32) / 1000000 := by rw [pow_add]; have : (0 : ℝ) < 2 ^ K := by positivity
                                     norm_num; linarith
    _ ≤ _ := by gcongr; norm_num

theorem sinh_div_le {l : ℝ} (h : 0 < l) : sinh l / l ≤ exp l := by
  rw [div_le_iff₀ h, sinh_eq]
  have h₁ := add_one_le_exp (-(2 * l))
  have h₂ : exp (-l) = exp l * exp (-(2 * l)) := by rw [← exp_add]; congr 1; ring
  rw [h₂]; nlinarith [exp_pos l]

theorem gaHyp_err {H S : ℕ} (h₂ : 2 ≤ H) (hH : H ≤ 2000) (hS : H + 33 ≤ S) {z : ℚ} (hz : (z : ℝ) ≤ -(1 / 2))
    (hE : exp √(-(z : ℝ)) ≤ 2 ^ (H - 2)) :
    let lam := sqrtQ (-z) S
    let e := expFixed (H + 1) S 1 lam
    let k := (S - e.scale).toNat
    let ev := e.value * 2 ^ k
    let inv := truncDiv (2 ^ (2 * S)) ev.toNat
    let eev : ℚ := e.error * 2 ^ k
    let ec := (eev + (eev / 2.7 + 1)) / 2 + 1
    |(nearDiv (ev + inv) 2 : ℝ) - gaCos z * 2 ^ S| ≤ ec ∧ 9 ≤ ec
      ∧ |(truncDiv (nearDiv (ev - inv) 2 * 2 ^ S) lam.toNat : ℝ) - gaSin z * 2 ^ S| ≤ (1.5 * ec + 6 * 2 ^ H : ℚ) := by
  intro lam e k ev inv eev ec
  have s₁ := sixtyfour_le (S := S) (by omega)
  have s₀ : (0 : ℝ) < 2 ^ S := by positivity
  have z₀ : (0 : ℚ) ≤ -z := by
    have : (0 : ℝ) ≤ ((-z : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have l₁ : 0.7071 ≤ √(-(z : ℝ)) := lam_ge (by linarith)
  have lq := sqrtQ_err z₀ S
  push_cast at lq
  change (lam : ℝ) ≤ _ ∧ _ < (lam : ℝ) + 1 at lq
  rw [gaCos, gaSin, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  set l := √(-(z : ℝ))
  have hq : |(lam : ℝ) - l * 2 ^ S| ≤ 1 := by rw [abs_le]; constructor <;> linarith [lq.1, lq.2]
  have g₁ := log_two_gt_d9
  have g₂ := log_two_lt_d9
  -- L = e^λ
  have L₂ : 2 ≤ exp l := by
    calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have lmax : |l| ≤ 65536 := by
    have : l ≤ (H - 2 : ℕ) * log 2 := by
      rw [← exp_le_exp, exp_nat_mul, exp_log (by norm_num)]; exact hE
    have h' : ((H - 2 : ℕ) : ℝ) ≤ 2000 := by exact_mod_cast (by omega : H - 2 ≤ 2000)
    rw [abs_of_pos (by linarith)]
    calc l ≤ _ := this
      _ ≤ 2000 * 1 := by gcongr; linarith
      _ ≤ _ := by norm_num
  have EH : exp l < 2 ^ (H + 1) := hE.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hold, not₁⟩ := expFixed_holds (by omega) lmax EH hq
  obtain ⟨st, -, -, -⟩ := expSteps_spec (by omega : 24 ≤ S) lmax (dt := 1) (by norm_num) hq
  have kpos : 0 < expSteps S lam := by
    have : 1 ≤ l * (1 / log 2) := by rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    have : (0 : ℝ) < expSteps S lam := by linarith [(abs_le.1 st).1]
    exact_mod_cast this
  have form := expFixed_form (H + 1) S lam
  change e.Holds _ at hold
  change e ≠ _ at not₁
  change e = _ ∨ e = _ ∨ ∃ k : ℤ, _ ∧ _ ∧ e.scale = _ ∧ e.error = _ at form
  have hk' : k = (S - e.scale).toNat := rfl
  have hev : ev = e.value * 2 ^ k := rfl
  have heev : eev = e.error * 2 ^ k := rfl
  have hinv : inv = truncDiv (2 ^ (2 * S)) ev.toNat := rfl
  have hec : ec = (eev + (eev / 2.7 + 1)) / 2 + 1 := rfl
  clear_value ec inv eev ev k e lam
  rcases form with h | h | ⟨n, hn, nK, sc, er⟩
  · exact absurd h (by exact_mod_cast not₁)
  · exfalso
    rw [h] at hold
    unfold Approx.Holds at hold
    dsimp only at hold
    rw [zpow_add₀ (by norm_num), zpow_natCast] at hold
    norm_num at hold
    nlinarith [(abs_le.1 hold).2]
  have n₀ : 0 < n := by rw [hn]; exact kpos
  have hk : (k : ℤ) = n := by rw [hk', sc]; omega
  have kK : k ≤ H + 1 := by omega
  have er : e.error = 12 + 2 * k := by omega
  have up := Approx.up hold (S := S) (k := k) (by rw [sc, hk])
  rw [← hev] at up
  have small := units_small kK (by omega) (by omega : H + 1 + 32 ≤ S)
  rw [← er] at small
  have eevR : ((eev : ℚ) : ℝ) = e.error * 2 ^ k := by rw [heev]; push_cast; ring
  have eev₁₂ : 12 ≤ ((eev : ℚ) : ℝ) := by
    rw [eevR]
    have : (12 : ℝ) ≤ e.error := by exact_mod_cast (by omega : 12 ≤ e.error)
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  rw [← eevR] at up small
  have ev₀ : 0 < ev := by
    have : (0 : ℝ) < ev := by nlinarith [(abs_le.1 up).1]
    exact_mod_cast this
  have hi : |(inv : ℝ) - 2 ^ S * 2 ^ S / ev| ≤ 1 := by
    have h := truncDiv_err (2 ^ (2 * S)) (d := ev.toNat) (by omega)
    rw [toNat_cast ev₀.le, ← hinv] at h
    push_cast at h
    rwa [two_mul, pow_add] at h
  obtain ⟨c₁, s₂⟩ := hyp_near s₁ L₂ up (by linarith) hi
  have ecR : ((ec : ℚ) : ℝ) = (eev + (eev / 2.7 + 1)) / 2 + 1 := by
    rw [hec]; push_cast; norm_num
  have f₁ : (4 : ℝ) ≤ (eev : ℝ) / 2.7 := by rw [le_div_iff₀ (by norm_num)]; linarith
  generalize (eev : ℝ) / 2.7 = f at *
  have cosh' : cosh l = (exp l + 1 / exp l) / 2 := by rw [cosh_eq, exp_neg, one_div]
  have sinh' : sinh l = (exp l - 1 / exp l) / 2 := by rw [sinh_eq, exp_neg, one_div]
  have r₁ := nearDiv_err (ev + inv) (d := 2) (by norm_num)
  have r₂ := nearDiv_err (ev - inv) (d := 2) (by norm_num)
  push_cast at r₁ r₂
  rw [← cosh'] at c₁
  rw [← sinh'] at s₂
  rw [ecR]
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add r₁ c₁ |>.trans (by linarith)), ?_, ?_⟩
  · have : (9 : ℝ) ≤ ec := by rw [ecR]; linarith
    exact_mod_cast this
  · have x₁ : |(nearDiv (ev - inv) 2 : ℝ) - sinh l * 2 ^ S| ≤ ec - 1 / 2 := by
      rw [ecR]; exact (abs_sub_le _ _ _).trans (add_le_add r₂ s₂ |>.trans (by linarith))
    have lam₀ : 0 < lam := by
      have : (0 : ℝ) < lam := by nlinarith [(abs_le.1 hq).1]
      exact_mod_cast this
    have q := quotient_near s₁ (by linarith) x₁ hq
    have t := truncDiv_err (nearDiv (ev - inv) 2 * 2 ^ S) (d := lam.toNat) (by omega)
    rw [toNat_cast lam₀.le] at t
    push_cast at t
    have sig : |sinh l| ≤ 2 ^ H := by
      rw [abs_of_nonneg (sinh_nonneg_iff.2 (by linarith)), sinh_eq]
      have := exp_pos (-l)
      have : (2 : ℝ) ^ (H - 2) ≤ 2 ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [exp_pos l]
    have H₁ : (1 : ℝ) ≤ 2 ^ H := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ ec := by rw [ecR]; linarith
    push_cast
    refine (abs_sub_le _ _ _).trans ((add_le_add t q).trans ?_)
    norm_num at this ⊢
    linarith

/-- **`C` and `S` are within their bounds**, of at least 9 units, and at most `2^(H-2)`. -/
theorem gaPair_err {MagL H S : ℕ} (hM : 1 ≤ MagL) (h₂ : 2 ≤ H) (hH : H ≤ 2000) (hS : H + 33 ≤ S) {z : ℚ}
    (hL : 0 < (z : ℝ) → √(z : ℝ) ≤ 2 ^ MagL) (hE : (z : ℝ) < 0 → exp √(-(z : ℝ)) ≤ 2 ^ (H - 2)) :
    let p := gaPair MagL H S z
    |(p.c : ℝ) - gaCos z * 2 ^ S| ≤ p.ec ∧ 9 ≤ p.ec ∧ |(p.s : ℝ) - gaSin z * 2 ^ S| ≤ p.es ∧ 9 ≤ p.es := by
  have r := readQ_err z S
  have s₀ : (0 : ℝ) < 2 ^ S := by positivity
  have s₁ := sixtyfour_le (S := S) (by omega)
  have half : (2 : ℝ) ^ S = 2 * 2 ^ (S - 1) := by rw [← pow_succ']; congr 1; omega
  unfold gaPair
  dsimp only
  set zq := nearDiv (z.num * 2 ^ S) z.den
  split_ifs with c₁ c₂
  · have a : (zq : ℝ) ≤ 2 ^ (S - 1) := by exact_mod_cast c₁.1
    have b : -(2 : ℝ) ^ (S - 1) ≤ zq := by exact_mod_cast c₁.2
    have hz : |(z : ℝ)| ≤ 0.51 := by
      obtain ⟨r₁, r₂⟩ := abs_le.1 r
      rw [abs_le]; constructor <;> nlinarith
    obtain ⟨hc, hs⟩ := gaSeries_err (by omega) hz r
    norm_num
    exact ⟨hc, hs⟩
  · have a : (2 : ℝ) ^ (S - 1) + 1 ≤ zq := by exact_mod_cast c₂
    have hz : (1 / 2 : ℝ) ≤ z := by nlinarith [(abs_le.1 r).2]
    obtain ⟨hc, c₉, hs⟩ := gaTrig_err hM (by omega : 26 ≤ S) hz (hL (by linarith))
    have e₁₈ := quadrantQ_error S (restQ S (S + MagL + 4) (sqrtQ z (S + MagL + 4))) (quarterQ (S + MagL + 4) (sqrtQ z (S + MagL + 4)))
    generalize quadrantQ S _ (quarterQ (S + MagL + 4) (sqrtQ z (S + MagL + 4)) + 1) = c at *
    generalize quadrantQ S _ (quarterQ (S + MagL + 4) (sqrtQ z (S + MagL + 4))) = w at *
    generalize truncDiv (w.value * 2 ^ S) _ = v at *
    have : (18 : ℚ) ≤ w.error := by exact_mod_cast (by omega : 18 ≤ w.error)
    have : (9 : ℚ) ≤ c.error := by exact_mod_cast c₉
    refine ⟨by push_cast; exact hc, this, by push_cast; exact hs, by linarith⟩
  · have c₃ : zq < -2 ^ (S - 1) := by
      by_contra h
      exact c₁ ⟨by omega, by omega⟩
    have a : (zq : ℝ) + 1 ≤ -2 ^ (S - 1) := by exact_mod_cast c₃
    have hz : (z : ℝ) ≤ -(1 / 2) := by nlinarith [(abs_le.1 r).1]
    have h := gaHyp_err h₂ hH hS hz (hE (by linarith))
    dsimp only at h
    generalize sqrtQ (-z) S = lam at *
    generalize expFixed (H + 1) S 1 lam = e at *
    generalize (S - e.scale).toNat = k at *
    generalize e.value * 2 ^ k = ev at *
    generalize truncDiv (2 ^ (2 * S)) ev.toNat = inv at *
    generalize ((e.error : ℚ) * 2 ^ k + (e.error * 2 ^ k / 2.7 + 1)) / 2 + 1 = ec at *
    obtain ⟨hc, c₉, hs⟩ := h
    refine ⟨hc, c₉, hs, ?_⟩
    have : (0 : ℚ) ≤ 2 ^ H := by positivity
    linarith

/-! ## e^a -/

/-- **`e^a` is within 1.5 times its bound**, and that bound is far below the scale. -/
theorem gaScale_err {KE S : ℕ} (h₂ : 2 ≤ KE) (hK : KE ≤ 2000) (hS : KE + 33 ≤ S) {a : Option ℚ}
    (ha : ∀ x ∈ a, |(x : ℝ)| ≤ 65536 ∧ exp x ≤ 2 ^ (KE - 2)) :
    let e := gaScale KE S a
    |(e.1 : ℝ) - (a.elim 1 fun x => exp x) * 2 ^ S| ≤ 1.5 * e.2 ∧ 1.5 * (e.2 : ℝ) ≤ 2 ^ S / 100000 := by
  have s₁ := sixtyfour_le (S := S) (by omega)
  cases a with
  | none =>
    simp only [gaScale, Option.elim]
    norm_num
    positivity
  | some x =>
    obtain ⟨hx, hE⟩ := ha x rfl
    have r := (readQ_err x S).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have EK : exp (x : ℝ) < 2 ^ KE := hE.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
    obtain ⟨hold, not₁⟩ := expFixed_holds (by omega : KE + 24 ≤ S) hx EK r
    have form := expFixed_form KE S (nearDiv (x.num * 2 ^ S) x.den)
    unfold gaScale
    dsimp only [Option.elim]
    generalize expFixed KE S 1 (nearDiv (x.num * 2 ^ S) x.den) = e at *
    -- a finer scale: the shift down rounds
    have down : ∀ n : ℕ, e.scale = S + n → (e.error : ℝ) ≤ 14 * 2 ^ n →
        |(nearDiv e.value (2 ^ n) : ℝ) - exp x * 2 ^ S| ≤ 1.5 * ((e.error / 2 ^ n + 1 : ℕ) : ℝ)
          ∧ 1.5 * ((e.error / 2 ^ n + 1 : ℕ) : ℝ) ≤ 2 ^ S / 100000 := by
      intro n hn he
      have n₀ : (0 : ℝ) < 2 ^ n := by positivity
      have d := nearDiv_err e.value (d := 2 ^ n) (by positivity)
      push_cast at d
      unfold Approx.Holds at hold
      rw [hn, zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast] at hold
      have v : |(e.value : ℝ) / 2 ^ n - exp x * 2 ^ S| ≤ e.error / 2 ^ n := by
        have : (e.value : ℝ) / 2 ^ n - exp x * 2 ^ S = -((exp x * (2 ^ S * 2 ^ n) - e.value) / 2 ^ n) := by field_simp; ring
        rw [this, abs_neg, abs_div, abs_of_pos n₀]; gcongr
      have q : (e.error : ℝ) / 2 ^ n ≤ ((e.error / 2 ^ n : ℕ) : ℝ) + 1 := by
        have := (Nat.lt_div_mul_add (a := e.error) (b := 2 ^ n) (by positivity)).le
        rw [div_le_iff₀ n₀, add_mul, one_mul]; exact_mod_cast this
      have q' : ((e.error / 2 ^ n : ℕ) : ℝ) ≤ 14 := by
        refine Nat.cast_div_le.trans ?_
        push_cast
        rwa [div_le_iff₀ n₀]
      have q₀ : (0 : ℝ) ≤ ((e.error / 2 ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast [Nat.cast_add] at q q' q₀ ⊢
      exact ⟨(abs_sub_le _ _ _).trans ((add_le_add d v).trans (by linarith)), by linarith⟩
    rcases form with h | h | ⟨n, -, nK, sc, er⟩
    · exact absurd h not₁
    · have := down 2 (by rw [h]; norm_num) (by rw [h]; norm_num)
      have e₁ : ¬ (0 : ℤ) ≤ S - e.scale := by rw [h]; dsimp only; omega
      have e₂ : (-((S : ℤ) - e.scale)).toNat = 2 := by rw [h]; dsimp only; omega
      rw [ite_eq_right e₁, e₂]; exact this
    · rw [sc, show (S : ℤ) - (S - n) = n by ring]
      by_cases n₀ : 0 ≤ n
      · rw [ite_eq_left n₀]
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le n₀
        have up := Approx.up hold (S := S) (k := m) sc
        have small := units_small (n := m) (K := KE) (by omega) (by omega) (by omega : KE + 32 ≤ S)
        rw [show 12 + 2 * m = e.error by omega] at small
        simp only [Int.toNat_natCast]
        have p₀ : (0 : ℝ) ≤ e.error * 2 ^ m := by positivity
        have s₀ : (0 : ℝ) < 2 ^ S := by positivity
        push_cast at up ⊢
        exact ⟨up.trans (by linarith), by linarith⟩
      · rw [ite_eq_right n₀]
        have t : ((-n).toNat : ℤ) = -n := by omega
        refine down (-n).toNat (by rw [sc]; omega) ?_
        have := Nat.lt_two_pow_self (n := (-n).toNat)
        have : e.error ≤ 14 * 2 ^ (-n).toNat := by omega
        exact_mod_cast this

/-! ## The products -/

/-- `a b/s` for `a` near `A s`, `b` near `B s`. -/
theorem product_near {s A B a b da db KA KB : ℝ} (s₀ : 0 < s) (ha : |a - A * s| ≤ 1.5 * da) (hb : |b - B * s| ≤ db)
    (hA : |A| ≤ KA / 4) (hB : |B| ≤ KB / 4) (small : 1.5 * da ≤ s / 100000) (hd : 9 ≤ db) (hK : 4 ≤ KA) :
    |a * b / s - A * B * s| ≤ 0.4 * (da * KB + db * KA) := by
  have e : a * b / s - A * B * s = A * (b - B * s) + B * (a - A * s) + (a - A * s) / s * (b - B * s) := by field_simp; ring
  have q : |(a - A * s) / s| ≤ 1 / 100000 := by
    rw [abs_div, abs_of_pos s₀, div_le_iff₀ s₀]; linarith
  have da₀ : 0 ≤ 1.5 * da := (abs_nonneg _).trans ha
  have KB₀ : 0 ≤ KB / 4 := (abs_nonneg _).trans hB
  have t₁ : |A * (b - B * s)| ≤ KA / 4 * db := by rw [abs_mul]; gcongr
  have t₂ : |B * (a - A * s)| ≤ KB / 4 * (1.5 * da) := by rw [abs_mul]; gcongr
  have t₃ : |(a - A * s) / s * (b - B * s)| ≤ 1 / 100000 * db := by rw [abs_mul]; gcongr
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have : 0 ≤ da * KB := by nlinarith
  nlinarith

/-- **`ga_exp_core` is within nine tenths of its stated bound**: `e^a C`, or `e^a S y`. So a bound that the code's
`double`s compute a tenth too low still holds. -/
theorem gaPart_err {MagY MagL KE H S : ℕ} (hM : 1 ≤ MagL) (h₂ : 2 ≤ H) (hH : H ≤ 2000) (hS : H + 33 ≤ S)
    (k₂ : 2 ≤ KE) (hK : KE ≤ 2000) (kS : KE + 33 ≤ S) {a : Option ℚ} {z : ℚ} {y : Option ℚ}
    (hL : 0 < (z : ℝ) → √(z : ℝ) ≤ 2 ^ MagL) (hE : (z : ℝ) < 0 → exp √(-(z : ℝ)) ≤ 2 ^ (H - 2))
    (ha : ∀ x ∈ a, |(x : ℝ)| ≤ 65536 ∧ exp x ≤ 2 ^ (KE - 2)) (hy : ∀ x ∈ y, |(x : ℝ)| ≤ 2 ^ MagY) :
    let v := gaPart MagY MagL KE H S a z y
    let E := a.elim 1 fun x => exp (x : ℝ)
    |(v.1 : ℝ) - (y.elim (E * gaCos z) fun y => E * gaSin z * y) * 2 ^ S| ≤ 0.9 * v.2 := by
  intro v E
  have s₁ := sixtyfour_le (S := S) (by omega)
  have s₀ : (0 : ℝ) < 2 ^ S := by positivity
  obtain ⟨pc, c₉, ps, s₉⟩ := gaPair_err hM h₂ hH hS hL hE
  obtain ⟨pe, small⟩ := gaScale_err k₂ hK kS ha
  have four : ∀ n : ℕ, 2 ≤ n → (2 : ℝ) ^ (n - 2) = 2 ^ n / 4 := fun n h => by
    rw [eq_div_iff (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel h]
  have KA : (4 : ℝ) ≤ 2 ^ KE := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) k₂
  have KB : (4 : ℝ) ≤ 2 ^ H := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h₂
  -- the factors' bounds
  have E₁ : |E| ≤ 2 ^ KE / 4 := by
    change |a.elim 1 fun x => exp (x : ℝ)| ≤ _
    cases a with
    | none => simp only [Option.elim]; rw [abs_one]; linarith
    | some x => simp only [Option.elim]; rw [abs_of_pos (exp_pos _), ← four KE k₂]; exact (ha x rfl).2
  have C₁ : |gaCos z| ≤ 2 ^ H / 4 := by
    unfold gaCos
    split_ifs with h
    · exact (abs_cos_le_one _).trans (by linarith)
    · push Not at h
      rw [abs_of_pos (cosh_pos _), ← four H h₂, cosh_eq]
      have := hE h
      have : exp (-√(-(z : ℝ))) ≤ exp √(-(z : ℝ)) := exp_le_exp.2 (by linarith [sqrt_nonneg (-(z : ℝ))])
      linarith
  have S₁ : |gaSin z| ≤ 2 ^ H / 4 := by
    unfold gaSin
    split_ifs with h h'
    · rw [abs_one]; linarith
    · have l₀ := sqrt_pos.2 h'
      rw [abs_div, abs_of_pos l₀, div_le_iff₀ l₀]
      have : |sin √(z : ℝ)| ≤ √(z : ℝ) := by
        have h := abs_sin_sub_sin_le √(z : ℝ) 0
        rwa [sin_zero, sub_zero, sub_zero, abs_of_pos l₀] at h
      nlinarith
    · have h'' : (z : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 h') h
      have l₀ := sqrt_pos.2 (by linarith : 0 < -(z : ℝ))
      rw [abs_of_pos (div_pos (sinh_pos_iff.2 l₀) l₀), ← four H h₂]
      exact (sinh_div_le l₀).trans (hE h'')
  have c₉ : (9 : ℝ) ≤ (gaPair MagL H S z).ec := by exact_mod_cast c₉
  have s₉ : (9 : ℝ) ≤ (gaPair MagL H S z).es := by exact_mod_cast s₉
  have Pc := product_near s₀ pe pc E₁ C₁ small c₉ KA
  have Ps := product_near s₀ pe ps E₁ S₁ small s₉ KA
  have hv : v = gaPart MagY MagL KE H S a z y := rfl
  unfold gaPart at hv
  dsimp only at hv
  change |_ - E * _ * _| ≤ _ at Pc Ps
  clear_value E v
  generalize gaPair MagL H S z = p at *
  generalize gaScale KE S a = e at *
  have da : (0 : ℝ) ≤ e.2 := Nat.cast_nonneg _
  cases y with
  | none =>
    rw [hv]
    simp only [Option.elim]
    have t := truncDiv_err (e.1 * p.c) (d := 2 ^ S) (by positivity)
    push_cast at t ⊢
    refine (abs_sub_le _ _ _).trans ((add_le_add t Pc).trans ?_)
    have : (0 : ℝ) ≤ e.2 * 2 ^ H := by positivity
    nlinarith
  | some y =>
    have hy := hy y rfl
    rw [hv]
    simp only [Option.elim]
    have t := truncDiv_err (e.1 * p.s) (d := 2 ^ S) (by positivity)
    have r := readQ_err y S
    have t' := truncDiv_err (truncDiv (e.1 * p.s) (2 ^ S) * nearDiv (y.num * 2 ^ S) y.den) (d := 2 ^ S) (by positivity)
    push_cast at t t' ⊢
    generalize (truncDiv (e.1 * p.s) (2 ^ S) : ℝ) = w at *
    generalize (nearDiv (y.num * 2 ^ S) y.den : ℝ) = yq at *
    generalize (truncDiv _ _ : ℝ) = o at *
    have Y₁ : (1 : ℝ) ≤ 2 ^ MagY := one_le_pow₀ (by norm_num)
    have D₀ : (0 : ℝ) ≤ e.2 * 2 ^ H := by positivity
    have D₁ : (36 : ℝ) ≤ p.es * 2 ^ KE := by nlinarith
    have w₁ : |w - E * gaSin z * 2 ^ S| ≤ 0.43 * (e.2 * 2 ^ H + p.es * 2 ^ KE) :=
      (abs_sub_le _ _ _).trans ((add_le_add t Ps).trans (by linarith))
    have P₁ : |E * gaSin z| ≤ 2 ^ KE * 2 ^ H / 16 := by
      rw [abs_mul]
      calc _ ≤ (2 : ℝ) ^ KE / 4 * (2 ^ H / 4) := by gcongr
        _ = _ := by ring
    have yq₁ : |yq / 2 ^ S| ≤ 1.01 * 2 ^ MagY := by
      rw [abs_div, abs_of_pos s₀, div_le_iff₀ s₀]
      have h := abs_sub_abs_le_abs_sub yq (y * 2 ^ S)
      rw [abs_mul, abs_of_pos s₀] at h
      have : |(y : ℝ)| * 2 ^ S ≤ 2 ^ MagY * 2 ^ S := by gcongr
      nlinarith
    generalize E * gaSin z = P at *
    set D : ℝ := e.2 * 2 ^ H + p.es * 2 ^ KE with hD
    have D₂ : 36 ≤ D := by linarith
    have m : |w * yq / 2 ^ S - P * y * 2 ^ S| ≤ 0.43 * D * (1.01 * 2 ^ MagY) + 2 ^ KE * 2 ^ H / 16 * (1 / 2) := by
      have : w * yq / 2 ^ S - P * y * 2 ^ S = (w - P * 2 ^ S) * (yq / 2 ^ S) + P * (yq - y * 2 ^ S) := by field_simp; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    refine (abs_sub_le _ _ _).trans ((add_le_add t' m).trans ?_)
    rw [pow_add]
    have : (0 : ℝ) ≤ 2 ^ KE * 2 ^ H := by positivity
    have : D * 1 ≤ D * 2 ^ MagY := by gcongr
    nlinarith

/-! ## The core -/

theorem approxWithin_holds {v : ℤ} {S : ℕ} {e : ℚ} (e₀ : 0 ≤ e) {t : ℝ} (h : |(v : ℝ) - t * 2 ^ S| ≤ e) :
    (approxWithin v S e).Holds t ∧ (approxWithin v S e).error ≤ 2 ^ 60 + 2 := by
  have fl : ∀ x : ℚ, 0 ≤ x → (x : ℝ) ≤ ((⌊x⌋.toNat + 1 : ℕ) : ℝ) := fun x hx => by
    have h₁ := Int.lt_floor_add_one x
    have h₂ : ((⌊x⌋.toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 hx)
    have : x ≤ ((⌊x⌋.toNat + 1 : ℕ) : ℚ) := by push_cast; rw [← h₂] at h₁; push_cast at h₁; exact h₁.le
    exact_mod_cast this
  unfold approxWithin
  dsimp only
  set n := (⌊e⌋.toNat / 2 ^ 60).size with hn
  have lt : ⌊e⌋.toNat / 2 ^ 60 < 2 ^ n := Nat.size_le.1 le_rfl
  split_ifs with h₀
  · unfold Approx.Holds
    dsimp only
    rw [zpow_natCast, abs_sub_comm]
    refine ⟨h.trans (fl e e₀), ?_⟩
    rw [h₀] at lt; omega
  · have p₀ : (0 : ℝ) < 2 ^ n := by positivity
    unfold Approx.Holds
    dsimp only
    constructor
    · have d := nearDiv_err v (d := 2 ^ n) (by positivity)
      push_cast at d
      have q : |(v : ℝ) / 2 ^ n - t * (2 ^ S / 2 ^ n)| ≤ ((e / 2 ^ n : ℚ) : ℝ) := by
        push_cast
        rw [show (v : ℝ) / 2 ^ n - t * (2 ^ S / 2 ^ n) = (v - t * 2 ^ S) / 2 ^ n by ring, abs_div, abs_of_pos p₀]; gcongr
      have f := fl (e / 2 ^ n) (by positivity)
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, abs_sub_comm]
      push_cast at f ⊢
      push_cast at q
      exact (abs_sub_le _ _ _).trans (by linarith)
    · have : ⌊e / 2 ^ n⌋.toNat ≤ 2 ^ 60 := by
        rw [Int.toNat_le, Int.floor_le_iff]
        have l : (⌊e⌋.toNat : ℚ) < 2 ^ 60 * 2 ^ n := by
          have := Nat.lt_mul_of_div_lt lt (by positivity)
          rw [mul_comm] at this; exact_mod_cast this
        have h₁ := Int.lt_floor_add_one e
        have h₂ : ((⌊e⌋.toNat : ℕ) : ℤ) = ⌊e⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.2 e₀)
        have h₃ : ((⌊e⌋ : ℤ) : ℚ) + 1 ≤ 2 ^ 60 * 2 ^ n := by
          have : ⌊e⌋.toNat + 1 ≤ 2 ^ 60 * 2 ^ n := by
            have : ⌊e⌋.toNat < 2 ^ 60 * 2 ^ n := by exact_mod_cast l
            omega
          rw [← h₂]; exact_mod_cast this
        rw [div_lt_iff₀ (by positivity)]
        have p : (0 : ℚ) < 2 ^ n := by positivity
        push_cast
        nlinarith
      omega

/-- **`ga_exp_core` states what it computes**, at every precision and for every range of the inputs: with a bound `e`
of at least nine tenths of the exact one, and so with the `double` that the code has, the part of `e^x` lies in the
interval. The interval's error always fits a word: the core returns, whatever the bound. -/
theorem gaExpCore_holds {MagY MagL KE H W : ℕ} (hW : 16 ≤ W) (hM : 1 ≤ MagL) (h₂ : 2 ≤ H) (hH : H ≤ 2000) (k₂ : 2 ≤ KE)
    (hK : KE ≤ 2000) (hY : 1 ≤ MagY) {a : Option ℚ} {z : ℚ} {y : Option ℚ} {sign : ℤ} (hs : sign = 1 ∨ sign = -1)
    (hL : 0 < (z : ℝ) → √(z : ℝ) ≤ 2 ^ MagL) (hE : (z : ℝ) < 0 → exp √(-(z : ℝ)) ≤ 2 ^ (H - 2))
    (ha : ∀ x ∈ a, |(x : ℝ)| ≤ 65536 ∧ exp x ≤ 2 ^ (KE - 2)) (hy : ∀ x ∈ y, |(x : ℝ)| ≤ 2 ^ MagY) {e : ℚ}
    (he : 0.9 * (gaPart MagY MagL KE H (W + 12 + (KE + H + MagY + 2)) a z y).2 ≤ e) :
    let c := gaExpCore MagY MagL KE H a z y sign e W
    let E := a.elim 1 fun x => exp (x : ℝ)
    c.Holds (sign * y.elim (E * gaCos z) fun y => E * gaSin z * y) ∧ c.error ≤ 2 ^ 60 + 2 := by
  intro c E
  have h := gaPart_err (S := W + 12 + (KE + H + MagY + 2)) hM h₂ hH (by omega) k₂ hK (by omega) hL hE ha hy
  dsimp only at h
  change |_ - (y.elim (E * gaCos z) fun y => E * gaSin z * y) * _| ≤ _ at h
  change (approxWithin _ _ e).Holds _ ∧ (approxWithin _ _ e).error ≤ _
  generalize gaPart MagY MagL KE H (W + 12 + (KE + H + MagY + 2)) a z y = v at *
  generalize (y.elim (E * gaCos z) fun y => E * gaSin z * y) = t at *
  have he' : 0.9 * (v.2 : ℝ) ≤ e := by have : ((0.9 * v.2 : ℚ) : ℝ) ≤ e := Rat.cast_le.2 he
                                       push_cast at this; norm_num at this ⊢; exact this
  have b := h.trans he'
  refine approxWithin_holds (by exact_mod_cast (abs_nonneg _).trans b) ?_
  rcases hs with rfl | rfl
  · push_cast; rw [one_mul, one_mul]; exact b
  · push_cast
    rw [show -1 * (v.1 : ℝ) - -1 * t * 2 ^ (W + 12 + (KE + H + MagY + 2)) = -((v.1 : ℝ) - t * 2 ^ (W + 12 + (KE + H + MagY + 2))) by ring,
      abs_neg]
    exact b

end Libq
