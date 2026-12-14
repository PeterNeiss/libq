module

public import Libq.DDSteps
public import Libq.LogCore
public import Mathlib.Data.Nat.Sqrt

/-!
# The tables of the double-double tier

`consts` (include/q/math/detail/dd.hpp). The C++ computes the tables with its integer series; here an entry is the
plainest exact approximation of its value, cut to a double-double in the same way. `Check.lean` compares every entry of
both, so the proofs below hold for the tables that the library uses.
-/

@[expose] public section

namespace Libq
open Real

/-! ## A fixed-point value as a double-double -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `of_fixed`: the top 53 bits of `y · 2^-S`, and the next 53. -/
def ofFixed (y : ℤ) (S : ℕ) : DD α :=
  let A := y.natAbs
  let n := A.size
  let top := A / 2 ^ (n - 53)
  let next := A % 2 ^ (n - 53) / 2 ^ (n - 106)
  let d := b.fastTwoSum ((top : α) * 2 ^ (((n - 53 : ℕ) : ℤ) - S)) ((next : α) * 2 ^ (((n - 106 : ℕ) : ℤ) - S))
  if y < 0 then ddNeg d else d

end Machine

theorem ofFixed_err (b : Build) (y : ℤ) {S : ℕ} (hS : S ≤ 1000) :
    (b.ofFixed y S).Ok ∧ |(b.ofFixed y S).val - y / 2 ^ S| ≤ 1 / 2 ^ 105 * |(y : ℝ) / 2 ^ S| := by
  set A := y.natAbs with hA
  set n := A.size with hn
  set top := A / 2 ^ (n - 53) with ht
  set next := A % 2 ^ (n - 53) / 2 ^ (n - 106) with hx
  have lt : A < 2 ^ n := Nat.lt_size_self A
  have t₁ : top < 2 ^ 53 := by
    rw [ht, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have x₁ : next < 2 ^ 53 := by
    rw [hx, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have x₂ : next * 2 ^ (n - 106) ≤ top * 2 ^ (n - 53) := by
    rcases le_or_gt n 53 with h | h
    · have : next = 0 := by rw [hx, show n - 53 = 0 by omega, pow_zero, Nat.mod_one, Nat.zero_div]
      rw [this]; simp
    · have h₁ : next * 2 ^ (n - 106) ≤ 2 ^ (n - 53) := (Nat.div_mul_le_self _ _).trans (Nat.mod_lt _ (by positivity)).le
      have h₂ : 1 ≤ top := by
        rw [ht, Nat.one_le_div_iff (by positivity)]
        exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.lt_size.1 (by omega : n - 1 < A.size))
      nlinarith [Nat.zero_le (next * 2 ^ (n - 106))]
  -- what the cut drops
  have total : A = top * 2 ^ (n - 53) + next * 2 ^ (n - 106) + A % 2 ^ (n - 53) % 2 ^ (n - 106) := by
    have h₁ := Nat.div_add_mod A (2 ^ (n - 53))
    have h₂ := Nat.div_add_mod (A % 2 ^ (n - 53)) (2 ^ (n - 106))
    rw [← ht, mul_comm] at h₁
    rw [← hx, mul_comm] at h₂
    omega
  set rest := A % 2 ^ (n - 53) % 2 ^ (n - 106) with hr
  have small : rest * 2 ^ 105 ≤ A := by
    rcases le_or_gt n 106 with h | h
    · rw [hr, show n - 106 = 0 by omega, pow_zero, Nat.mod_one, zero_mul]; exact Nat.zero_le _
    · have h₁ : rest < 2 ^ (n - 106) := Nat.mod_lt _ (by positivity)
      calc rest * 2 ^ 105 ≤ 2 ^ (n - 106) * 2 ^ 105 := by gcongr
        _ = 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ A := Nat.lt_size.1 (by omega : n - 1 < A.size)
  have P : (0 : ℝ) < 2 ^ S := by positivity
  have cut : ∀ m e : ℕ, (m : ℝ) * 2 ^ ((e : ℤ) - S) = ((m * 2 ^ e : ℕ) : ℝ) / 2 ^ S := fun m e => by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]; push_cast; ring
  have dbl : ∀ m e : ℕ, m < 2 ^ 53 → IsDouble ((m : ℝ) * 2 ^ ((e : ℤ) - S)) := fun m e hm =>
    ⟨m, (e : ℤ) - S, by rw [Nat.abs_cast]; exact_mod_cast hm, by omega, by push_cast; rfl⟩
  have l : Leads ((top : ℝ) * 2 ^ (((n - 53 : ℕ) : ℤ) - S)) ((next : ℝ) * 2 ^ (((n - 106 : ℕ) : ℤ) - S)) := by
    refine .inl ?_
    rw [cut, cut, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr
  obtain ⟨d₁, d₂, -⟩ := b.fastTwoSum_spec (dbl top _ t₁) (dbl next _ x₁) l
  set d := b.fastTwoSum ((top : ℝ) * 2 ^ (((n - 53 : ℕ) : ℤ) - S)) ((next : ℝ) * 2 ^ (((n - 106 : ℕ) : ℤ) - S))
  have e : |d.val - A / 2 ^ S| ≤ 1 / 2 ^ 105 * ((A : ℝ) / 2 ^ S) := by
    have h₁ : ((rest * 2 ^ 105 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast small
    have h₂ : d.val - A / 2 ^ S = -((rest : ℝ) / 2 ^ S) := by
      rw [d₂, cut, cut]
      have : (A : ℝ) = ((top * 2 ^ (n - 53) : ℕ) : ℝ) + ((next * 2 ^ (n - 106) : ℕ) : ℝ) + rest := by exact_mod_cast total
      rw [this]; ring
    rw [h₂, abs_neg, abs_of_nonneg (by positivity)]
    push_cast at h₁
    rw [div_le_iff₀ P, mul_assoc, div_mul_cancel₀ _ P.ne']
    linarith
  have cast : ((A : ℕ) : ℝ) = |(y : ℝ)| := by rw [hA, Nat.cast_natAbs]; push_cast; rfl
  unfold Machine.ofFixed
  dsimp only
  rw [abs_div, abs_of_pos P, ← cast]
  split_ifs with hy
  · have hy' : (y : ℝ) < 0 := by exact_mod_cast hy
    rw [abs_of_neg hy'] at cast
    refine ⟨d₁.neg, ?_⟩
    have : (Machine.ddNeg d).val - y / 2 ^ S = -(d.val - A / 2 ^ S) := by
      rw [cast]; unfold DD.val Machine.ddNeg; ring
    change |(Machine.ddNeg d).val - y / 2 ^ S| ≤ _
    rw [this, abs_neg]; exact e
  · have hy' : (0 : ℝ) ≤ y := by exact_mod_cast not_lt.1 hy
    rw [abs_of_nonneg hy'] at cast
    refine ⟨d₁, ?_⟩
    rw [← cast]; exact e

/-- A fixed-point approximation of `v` within `δ`. -/
theorem near_fixed (b : Build) {y : ℤ} {S : ℕ} (hS : S ≤ 1000) {v δ V E : ℝ} (h : |y / 2 ^ S - v| ≤ δ) (hv : |v| ≤ V)
    (hE : δ + 1 / 2 ^ 105 * (V + δ) ≤ E) : (b.ofFixed y S).Near v E := by
  obtain ⟨h₁, h₂⟩ := ofFixed_err b y hS
  refine ⟨h₁, ?_⟩
  have h₃ := abs_sub_abs_le_abs_sub ((y : ℝ) / 2 ^ S) v
  calc |(b.ofFixed y S).val - v| = |((b.ofFixed y S).val - y / 2 ^ S) + (y / 2 ^ S - v)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      generalize |(y : ℝ) / 2 ^ S| = A at *
      norm_num at *; linarith

/-! ## 2^(j/64) and 2^(j/4096) -/

/-- `k` square roots, each cut to an integer, are the root of degree `2^k`, cut. -/
theorem iterate_sqrt (N k : ℕ) : (Nat.sqrt^[k] N) ^ 2 ^ k ≤ N ∧ N < (Nat.sqrt^[k] N + 1) ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm, pow_mul, pow_mul]
    set t := Nat.sqrt^[k] N
    constructor
    · exact (Nat.pow_le_pow_left (Nat.sqrt_le' t) _).trans ih.1
    · exact ih.2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_iff.2 (Nat.lt_succ_sqrt' t)) _)

/-- 2^(j/2^k) at scale 2^136. -/
def rootTwo (k j : ℕ) : ℤ := (Nat.sqrt^[k] (2 ^ (j + 2 ^ k * 136)) : ℕ)

theorem rootTwo_err (k j : ℕ) : |(rootTwo k j : ℝ) / 2 ^ 136 - exp (j / 2 ^ k * log 2)| ≤ 1 / 2 ^ 136 := by
  have h := iterate_sqrt (2 ^ (j + 2 ^ k * 136)) k
  unfold rootTwo
  set t := Nat.sqrt^[k] (2 ^ (j + 2 ^ k * 136))
  set r := exp ((j : ℝ) / 2 ^ k * log 2)
  have r₀ : 0 < r := exp_pos _
  have K : (2 ^ k : ℕ) ≠ 0 := by positivity
  have e : (r * 2 ^ 136) ^ 2 ^ k = ((2 ^ (j + 2 ^ k * 136) : ℕ) : ℝ) := by
    have : r ^ 2 ^ k = 2 ^ j := by
      rw [← exp_nat_mul]
      have : ((2 ^ k : ℕ) : ℝ) * ((j : ℝ) / 2 ^ k * log 2) = j * log 2 := by push_cast; field_simp
      rw [this, mul_comm, ← rpow_def_of_pos (by norm_num), rpow_natCast]
    rw [mul_pow, this, ← pow_mul, pow_add]; push_cast; ring
  have h₁ : ((t : ℕ) : ℝ) ≤ r * 2 ^ 136 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) K, e]; exact_mod_cast h.1
  have h₂ : r * 2 ^ 136 < (t : ℝ) + 1 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) K, e]; exact_mod_cast h.2
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  push_cast
  rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_le]
  constructor <;> linarith

/-! ## The constants -/

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

def ddLn2 : DD α := b.ofFixed (ln2Q 136) 136
/-- `inv_fact`, `inv_int`: 1/n. -/
def ddInv (n : ℕ) : DD α := b.ofFixed ((2 ^ 272 / n : ℕ) : ℤ) 272
/-- `Exp2By64` and `Exp2By4096`. -/
def expTable (j : ℕ) : DD α := b.ofFixed (rootTwo 6 j) 136
def expTable' (j : ℕ) : DD α := b.ofFixed (rootTwo 12 j) 136

/-- sin(jπ/128) for `j ≤ 64`, from its Taylor sum. -/
def sinEntry (j : ℕ) : DD α :=
  if j = 64 then ⟨1, 0⟩ else b.ofFixed ⌊sinSum 24 ((piQ 150 * j : ℚ) / (2 ^ 150 * 128)) * 2 ^ 140⌋ 140

/-- `Sin`, and its period. -/
def sinTable (n : ℤ) : DD α :=
  let j := (n % 256).toNat
  if j ≤ 64 then b.sinEntry j else if j ≤ 128 then b.sinEntry (128 - j)
  else if j ≤ 192 then ddNeg (b.sinEntry (j - 128)) else ddNeg (b.sinEntry (256 - j))

/-- `Log`: ln(j/128). -/
def logTable (j : ℕ) : DD α :=
  if j = 128 then ⟨0, 0⟩ else let a := logCore 8 (j / 128) 140; b.ofFixed a.value a.scale.toNat
end Machine

theorem ddLn2_near (b : Build) : (b.ddLn2).Near (log 2) (0.71 / 2 ^ 105) := by
  have h := ln2Q_err (W := 136) (by norm_num)
  have P : (0 : ℝ) < 2 ^ 136 := by positivity
  refine near_fixed b (by norm_num) (δ := 1 / 2 ^ 136) (V := 0.6932) ?_ ?_ (by norm_num)
  · rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, mul_comm]; exact h
  · rw [abs_of_pos (log_pos (by norm_num))]; linarith [log_two_lt_d9]

theorem ddInv_near (b : Build) {n : ℕ} (hn : 0 < n) : (b.ddInv n).Near (1 / n) (1 / n / 2 ^ 105 + 1 / 2 ^ 200) := by
  have n₀ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n₁ : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact n₀
  have P : (0 : ℝ) < 2 ^ 272 := by positivity
  refine near_fixed b (by norm_num) (δ := 1 / 2 ^ 272) (V := 1 / n) ?_ (by rw [abs_of_pos (by positivity)]) ?_
  · have h₁ := Nat.div_mul_le_self (2 ^ 272) n
    have h₂ := Nat.lt_div_mul_add (a := 2 ^ 272) hn
    have h₁' : ((2 ^ 272 / n : ℕ) : ℝ) * n ≤ 2 ^ 272 := by exact_mod_cast h₁
    have h₂' : (2 ^ 272 : ℝ) < ((2 ^ 272 / n : ℕ) : ℝ) * n + n := by exact_mod_cast h₂
    rw [Int.cast_natCast]
    generalize ((2 ^ 272 / n : ℕ) : ℝ) = q at *
    generalize (2 : ℝ) ^ 272 = p at *
    have e : q / p - 1 / n = -((p - q * n) / n) / p := by field_simp; ring
    rw [e, abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_neg, abs_of_nonneg (by
      apply div_nonneg <;> linarith), div_le_one (by linarith)]
    linarith
  · have : 1 / (2 : ℝ) ^ 105 * (1 / 2 ^ 272) ≤ 1 / 2 ^ 272 := by
      rw [one_div_mul_one_div]; gcongr; norm_num
    have e : 1 / (n : ℝ) / 2 ^ 105 = 1 / 2 ^ 105 * (1 / n) := by ring
    have w : 1 / (2 : ℝ) ^ 272 + 1 / 2 ^ 272 ≤ 1 / 2 ^ 200 := by
      rw [← add_div, show 272 = 200 + 72 by norm_num, pow_add, mul_comm, ← div_div]; gcongr; norm_num
    refine le_trans ?_ (add_le_add_right w _)
    rw [e, mul_add]
    generalize 1 / (2 : ℝ) ^ 105 * (1 / 2 ^ 272) = a at *
    generalize 1 / (2 : ℝ) ^ 272 = c at *
    linarith

/-- An entry of the two tables of powers of 2. -/
theorem root_near (b : Build) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    (b.ofFixed (rootTwo k j) 136).Near (exp (j / 2 ^ k * log 2)) (2.01 / 2 ^ 105) ∧ 1 ≤ exp (j / 2 ^ k * log 2)
      ∧ exp (j / 2 ^ k * log 2) ≤ 2 := by
  have l := log_pos (by norm_num : (1 : ℝ) < 2)
  have j₁ : (j : ℝ) / 2 ^ k ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hj
  have up : exp (j / 2 ^ k * log 2) ≤ 2 := by
    calc _ ≤ exp (1 * log 2) := by gcongr
      _ = 2 := by rw [one_mul, exp_log (by norm_num)]
  refine ⟨near_fixed b (by norm_num) (rootTwo_err k j) (V := 2) ?_ (by norm_num), ?_, up⟩
  · rwa [abs_of_pos (exp_pos _)]
  · exact one_le_exp (by positivity)


/-! ## The sines -/

theorem sinSum_cast (n : ℕ) (x : ℚ) : ((sinSum n x : ℚ) : ℝ) = sinSum n (x : ℝ) := by
  unfold sinSum; push_cast; rfl

/-- The angle jπ/128 as the table takes it. -/
theorem angle_near (j : ℕ) (hj : j ≤ 64) : |((((piQ 150 * j : ℚ) / (2 ^ 150 * 128) : ℚ)) : ℝ) - j * (π / 128)| ≤ 1 / 2 ^ 150 := by
  have h := piQ_err 150
  have P : (0 : ℝ) < 2 ^ 150 := by positivity
  have j₁ : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have e : ((((piQ 150 * j : ℚ) / (2 ^ 150 * 128) : ℚ)) : ℝ) - j * (π / 128) = (j / 128) * ((piQ 150 - π * 2 ^ 150) / 2 ^ 150) := by
    push_cast; field_simp
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j / 128), abs_div, abs_of_pos P]
  calc _ ≤ 1 * (1 / (2 : ℝ) ^ 150) := by gcongr; linarith
    _ = _ := one_mul _

theorem sinEntry_near (b : Build) {j : ℕ} (hj : j ≤ 64) :
    (b.sinEntry j).Near (sin (j * (π / 128))) (1.0001 / 2 ^ 105) := by
  unfold Machine.sinEntry
  split_ifs with h
  · have e : ((j : ℕ) : ℝ) * (π / 128) = π / 2 := by rw [h]; push_cast; ring
    rw [e, sin_pi_div_two]
    exact (DD.Near.of_double (by simpa using isDouble_int (n := 1) (by norm_num))).le (by norm_num)
  have P : (0 : ℝ) < 2 ^ 140 := by positivity
  set x : ℚ := (piQ 150 * j : ℚ) / (2 ^ 150 * 128) with hx
  have a := angle_near j hj
  rw [← hx] at a
  have j₁ : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have x₁ : |(x : ℝ)| ≤ 1.6 := by
    have t : |(j : ℝ) * (π / 128)| ≤ 1.571 := by
      rw [abs_of_nonneg (by have := pi_pos; positivity)]
      have := pi_lt_d4; nlinarith
    have := abs_sub_abs_le_abs_sub (x : ℝ) (j * (π / 128))
    have : (1 : ℝ) / 2 ^ 150 ≤ 0.001 := by norm_num
    linarith
  have s₁ := sin_sub_sinSum 23 (x : ℝ)
  have s₂ : |(x : ℝ)| ^ (2 * 23 + 3) / ((2 * 23 + 3).factorial : ℝ) ≤ 1 / 2 ^ 150 := by
    calc _ ≤ (1.6 : ℝ) ^ (2 * 23 + 3) / ((2 * 23 + 3).factorial : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have s₃ : |sin (x : ℝ) - sin (j * (π / 128))| ≤ 1 / 2 ^ 150 := (abs_sin_sub_sin_le _ _).trans a
  have f₁ := Int.floor_le (sinSum 24 x * 2 ^ 140)
  have f₂ := Int.lt_floor_add_one (sinSum 24 x * 2 ^ 140)
  have f₁' : ((⌊sinSum 24 x * 2 ^ 140⌋ : ℤ) : ℝ) ≤ sinSum 24 (x : ℝ) * 2 ^ 140 := by
    rw [← sinSum_cast]; exact_mod_cast f₁
  have f₂' : sinSum 24 (x : ℝ) * 2 ^ 140 < ((⌊sinSum 24 x * 2 ^ 140⌋ : ℤ) : ℝ) + 1 := by
    rw [← sinSum_cast]; exact_mod_cast f₂
  refine near_fixed b (by norm_num) (δ := 1.1 / 2 ^ 140) (V := 1) ?_ (abs_sin_le_one _) (by norm_num)
  have cut : |((⌊sinSum 24 x * 2 ^ 140⌋ : ℤ) : ℝ) / 2 ^ 140 - sinSum 24 (x : ℝ)| ≤ 1 / 2 ^ 140 := by
    rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_le]
    constructor <;> linarith
  rw [abs_sub_comm] at s₁
  calc _ = |(((⌊sinSum 24 x * 2 ^ 140⌋ : ℤ) : ℝ) / 2 ^ 140 - sinSum 24 (x : ℝ)) + (sinSum 24 (x : ℝ) - sin x)
        + (sin (x : ℝ) - sin (j * (π / 128)))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 1 / 2 ^ 140 + 1 / 2 ^ 150 + 1 / 2 ^ 150 := by linarith
    _ ≤ _ := by norm_num

/-- The first entry, 0, is exact, and every other at least sin(π/128). -/
theorem sinEntry_zero (b : Build) : b.sinEntry 0 = ⟨0, 0⟩ := by
  have e : sinSum 24 ((piQ 150 * (0 : ℕ) : ℚ) / (2 ^ 150 * 128)) = 0 := by
    rw [Nat.cast_zero, mul_zero, zero_div, sinSum]
    exact Finset.sum_eq_zero fun k _ => by simp
  unfold Machine.sinEntry
  rw [ite_eq_right (by norm_num), e, zero_mul, Int.floor_zero]
  simp [Machine.ofFixed, Machine.fastTwoSum, b.rnd_zero]

theorem sin_step_ge {j : ℕ} (h₀ : 1 ≤ j) (hj : j ≤ 64) : 0.0245 ≤ sin (j * (π / 128)) := by
  have p := pi_pos
  have p₁ := pi_gt_d4
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have m : sin (π / 128) ≤ sin (j * (π / 128)) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
  have s := sin_gt_sub_cube (x := π / 128) (by positivity)
  have q : π / 128 ≤ 0.02455 := by linarith [pi_lt_d4]
  have c : (π / 128) ^ 3 ≤ 0.02455 ^ 3 := by gcongr
  norm_num at *; linarith

theorem sinTable_near (b : Build) (n : ℤ) : (b.sinTable n).Near (sin (n * (π / 128))) (1.0001 / 2 ^ 105)
    ∧ ((b.sinTable n = ⟨0, 0⟩ ∧ sin (n * (π / 128)) = 0) ∨ 0.0245 ≤ |sin (n * (π / 128))|) := by
  have neg0 : Machine.ddNeg (⟨0, 0⟩ : DD ℝ) = ⟨0, 0⟩ := by simp [Machine.ddNeg]
  -- whole turns
  obtain ⟨j, hj, hj', e⟩ : ∃ j : ℕ, j = (n % 256).toNat ∧ j < 256 ∧ sin (n * (π / 128)) = sin (j * (π / 128)) := by
    have h₁ := Int.emod_nonneg n (by norm_num : (256 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 256)
    refine ⟨(n % 256).toNat, rfl, by omega, ?_⟩
    have c : (((n % 256).toNat : ℕ) : ℝ) = ((n % 256 : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h₁
    have d : (n : ℝ) = ((n % 256 : ℤ) : ℝ) + ((n / 256 : ℤ) : ℝ) * 256 := by exact_mod_cast (Int.emod_add_ediv_mul n 256).symm
    rw [c, d, ← sin_add_int_mul_two_pi (((n % 256 : ℤ) : ℝ) * (π / 128)) (n / 256)]
    congr 1; ring
  have near := fun {k : ℕ} (h : k ≤ 64) => sinEntry_near b h
  have far := fun {k : ℕ} (h : k ≤ 64) (h₀ : k ≠ 0) => le_trans (sin_step_ge (by omega) h) (le_abs_self _)
  rw [e]
  unfold Machine.sinTable
  dsimp only
  rw [← hj]
  split_ifs with h₁ h₂ h₃
  · refine ⟨near h₁, ?_⟩
    by_cases h₀ : j = 0
    · left; rw [h₀, sinEntry_zero]; simp
    · exact .inr (far h₁ h₀)
  · have r : sin (j * (π / 128)) = sin (((128 - j : ℕ) : ℝ) * (π / 128)) := by
      rw [Nat.cast_sub h₂, ← sin_pi_sub]; congr 1; push_cast; ring
    rw [r]
    refine ⟨near (by omega), ?_⟩
    by_cases h₀ : 128 - j = 0
    · left; rw [h₀, sinEntry_zero]; simp
    · exact .inr (far (by omega) h₀)
  · have r : sin (j * (π / 128)) = -sin (((j - 128 : ℕ) : ℝ) * (π / 128)) := by
      rw [Nat.cast_sub (by omega), ← sin_add_pi]; congr 1; push_cast; ring
    rw [r, abs_neg]
    exact ⟨(near (by omega)).neg, .inr (far (by omega) (by omega))⟩
  · have r : sin (j * (π / 128)) = -sin (((256 - j : ℕ) : ℝ) * (π / 128)) := by
      rw [Nat.cast_sub (by omega), ← sin_neg, ← sin_sub_two_pi (j * (π / 128))]; congr 1; push_cast; ring
    rw [r, abs_neg]
    exact ⟨(near (by omega)).neg, .inr (far (by omega) (by omega))⟩

/-! ## The logarithms -/

theorem log_three_halves : log 1.5 ≤ 0.4055 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (sum_le_exp_of_nonneg (x := 0.4055) (by norm_num) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem logTable_near (b : Build) {j : ℕ} (h₁ : 96 ≤ j) (h₂ : j ≤ 192) :
    (b.logTable j).Near (log (j / 128)) (0.41 / 2 ^ 105) ∧ |log ((j : ℝ) / 128)| ≤ 0.4055
      ∧ ((b.logTable j = ⟨0, 0⟩ ∧ j = 128) ∨ 0.0077 ≤ |log ((j : ℝ) / 128)|) := by
  have j₁ : (96 : ℝ) ≤ j := by exact_mod_cast h₁
  have j₂ : (j : ℝ) ≤ 192 := by exact_mod_cast h₂
  have J₀ : (0 : ℝ) < j / 128 := by positivity
  have size : |log ((j : ℝ) / 128)| ≤ 0.4055 := by
    have up : log ((j : ℝ) / 128) ≤ log 1.5 := log_le_log J₀ (by linarith)
    have lo : log (1.5)⁻¹ ≤ log ((j : ℝ) / 128) := log_le_log (by norm_num) (by norm_num; linarith)
    rw [log_inv] at lo
    have := log_three_halves
    rw [abs_le]; constructor <;> linarith
  unfold Machine.logTable
  split_ifs with h
  · rw [h]
    refine ⟨?_, by norm_num, by simp⟩
    have : log (((128 : ℕ) : ℝ) / 128) = 0 := by norm_num
    rw [this]
    exact (DD.Near.of_double isDouble_zero).le (by norm_num)
  refine ⟨?_, size, .inr ?_⟩
  · have hold := logCore_holds (bits := 8) (W := 140) (by norm_num) (by decide) (x := (j : ℚ) / 128) (by positivity)
    have sc : (logCore 8 ((j : ℚ) / 128) 140).scale = (152 : ℕ) := rfl
    have er : (logCore 8 ((j : ℚ) / 128) 140).error ≤ 18 := by
      have q₁ : (96 : ℚ) ≤ j := by exact_mod_cast h₁
      have q₂ : (j : ℚ) ≤ 192 := by exact_mod_cast h₂
      have e₁ : -1 ≤ Int.log 2 ((j : ℚ) / 128) :=
        (Int.zpow_le_iff_le_log (b := 2) (by norm_num) (by positivity)).1 (by norm_num; linarith)
      have e₂ : Int.log 2 ((j : ℚ) / 128) < 1 :=
        (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) (by positivity)).1 (by norm_num; linarith)
      unfold logCore logExact
      dsimp only
      split_ifs <;> omega
    unfold Approx.Holds at hold
    rw [sc] at hold
    dsimp only
    rw [sc, Int.toNat_natCast]
    have P : (0 : ℝ) < 2 ^ 152 := by positivity
    refine near_fixed b (by norm_num) (δ := 18 / 2 ^ 152) (V := 0.4055) ?_ size (by norm_num)
    rw [div_sub' P.ne', abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_sub_comm]
    have er' : ((logCore 8 ((j : ℚ) / 128) 140).error : ℝ) ≤ 18 := by exact_mod_cast er
    rw [zpow_natCast, mul_comm] at hold
    push_cast at hold
    exact hold.trans er'
  · rcases lt_or_gt_of_ne h with h | h
    · have j₃ : (j : ℝ) ≤ 127 := by exact_mod_cast (by omega : j ≤ 127)
      have := log_le_sub_one_of_pos J₀
      refine le_trans ?_ (neg_le_abs _)
      linarith
    · have j₃ : (129 : ℝ) ≤ j := by exact_mod_cast (by omega : 129 ≤ j)
      have := one_sub_inv_le_log_of_pos J₀
      have i : ((j : ℝ) / 128)⁻¹ ≤ 128 / 129 := by
        rw [inv_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      refine le_trans ?_ (le_abs_self _)
      linarith

end Libq
