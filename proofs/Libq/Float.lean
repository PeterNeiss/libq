module

public import Libq.Tri
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Doubles, and what a build may do with them

A double is a real `m · 2^e` with `|m| < 2^53` and `e ≥ -1074`: binary64 with its gradual underflow, but without its
largest exponent. Overflow, infinities and NaN are outside the model.

The C++ code is written once, on a `Machine`: its rounding, its `nearbyint`, and which products the compiler fuses into
the sum that follows them (`-ffp-contract=fast`). On the rationals it runs, and `Check.lean` compares it with the C++.
A `Build` is a machine on the reals that rounds to a nearest double. Every theorem holds for all of them.
-/

@[expose] public section

namespace Libq

theorem abs_mul_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A power of two past the one that covers `c`. -/
theorem le_two_pow {c : ℝ} (k : ℕ) {n : ℕ} (h : k ≤ n) (hc : c ≤ 2 ^ k := by norm_num) : c ≤ 2 ^ n :=
  hc.trans (pow_le_pow_right₀ (by norm_num) h)

def IsDouble (x : ℝ) : Prop := ∃ m e : ℤ, |m| < 2 ^ 53 ∧ -1074 ≤ e ∧ x = m * 2 ^ e

theorem isDouble_zero : IsDouble 0 := ⟨0, 0, by norm_num, by norm_num, by simp⟩

theorem IsDouble.neg {x : ℝ} (h : IsDouble x) : IsDouble (-x) := by
  obtain ⟨m, e, hm, he, rfl⟩ := h
  exact ⟨-m, e, by rwa [abs_neg], he, by push_cast; ring⟩

theorem IsDouble.abs {x : ℝ} (h : IsDouble x) : IsDouble |x| := by
  rcases abs_choice x with e | e <;> rw [e]
  · exact h
  · exact h.neg

/-- `m · 2^e` with `|m| ≤ 2^53`: 2^53 itself moves to the next exponent. -/
theorem isDouble_of_le {m e : ℤ} (hm : |m| ≤ 2 ^ 53) (he : -1074 ≤ e) : IsDouble (m * 2 ^ e) := by
  rcases hm.lt_or_eq with h | h
  · exact ⟨m, e, h, he, rfl⟩
  · have e₁ : (2 : ℝ) ^ (e + 1) = 2 ^ e * 2 := by rw [zpow_add₀ (by norm_num)]; norm_num
    rcases abs_eq (by norm_num) |>.1 h with h | h
    · exact ⟨2 ^ 52, e + 1, by norm_num, by omega, by rw [h, e₁]; push_cast; ring⟩
    · exact ⟨-2 ^ 52, e + 1, by norm_num, by omega, by rw [h, e₁]; push_cast; ring⟩

theorem isDouble_int {n : ℤ} (h : |n| ≤ 2 ^ 53) : IsDouble n := by
  simpa using isDouble_of_le (e := 0) h (by norm_num)

theorem isDouble_zpow {e : ℤ} (he : -1074 ≤ e) : IsDouble (2 ^ e) := by
  simpa using isDouble_of_le (m := 1) (by norm_num) he

/-- A double of at least 2^53 is an integer. -/
theorem IsDouble.int_of_le {x : ℝ} (h : IsDouble x) (hx : 2 ^ 53 ≤ |x|) : ∃ n : ℤ, x = n := by
  obtain ⟨m, e, hm, -, rfl⟩ := h
  have he : 0 ≤ e := by
    by_contra hc
    have h₁ : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h₂ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)] at hx
    nlinarith [abs_nonneg (m : ℝ), (by positivity : (0 : ℝ) < 2 ^ e)]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
  exact ⟨m * 2 ^ k, by push_cast; simp⟩

/-- A double times a power of two, where no bit falls below the least exponent. -/
theorem IsDouble.mul_zpow {x : ℝ} (h : IsDouble x) {k : ℤ} (hk : 0 ≤ k) : IsDouble (x * 2 ^ k) := by
  obtain ⟨m, e, hm, he, rfl⟩ := h
  exact ⟨m, e + k, hm, by omega, by rw [zpow_add₀ (by norm_num)]; ring⟩

/-- The distance of a double to an integer within ½ of it is a double. -/
theorem IsDouble.sub_int {x : ℝ} (h : IsDouble x) {n : ℤ} (hn : |x - n| ≤ 1 / 2) : IsDouble (x - n) := by
  obtain ⟨m, e, hm, he, rfl⟩ := h
  rcases le_total 0 e with h₀ | h₀
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
    have e₁ : (m : ℝ) * 2 ^ (k : ℤ) - n = ((m * 2 ^ k - n : ℤ) : ℝ) := by push_cast; simp
    rw [e₁] at hn ⊢
    have : |m * 2 ^ k - n| ≤ 0 := by
      have : ((|m * 2 ^ k - n| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith
      have : |m * 2 ^ k - n| < 1 := by exact_mod_cast this
      omega
    rw [abs_nonpos_iff.1 this]; simpa using isDouble_zero
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h₀)
    obtain rfl : e = -k := by omega
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    have e₁ : (m : ℝ) * 2 ^ (-k : ℤ) - n = ((m - n * 2 ^ k : ℤ) : ℝ) * 2 ^ (-k : ℤ) := by
      push_cast; rw [zpow_neg, zpow_natCast]; field_simp
    rcases le_or_gt k 54 with h₁ | h₁
    · rw [e₁] at hn ⊢
      apply isDouble_of_le _ he
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k : ℤ)), zpow_neg, zpow_natCast,
        ← div_eq_mul_inv, div_le_iff₀ hp] at hn
      have h₂ : (2 : ℝ) ^ k ≤ 2 ^ 54 := pow_le_pow_right₀ (by norm_num) h₁
      have h₃ : ((|m - n * 2 ^ k| : ℤ) : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := by rw [Int.cast_abs]; push_cast at hn ⊢; linarith
      exact_mod_cast h₃
    · -- x is below ¼, so n is 0
      have h₂ : |(m : ℝ) * 2 ^ (-k : ℤ)| < 1 / 2 := by
        have h₃ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
        have h₄ : (2 : ℝ) ^ 55 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h₁
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-k : ℤ)), zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          div_lt_iff₀ hp]
        linarith
      have h₅ : n = 0 := by
        have h₆ : |(n : ℝ)| < 1 := by
          calc |(n : ℝ)| = |(m : ℝ) * 2 ^ (-k : ℤ) - (m * 2 ^ (-k : ℤ) - n)| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
            _ < 1 := by linarith
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₆)
      rw [h₅, Int.cast_zero, sub_zero]; exact ⟨m, -k, hm, he, rfl⟩

/-- What the code's arithmetic needs: the rounding of every operation, `nearbyint`, whether the product at a numbered place
in the code is fused into the sum after it, and `std::sqrt`. -/
structure Machine (α : Type) where
  rnd : α → α
  nint : α → ℤ
  fuse : ℕ → Bool
  root : α → α

/-- The product `x·y` at place `n`, as the sum after it reads it. -/
def Machine.prod {α : Type} [Mul α] (b : Machine α) (n : ℕ) (x y : α) : α := if b.fuse n then x * y else b.rnd (x * y)

/-- What may differ between two builds. -/
structure Build extends Machine ℝ where
  /-- Every operation rounds to a nearest double, whichever one on a tie. -/
  rnd_double : ∀ x, IsDouble (rnd x)
  rnd_nearest : ∀ x y, IsDouble y → |rnd x - x| ≤ |y - x|
  rnd_neg : ∀ x, rnd (-x) = -rnd x
  /-- `nearbyint` gives an integer within ½, whichever one on a tie. -/
  nint_near : ∀ x, |x - nint x| ≤ 1 / 2
  /-- The square root is the true one, rounded once. -/
  root_eq : ∀ x, root x = rnd (Real.sqrt x)
  /-- Whether the floating-point tiers run: not under `LIBQ_MATH_NO_FP`, nor in constant evaluation. -/
  tiers : Bool

namespace Build
variable (b : Build)

theorem rnd_eq {x : ℝ} (h : IsDouble x) : b.rnd x = x := by
  have := b.rnd_nearest x x h
  rw [sub_self, abs_zero] at this
  linarith [abs_nonpos_iff.1 this]

theorem rnd_mono {x y : ℝ} (h : x ≤ y) : b.rnd x ≤ b.rnd y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_contra hc
  push Not at hc
  have h₁ := b.rnd_nearest x _ (b.rnd_double y)
  have h₂ := b.rnd_nearest y _ (b.rnd_double x)
  rcases abs_cases (b.rnd x - x) with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;> rcases abs_cases (b.rnd y - x) with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;>
    rcases abs_cases (b.rnd y - y) with ⟨e₃, _⟩ | ⟨e₃, _⟩ <;>
    rcases abs_cases (b.rnd x - y) with ⟨e₄, _⟩ | ⟨e₄, _⟩ <;> linarith

/-- A comparison with a double decides the same for the exact value, or calls it equal. -/
theorem le_of_lt_rnd {x y : ℝ} (hx : IsDouble x) (h : x < b.rnd y) : x ≤ y := by
  by_contra hc
  push Not at hc
  have := b.rnd_mono hc.le
  rw [b.rnd_eq hx] at this
  linarith

theorem le_of_rnd_lt_rnd {x y : ℝ} (h : b.rnd x < b.rnd y) : x ≤ y := by
  by_contra hc
  push Not at hc
  linarith [b.rnd_mono hc.le]

theorem abs_le_of_rnd {x y : ℝ} (h : |b.rnd x| < b.rnd y) : |x| ≤ y := by
  refine abs_le.2 ⟨?_, b.le_of_rnd_lt_rnd (lt_of_le_of_lt (le_abs_self _) h)⟩
  have : b.rnd (-x) < b.rnd y := by rw [b.rnd_neg]; exact lt_of_le_of_lt (neg_le_abs _) h
  linarith [b.le_of_rnd_lt_rnd this]

theorem rnd_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ b.rnd x := by
  simpa [b.rnd_eq isDouble_zero] using b.rnd_mono h

/-- Each nonzero real lies in a binade, or below the normal range: a spacing `2^k` whose multiples up to
`2^53·2^k` are doubles, within `2^k/2 ≤ U·|x|` or `2^k/2 = η`. -/
theorem spacing (x : ℝ) (hx : x ≠ 0) :
    ∃ k : ℤ, -1074 ≤ k ∧ |x| < 2 ^ 53 * 2 ^ k ∧ (2 ^ 52 * 2 ^ k ≤ |x| ∨ k = -1074) := by
  obtain ⟨n, h₁, h₂⟩ := exists_mem_Ico_zpow (abs_pos.2 hx) (by norm_num : (1 : ℝ) < 2)
  have e₁ : (2 : ℝ) ^ n = 2 ^ 52 * 2 ^ (n - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e₂ : (2 : ℝ) ^ (n + 1) = 2 ^ 53 * 2 ^ (n - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rcases le_total (-1074) (n - 52) with h | h
  · exact ⟨n - 52, h, by rwa [← e₂], .inl (by rwa [← e₁])⟩
  · refine ⟨-1074, le_rfl, ?_, .inr rfl⟩
    have : (2 : ℝ) ^ (n - 52) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h
    calc |x| < 2 ^ 53 * 2 ^ (n - 52) := by rwa [← e₂]
      _ ≤ _ := by gcongr

/-- The nearest multiple of the spacing is a double within half of it. -/
theorem round_spacing {x : ℝ} {k : ℤ} (hk : -1074 ≤ k) (hx : |x| < 2 ^ 53 * 2 ^ k) :
    IsDouble (_root_.round (x / 2 ^ k) * 2 ^ k) ∧ |(_root_.round (x / 2 ^ k) : ℝ) * 2 ^ k - x| ≤ 2 ^ k / 2 := by
  have h₂ : (0 : ℝ) < 2 ^ k := by positivity
  have h₃ := abs_sub_round (x / 2 ^ k)
  have h₄ : |x / 2 ^ k| < 2 ^ 53 := by rwa [abs_div, abs_of_pos h₂, div_lt_iff₀ h₂]
  constructor
  · apply isDouble_of_le _ hk
    have : |(_root_.round (x / 2 ^ k) : ℝ)| < 2 ^ 53 + 1 := by
      calc |(_root_.round (x / 2 ^ k) : ℝ)| = |x / 2 ^ k - (x / 2 ^ k - _root_.round (x / 2 ^ k))| := by congr 1; ring
        _ ≤ |x / 2 ^ k| + |x / 2 ^ k - _root_.round (x / 2 ^ k)| := abs_sub _ _
        _ < _ := by linarith
    have : |_root_.round (x / 2 ^ k)| < 2 ^ 53 + 1 := by exact_mod_cast this
    omega
  · have : (_root_.round (x / 2 ^ k) : ℝ) * 2 ^ k - x = -((x / 2 ^ k - _root_.round (x / 2 ^ k)) * 2 ^ k) := by
      field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos h₂]
    nlinarith

/-- **The rounding error**: within `U` of the value relatively, or `η` absolutely where that is more. -/
theorem rnd_err (x : ℝ) : |b.rnd x - x| ≤ U * |x| + η := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [b.rnd_eq isDouble_zero]; simp [η_pos.le]
  obtain ⟨k, hk, h₁, h₂⟩ := spacing x hx
  obtain ⟨d, h₃⟩ := round_spacing hk h₁
  refine ((b.rnd_nearest x _ d).trans h₃).trans ?_
  rcases h₂ with h₂ | rfl
  · have := η_pos
    rw [U_val]; linarith
  · have : (2 : ℝ) ^ (-1074 : ℤ) / 2 = η := by
      rw [η, show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have := mul_nonneg U_pos.le (abs_nonneg x)
    linarith

/-- Above the least normal double the error is relative. -/
theorem rnd_err_normal {x : ℝ} (hx : 2 ^ (-1022 : ℤ) ≤ |x|) : |b.rnd x - x| ≤ U * |x| := by
  have hx₀ : x ≠ 0 := fun h => by
    rw [h, abs_zero] at hx
    exact absurd hx (not_le.2 (by positivity))
  obtain ⟨k, hk, h₁, h₂⟩ := spacing x hx₀
  obtain ⟨d, h₃⟩ := round_spacing hk h₁
  refine ((b.rnd_nearest x _ d).trans h₃).trans ?_
  have : 2 ^ 52 * 2 ^ k ≤ |x| := by
    rcases h₂ with h₂ | rfl
    · exact h₂
    · refine le_trans (le_of_eq ?_) hx
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  rw [U_val]; linarith

/-- Rounding keeps what lies past a power of two there. -/
theorem zpow_le_rnd {e : ℤ} {x : ℝ} (h : 2 ^ e ≤ x) (he : -1074 ≤ e := by norm_num) : 2 ^ e ≤ b.rnd x :=
  (b.rnd_eq (isDouble_zpow he)).symm.trans_le (b.rnd_mono h)

theorem prod_nonneg (n : ℕ) {x y : ℝ} (h : 0 ≤ x * y) : 0 ≤ b.prod n x y := by
  unfold Machine.prod; split_ifs
  · exact h
  · exact b.rnd_nonneg h

/-- The same for a product that may be fused. -/
theorem prod_err (n : ℕ) (x y : ℝ) : |b.prod n x y - x * y| ≤ U * |x * y| + η := by
  unfold Machine.prod
  split_ifs
  · have := mul_nonneg U_pos.le (abs_nonneg (x * y))
    have := η_pos
    rw [sub_self, abs_zero]; linarith
  · exact b.rnd_err _

/-- Scaling a double by a power of two loses at most `η` (below the normal range). -/
theorem rnd_mul_zpow {x : ℝ} (hx : IsDouble x) (k : ℤ) : |b.rnd (x * 2 ^ k) - x * 2 ^ k| ≤ η := by
  obtain ⟨m, e, hm, he, rfl⟩ := hx
  have hs : (m : ℝ) * 2 ^ e * 2 ^ k = m * 2 ^ (e + k) := by rw [zpow_add₀ (by norm_num)]; ring
  rw [hs]
  rcases le_total (-1074) (e + k) with h | h
  · rw [b.rnd_eq ⟨m, e + k, hm, h, rfl⟩]; simp [η_pos.le]
  · have h₁ : (2 : ℝ) ^ (e + k) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h
    have h₂ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    have h₃ : |(m : ℝ) * 2 ^ (e + k)| < 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + k))]
      calc |(m : ℝ)| * 2 ^ (e + k) ≤ |(m : ℝ)| * 2 ^ (-1074 : ℤ) := by gcongr
        _ < _ := by gcongr
    obtain ⟨d, h₄⟩ := round_spacing le_rfl h₃
    refine ((b.rnd_nearest _ _ d).trans h₄).trans (le_of_eq ?_)
    rw [η, show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num

end Build

/-- The rounding of a value within X, and its size. -/
theorem rnd_bound (b : Build) {x X : ℝ} (h : |x| ≤ X) : |b.rnd x - x| ≤ U * X + η ∧ |b.rnd x| ≤ (1 + U) * X + η := by
  have e := b.rnd_err x
  have : U * |x| ≤ U * X := mul_le_mul_of_nonneg_left h U_pos.le
  refine ⟨by linarith, ?_⟩
  have := abs_sub_abs_le_abs_sub (b.rnd x) x
  nlinarith

/-! ## A build exists

The nearest multiple of `x`'s spacing is a nearest double: the doubles nearer 0 than the binade are farther away. -/

theorem exists_nearest (x : ℝ) : ∃ r, IsDouble r ∧ ∀ y, IsDouble y → |r - x| ≤ |y - x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, isDouble_zero, fun y _ => by simp⟩
  obtain ⟨k, hk, h₁, h₂⟩ := Build.spacing x hx
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨_, (Build.round_spacing hk h₁).1, fun y hy => ?_⟩
  -- the nearest multiple is nearer than any other multiple
  have mult : ∀ n : ℤ, |(_root_.round (x / 2 ^ k) : ℝ) * 2 ^ k - x| ≤ |(n : ℝ) * 2 ^ k - x| := fun n => by
    have e : ∀ n : ℤ, |(n : ℝ) * 2 ^ k - x| = |x / 2 ^ k - n| * 2 ^ k := fun n => by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ← abs_neg]; congr 1; field_simp; ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (round_le _ n) hp.le
  obtain ⟨m, e, hm, he, rfl⟩ := hy
  rcases le_total k e with h | h
  · have : (m : ℝ) * 2 ^ e = ((m * 2 ^ (e - k).toNat : ℤ) : ℝ) * 2 ^ k := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2; ring
    rw [this]; exact mult _
  · rcases h₂ with h₂ | rfl
    · -- a finer double lies below the binade, and the binade's end is a multiple
      rcases h.eq_or_lt with rfl | h
      · exact mult m
      have hy : |(m : ℝ) * 2 ^ e| ≤ 2 ^ 52 * 2 ^ k := by
        have h₃ : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
        have h₄ : (2 : ℝ) ^ e * 2 ≤ 2 ^ k := by
          calc (2 : ℝ) ^ e * 2 = 2 ^ (e + 1) := by rw [zpow_add₀ (by norm_num)]; norm_num
            _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
        nlinarith [(by positivity : (0 : ℝ) < 2 ^ e), abs_nonneg (m : ℝ)]
      rcases abs_cases x with ⟨a, a'⟩ | ⟨a, a'⟩
      · refine (mult (2 ^ 52)).trans ?_
        push_cast
        rw [a] at h₂
        have := (abs_le.1 hy).2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · refine (mult (-2 ^ 52)).trans ?_
        push_cast
        rw [a] at h₂
        have := (abs_le.1 hy).1
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have : e = -1074 := by omega
      rw [this]; exact mult m

/-- A build with any choice of fusing and tiers. -/
noncomputable def someBuild (fuse : ℕ → Bool) (tiers : Bool) : Build where
  rnd x := if 0 ≤ x then (exists_nearest x).choose else -(exists_nearest (-x)).choose
  rnd_double x := by
    split_ifs
    · exact (exists_nearest x).choose_spec.1
    · exact (exists_nearest (-x)).choose_spec.1.neg
  rnd_nearest x y hy := by
    split_ifs
    · exact (exists_nearest x).choose_spec.2 y hy
    · have := (exists_nearest (-x)).choose_spec.2 (-y) hy.neg
      rw [← abs_neg, ← abs_neg (y - x)]
      convert this using 2 <;> ring
  rnd_neg x := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; simp
    · have h₀ : ∀ h : ∃ r, IsDouble r ∧ ∀ y, IsDouble y → |r - 0| ≤ |y - 0|, h.choose = 0 := fun h => by
        simpa using h.choose_spec.2 0 isDouble_zero
      simp only [neg_zero, le_refl, ite_true]
      rw [h₀, neg_zero]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; simp
  nint := _root_.round
  nint_near := abs_sub_round
  fuse := fuse
  root x := if 0 ≤ Real.sqrt x then (exists_nearest (Real.sqrt x)).choose else -(exists_nearest (-Real.sqrt x)).choose
  root_eq _ := rfl
  tiers := tiers

end Libq
