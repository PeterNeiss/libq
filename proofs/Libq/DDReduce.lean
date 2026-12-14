module

public import Libq.DDTables

/-!
# The reduction of the double-double tier

`reduce`, `exp_reduce` and `trig_reduce` (include/q/math/detail/dd.hpp): x − k·C, with C = π/128 or ln 2/4096 in parts
so short that their products with k are exact. Its last sum may have the smaller operand first, and loses nothing
even so: that operand has no bit below the other one's last.
-/

@[expose] public section

namespace Libq
open Real

namespace Machine
variable {α : Type} [Field α] [LinearOrder α] (b : Machine α)

/-- `reduce`. -/
def ddReduce (x : DD α) (k c₀ c₁ c₂ c₃ : α) : DD α :=
  let a := b.rnd (-k * c₀ + x.hi)
  let w := b.fastTwoSum (b.rnd (k * c₁)) (b.rnd (k * c₂))
  let d := b.twoSum a (-w.hi)
  b.fastTwoSum d.hi (b.rnd (d.lo + b.rnd (b.rnd (x.lo - w.lo) - b.prod 25 k c₃)))

end Machine

/-- A constant cut into parts: each far below the one before, and their sum within `ρ` of `C`. -/
structure Parts (c₀ c₁ c₂ c₃ C ρ : ℝ) : Prop where
  C_ge : 1 / 8192 ≤ C
  C_le : C ≤ 1 / 32
  c₁_ge : C / 2147483648 ≤ c₁ -- 2^31
  c₁_le : c₁ ≤ C / 1073741824
  c₂_ge : 0 ≤ c₂
  c₂_le : c₂ ≤ c₁ / 8388608 -- 2^23
  c₃_ge : 0 ≤ c₃
  c₃_le : c₃ ≤ c₂ / 8388608
  near : |C - (c₀ + c₁ + c₂ + c₃)| ≤ ρ
  ρ_le : ρ ≤ C / 1267650600228229401496703205376 -- 2^100

/-- `x.hi − k·c₀` cancels by a factor of 2 at most on either side: exact. For a positive `k`, in multiples of it. -/
theorem first_exact {X m₀ P C s : ℝ} (hC : 0 < C) (hP : C ≤ P) (hX : |X - P| ≤ (1 / 2) * C + 4 * U * (P + C / 2))
    (hm : m₀ = P - s) (s₁ : P / 4294967296 ≤ s) (s₂ : s ≤ P / 536870912) : |X - m₀| ≤ |X| ∧ |X - m₀| ≤ |m₀| := by
  obtain ⟨x₁, x₂⟩ := abs_le.1 hX
  rw [U_val] at *
  have X₀ : 0 < X := by linarith
  have M₀ : 0 < m₀ := by linarith
  rw [abs_of_pos X₀, abs_of_pos M₀, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

namespace Build
variable (b : Build)

/-- The quotient: `k` is the integer nearest x/C but for the roundings. -/
theorem quotient_near {X inv C : ℝ} (hC : 0 < C) (hi : |inv * C - 1| ≤ 2 * U) :
    |X - b.nint (b.rnd (X * inv)) * C| ≤ ((1 / 2) * C + 4 * U * ((|(b.nint (b.rnd (X * inv)) : ℝ)| + 1 / 2) * C)) := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  have t₁ := b.rnd_err (X * inv)
  have t₂ := b.nint_near (b.rnd (X * inv))
  set t := b.rnd (X * inv)
  set k := b.nint t
  have s₁ := abs_sub_abs_le_abs_sub (X * inv) t
  rw [abs_sub_comm] at s₁
  have s₂ := abs_sub_abs_le_abs_sub t k
  have T : |X * inv| ≤ 1.0001 * (|(k : ℝ)| + 1 / 2) := by
    have h₁ := abs_nonneg (X * inv)
    have h₂ := abs_nonneg (k : ℝ)
    have h₃ : η ≤ 1 / 2 ^ 60 := by norm_num at hη' ⊢; linarith
    rw [hU] at t₁; linarith
  have a₁ : |X * (inv * C - 1)| ≤ |X| * (2 * U) := by rw [abs_mul]; gcongr
  have X₁ : |X| ≤ 1.0001 * (|X * inv| * C) := by
    have e : |X| ≤ |X * inv| * C + |X| * (2 * U) := by
      calc |X| = |X * inv * C - X * (inv * C - 1)| := by congr 1; ring
        _ ≤ |X * inv * C| + |X * (inv * C - 1)| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul _ C, abs_of_pos hC]; linarith
    have : 0 ≤ |X * inv| * C := by positivity
    rw [hU] at *; linarith
  have e : X - k * C = -(X * (inv * C - 1)) + -(t - X * inv) * C + (t - k) * C := by ring
  rw [e]
  have a₂ : |(t - X * inv) * C| ≤ (U * |X * inv| + η) * C := by rw [abs_mul, abs_of_pos hC]; gcongr
  have a₃ : |(t - k) * C| ≤ 1 / 2 * C := by rw [abs_mul, abs_of_pos hC]; gcongr
  have T' : |X * inv| * C ≤ 1.0001 * (|(k : ℝ)| + 1 / 2) * C := by gcongr
  have small : η * C ≤ 1 / 1000 * U * (1 / 2 * C) := by
    have : η ≤ 1 / 1000 * U * (1 / 2) := by rw [hU]; norm_num at *; linarith
    nlinarith
  have K₀ : 0 ≤ |(k : ℝ)| * C := by positivity
  have nn : |(-(X * (inv * C - 1)) + -(t - X * inv) * C + (t - k) * C)|
      ≤ |X * (inv * C - 1)| + |(t - X * inv) * C| + |(t - k) * C| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_neg, neg_mul, abs_neg]
  refine nn.trans ?_
  rw [add_mul, mul_comm η C] at a₂
  rw [mul_comm η C] at small
  have r₁ : U * |X * inv| * C = U * (|X * inv| * C) := by ring
  have r₂ : 1.0001 * (|(k : ℝ)| + 1 / 2) * C = 1.0001 * (|(k : ℝ)| * C) + 0.50005 * C := by ring
  have r₃ : 4 * U * ((|(k : ℝ)| + 1 / 2) * C) = 4 * U * (|(k : ℝ)| * C) + 2 * U * C := by ring
  rw [r₁] at a₂
  rw [r₂] at T'
  rw [r₃]
  generalize |(k : ℝ)| * C = K at *
  generalize |X * inv| * C = Z at *
  rw [hU] at *; linarith

/-- **The reduction's error**: the roundings of the low parts, `3·U²` of x, and those of the result. -/
theorem ddReduce_err {x : DD ℝ} (hx : x.Ok) {k : ℤ} {c₀ c₁ c₂ c₃ C ρ δ : ℝ} (hp : Parts c₀ c₁ c₂ c₃ C ρ)
    (hk : |x.hi - k * C| ≤ (1 / 2) * C + 4 * U * ((|(k : ℝ)| + 1 / 2) * C)) (d₀ : IsDouble (k * c₀))
    (d₁ : IsDouble (k * c₁)) (d₂ : |b.rnd (k * c₂) - k * c₂| ≤ δ) (hδ : δ ≤ U * |k * c₂| + η) :
    (b.ddReduce x k c₀ c₁ c₂ c₃).Ok ∧ |(b.ddReduce x k c₀ c₁ c₂ c₃).val - (x.val - k * C)|
      ≤ U * U * (3.001 * |x.hi| + 0.52 * C) + δ + |(k : ℝ)| * ρ := by
  have hU := U_val
  have hη := η_pos
  have hη' := η_le_200
  obtain ⟨C₁, C₂, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := hp
  have C₀ : 0 < C := by linarith [(by positivity : (0 : ℝ) < 1 / 2 ^ 13)]
  have δ₀ := (abs_nonneg _).trans d₂
  have ρ₀ := (abs_nonneg _).trans p₇
  by_cases hk₀ : k = 0
  · -- nothing to subtract
    subst hk₀
    have z := b.rnd_zero
    have pz : b.prod 25 0 c₃ = 0 := by unfold Machine.prod; simp [z]
    have wz : b.fastTwoSum 0 0 = ⟨0, 0⟩ := by simp [Machine.fastTwoSum, z]
    have dz : b.twoSum x.hi (-0) = ⟨x.hi, 0⟩ := by simp [Machine.twoSum, b.rnd_eq hx.hi, z]
    have e : b.ddReduce x (0 : ℤ) c₀ c₁ c₂ c₃ = b.fastTwoSum x.hi x.lo := by
      unfold Machine.ddReduce
      simp only [Int.cast_zero, neg_zero, zero_mul, zero_add, z, wz, pz, sub_zero, b.rnd_eq hx.hi, b.rnd_eq hx.lo]
      rw [show (b.twoSum x.hi 0) = ⟨x.hi, 0⟩ by simpa using dz]
      simp [b.rnd_eq hx.lo]
    have l : Leads x.hi x.lo := .inl (hx.small.trans (by have := abs_nonneg x.hi; rw [hU]; linarith))
    obtain ⟨s₁, s₂, -⟩ := b.fastTwoSum_spec hx.hi hx.lo l
    rw [e]
    refine ⟨s₁, ?_⟩
    rw [s₂]
    have := abs_nonneg x.hi
    simp only [DD.val, Int.cast_zero, zero_mul, sub_zero, sub_self, abs_zero, add_zero]
    have := U_pos
    positivity
  have N₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
  set P := |(k : ℝ)| * C with hP
  have P₁ : C ≤ P := by rw [hP]; nlinarith
  -- the products with k, against P = |k|·C
  have scale : ∀ c : ℝ, 0 ≤ c → |(k : ℝ) * c| = |(k : ℝ)| * c := fun c h => by rw [abs_mul, abs_of_nonneg h]
  have c₁₀ : 0 ≤ c₁ := le_trans (by positivity) p₁
  have m₁ : |(k : ℝ) * c₁| ≤ P / 1073741824 := by rw [scale _ c₁₀, hP, mul_div_assoc]; gcongr
  have m₁' : P / 2147483648 ≤ |(k : ℝ) * c₁| := by rw [scale _ c₁₀, hP, mul_div_assoc]; gcongr
  have m₂ : |(k : ℝ) * c₂| ≤ |(k : ℝ) * c₁| / 8388608 := by rw [scale _ p₃, scale _ c₁₀, mul_div_assoc]; gcongr
  have m₃ : |(k : ℝ) * c₃| ≤ |(k : ℝ) * c₂| / 8388608 := by rw [scale _ p₅, scale _ p₃, mul_div_assoc]; gcongr
  have mρ : |(k : ℝ) * (C - (c₀ + c₁ + c₂ + c₃))| ≤ |(k : ℝ)| * ρ := by rw [abs_mul]; gcongr
  have mρ' : |(k : ℝ)| * ρ ≤ P / 1267650600228229401496703205376 := by rw [hP, mul_div_assoc]; gcongr
  have kP : (|(k : ℝ)| + 1 / 2) * C = P + C / 2 := by rw [hP]; ring
  rw [kP] at hk
  have sum : (k : ℝ) * C = k * c₀ + k * c₁ + k * c₂ + k * c₃ + k * (C - (c₀ + c₁ + c₂ + c₃)) := by ring
  have kC : |(k : ℝ) * C| = P := scale _ C₀.le
  set e := k * (C - (c₀ + c₁ + c₂ + c₃)) with he
  have me := mρ.trans mρ'
  have P₀ : 0 < P := by linarith only [C₀, P₁]
  -- the first difference is exact
  have e₀ : IsDouble (x.hi - k * c₀) := by
    have main : |x.hi - k * c₀| ≤ |x.hi| ∧ |x.hi - k * c₀| ≤ |k * c₀| := by
      obtain ⟨r₁, r₂⟩ := abs_le.1 me
      rcases lt_or_gt_of_ne hk₀ with h | h
      · have h' : (k : ℝ) < 0 := by exact_mod_cast h
        have q : ∀ c : ℝ, 0 ≤ c → |(k : ℝ) * c| = -(k * c) := fun c hc => abs_of_nonpos (by nlinarith)
        have n₂ := abs_nonneg ((k : ℝ) * c₂)
        have n₃ := abs_nonneg ((k : ℝ) * c₃)
        rw [q _ c₁₀] at m₁ m₁' m₂; rw [q _ p₃] at m₂ m₃ n₂; rw [q _ p₅] at m₃ n₃; rw [q _ C₀.le] at kC
        have f := first_exact (X := -x.hi) (m₀ := -(k * c₀)) (s := P + k * c₀) C₀ P₁
          (by rw [show -x.hi - P = -(x.hi - k * C) by rw [← kC]; ring, abs_neg]; exact hk) (by ring)
          (by linarith only [r₁, r₂, sum, kC, m₁', n₂, n₃, P₀])
          (by linarith only [r₁, r₂, sum, kC, m₁, m₂, m₃, n₂, n₃, P₀])
        rw [show -x.hi - -((k : ℝ) * c₀) = -(x.hi - k * c₀) by ring, abs_neg, abs_neg, abs_neg] at f
        exact f
      · have h' : (0 : ℝ) < k := by exact_mod_cast h
        have q : ∀ c : ℝ, 0 ≤ c → |(k : ℝ) * c| = k * c := fun c hc => abs_of_nonneg (by positivity)
        have n₂ := abs_nonneg ((k : ℝ) * c₂)
        have n₃ := abs_nonneg ((k : ℝ) * c₃)
        rw [q _ c₁₀] at m₁ m₁' m₂; rw [q _ p₃] at m₂ m₃ n₂; rw [q _ p₅] at m₃ n₃; rw [q _ C₀.le] at kC
        exact first_exact (s := P - k * c₀) C₀ P₁ (by rw [kC] at hk; exact hk) (by ring)
          (by linarith only [r₁, r₂, sum, kC, m₁', n₂, n₃, P₀])
          (by linarith only [r₁, r₂, sum, kC, m₁, m₂, m₃, n₂, n₃, P₀])
    exact hx.hi.sub_of_le d₀ main.1 main.2
  have X₁ := abs_sub_abs_le_abs_sub x.hi (k * C)
  have X₂ := abs_sub_abs_le_abs_sub ((k : ℝ) * C) x.hi
  rw [abs_sub_comm] at X₂
  rw [kC] at X₁ X₂
  -- the two middle products
  have gη : η ≤ P / 1427247692705959881058285969449495136382746624 := by -- 2^150
    have : η ≤ 1 / 1427247692705959881058285969449495136382746624 * (1 / 8192) := by
      have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 1427247692705959881058285969449495136382746624 * (1 / 8192) := by norm_num
      linarith only [hη', this, hη]
    linarith only [this, C₁, P₁]
  rw [hU] at hk hδ ⊢
  set g := b.rnd (k * c₂) with hg
  have g₁ := abs_sub_abs_le_abs_sub g (k * c₂)
  have g₂ : |g| ≤ |(k : ℝ) * c₁| / 1048576 := by linarith only [g₁, d₂, hδ, m₂, m₁', gη, P₀]
  obtain ⟨w₁, w₂, w₃⟩ := b.fastTwoSum_spec d₁ (b.rnd_double (k * c₂))
    (.inl (by rw [← hg]; linarith only [g₂, abs_nonneg ((k : ℝ) * c₁)]))
  rw [← hg] at w₁ w₂ w₃
  have v₁ := abs_add_le (k * c₁) g
  have v₂ : |(k : ℝ) * c₁| ≤ |k * c₁ + g| + |g| := by
    calc _ = |(k * c₁ + g) - g| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  set w := b.fastTwoSum (k * c₁) g with hw
  have w₄ := w₁.hi_le
  have w₅ := w₁.val_le
  rw [w₂, hU] at w₄ w₅
  have w₆ := w₁.small
  rw [hU] at w₆
  have w₇ : P / 4294967296 ≤ |w.hi| := by linarith only [w₅, v₂, g₂, m₁', abs_nonneg w.hi, P₀]
  have w₈ : |w.hi| ≤ P / 536870912 := by linarith only [w₄, v₁, g₂, m₁, abs_nonneg ((k : ℝ) * c₁ + g), P₀]
  -- the difference with it
  obtain ⟨t₁, t₂, t₃⟩ := b.twoSum_spec e₀ w₁.hi.neg
  set d := b.twoSum (x.hi - k * c₀) (-w.hi) with hd
  have dv : d.val = (x.hi - k * C) + k * c₃ + e + (w.lo - (g - k * c₂)) := by
    rw [t₂]; unfold DD.val at w₂; linarith only [w₂, sum]
  have dP : |(k : ℝ) * c₂| ≤ P / 9007199254740992 := by linarith only [m₂, m₁, P₀]
  have d₃ : |d.val| ≤ 0.5001 * C + P / 1125899906842624 := by
    have : |d.val| ≤ |x.hi - k * C| + |k * c₃| + |e| + (|w.lo| + |g - k * c₂|) := by
      rw [dv]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        (abs_sub _ _))
    linarith only [this, hk, m₃, dP, me, w₆, w₈, d₂, hδ, gη, P₀, C₀]
  have d₄ := t₁.hi_le
  have d₅ := t₁.small
  rw [hU] at d₄ d₅
  -- the low parts
  have l₁ := (b.sum_err hx.lo w₁.lo.neg).1
  rw [← sub_eq_add_neg, hU] at l₁
  have l₂ := abs_sub x.lo w.lo
  have l₃ := abs_sub_abs_le_abs_sub (b.rnd (x.lo - w.lo)) (x.lo - w.lo)
  have x₃ := hx.small
  rw [hU] at x₃
  set l := b.rnd (x.lo - w.lo)
  have q₁ := b.prod_err 25 k c₃
  have q₂ := abs_sub_abs_le_abs_sub (b.prod 25 k c₃) (k * c₃)
  have o₁ := b.rnd_err (l - b.prod 25 k c₃)
  rw [hU] at q₁ o₁
  have o₂ := abs_sub l (b.prod 25 k c₃)
  have o₃ := abs_sub_abs_le_abs_sub (b.rnd (l - b.prod 25 k c₃)) (l - b.prod 25 k c₃)
  have do₁ := b.rnd_double (l - b.prod 25 k c₃)
  set o := b.rnd (l - b.prod 25 k c₃)
  have r₁ := (b.sum_err t₁.lo do₁).1
  rw [hU] at r₁
  have r₂ := abs_add_le d.lo o
  have r₃ := abs_sub_abs_le_abs_sub (b.rnd (d.lo + o)) (d.lo + o)
  have XP : |x.hi| ≤ 1.51 * P := by linarith only [X₁, hk, P₁, C₀]
  have XP' : P / 4 ≤ |x.hi| := by linarith only [X₂, hk, P₁, C₀]
  have lP : |l| ≤ P / 4503599627370496 := by linarith only [l₁, l₂, l₃, x₃, XP, w₆, w₈, P₀]
  have qP : |b.prod 25 k c₃| ≤ P / 18014398509481984 := by linarith only [q₁, q₂, m₃, dP, gη, P₀]
  have oP : |o| ≤ P / 2251799813685248 := by linarith only [o₁, o₂, o₃, lP, qP, gη, P₀]
  have dP' : |d.hi| ≤ P := by linarith only [d₄, d₃, P₁, P₀]
  have r₄ : |b.rnd (d.lo + o)| ≤ |w.hi| / 2 := by linarith only [r₁, r₂, r₃, d₅, dP', oP, w₇, P₀]
  -- the last sum: its first operand is a multiple of w's last bit
  have le : Leads d.hi (b.rnd (d.lo + o)) := by
    have wp : 0 < |w.hi| := by linarith only [w₇, P₀]
    obtain ⟨j, j₁, j₂, j₃⟩ := spacing w.hi (abs_pos.1 wp)
    have big : (1 : ℝ) / 1125899906842624 ≤ |w.hi| := by linarith only [w₇, P₁, C₁]
    have j₄ : -1073 ≤ j := by
      by_contra hc
      have h₁ : (2 : ℝ) ^ j ≤ 2 ^ (-103 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h₂ : (2 : ℝ) ^ 53 * 2 ^ (-103 : ℤ) = 1 / 1125899906842624 := by norm_num
      have h₃ : (2 : ℝ) ^ 53 * 2 ^ j ≤ 2 ^ 53 * 2 ^ (-103 : ℤ) := by gcongr
      rw [h₂] at h₃
      exact absurd (big.trans_lt (j₂.trans_le h₃)) (lt_irrefl _)
    have j₅ : (2 : ℝ) ^ (j + 52) ≤ |w.hi| := by
      rw [zpow_add₀ (by norm_num), mul_comm]
      rcases j₃ with h | h
      · exact_mod_cast h
      · omega
    have m₀ : P / 2 ≤ |k * c₀| := by
      have : |(k : ℝ) * C| ≤ |k * c₀| + |k * c₁| + |k * c₂| + |k * c₃| + |e| := by
        rw [sum]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      rw [kC] at this
      linarith only [this, m₁, dP, m₃, me, P₀]
    have mw := w₁.hi.multiple_of j₅
    have mx := hx.hi.multiple_of (j₅.trans (by linarith only [w₈, XP', P₀]))
    have mk := d₀.multiple_of (j₅.trans (by linarith only [w₈, m₀, P₀]))
    have md : Mult j d.hi := by
      rw [t₃]
      exact b.rnd_mult' ((Mult.sub mx mk).add (Mult.neg mw)) j₁
    refine leads_of_mult j₄ md (b.rnd_double _) ?_
    rw [show (2 : ℝ) ^ 53 = 2 * 2 ^ 52 by norm_num] at j₂
    linarith only [j₂, r₄]
  obtain ⟨f₁, f₂⟩ := b.fastTwoSum_rnd t₁.hi le
  have shape : b.ddReduce x k c₀ c₁ c₂ c₃ = b.fastTwoSum d.hi (b.rnd (d.lo + o)) := by
    unfold Machine.ddReduce
    dsimp only
    rw [show -(k : ℝ) * c₀ + x.hi = x.hi - k * c₀ by ring, b.rnd_eq e₀, b.rnd_eq d₁]
  rw [shape]
  refine ⟨f₁, ?_⟩
  rw [f₂]
  have split : d.hi + b.rnd (d.lo + o) - (x.val - k * C)
      = (b.rnd (d.lo + o) - (d.lo + o)) + (o - (l - b.prod 25 k c₃)) + (l - (x.lo - w.lo)) - (b.prod 25 k c₃ - k * c₃)
        - (g - k * c₂) + e := by
    unfold DD.val at *; linarith only [sum, t₂, w₂]
  rw [split]
  have a₁ := abs_add_le ((b.rnd (d.lo + o) - (d.lo + o)) + (o - (l - b.prod 25 k c₃)) + (l - (x.lo - w.lo))
    - (b.prod 25 k c₃ - k * c₃) - (g - k * c₂)) e
  have a₂ := abs_sub ((b.rnd (d.lo + o) - (d.lo + o)) + (o - (l - b.prod 25 k c₃)) + (l - (x.lo - w.lo))
    - (b.prod 25 k c₃ - k * c₃)) (g - k * c₂)
  have a₃ := abs_sub ((b.rnd (d.lo + o) - (d.lo + o)) + (o - (l - b.prod 25 k c₃)) + (l - (x.lo - w.lo)))
    (b.prod 25 k c₃ - k * c₃)
  have a₄ := abs_add_le ((b.rnd (d.lo + o) - (d.lo + o)) + (o - (l - b.prod 25 k c₃))) (l - (x.lo - w.lo))
  have a₅ := abs_add_le (b.rnd (d.lo + o) - (d.lo + o)) (o - (l - b.prod 25 k c₃))
  linarith only [a₁, a₂, a₃, a₄, a₅, mρ, d₂, r₁, r₂, o₁, o₂, o₃, l₁, l₂, l₃, q₁, q₂, x₃, w₆, w₈, d₅, d₄, d₃, m₃, dP, gη,
    XP', P₀, C₀, P₁]

end Build
end Libq
